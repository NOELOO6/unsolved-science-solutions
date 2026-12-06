// Measure the exact worst-case margin on the (4,5,1) <-> (4,6,2) fold wall for Conjecture 8B Case (iii):
// Specifically:
//   - Harvest (4,5,1) and (4,6,2) confocal configurations + push toward the (4,5,1)<->(4,6,2) fold wall
//   - At the colliding (max + sad) pair (or near-real complex pair on the (4,5,1) side):
//       1) What is the largest (least negative) tr(H) / normalized tr(H)/||H|| at the fold?
//       2) What is the minimum separation from the other strict maximum p1 and from all 4 local minima?
//       3) What is the minimum distance d_11 (5th complex pair -> 3rd pair) when only 1 strict max exists?
//
// Compile: g++ -O2 -std=c++20 -fopenmp check_fold_margin.cpp -o check_fold_margin

#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <random>
#include <vector>

using namespace std;

constexpr double PI = 3.141592653589793238462643383279502884;
constexpr double TWO_PI = 2.0 * PI;
constexpr long double PI_L = 3.141592653589793238462643383279502884L;
constexpr long double TWO_PI_L = 2.0L * PI_L;

struct Vec3L { long double x, y, z; };
inline long double dot(const Vec3L& a, const Vec3L& b) { return a.x*b.x + a.y*b.y + a.z*b.z; }
struct GeomL { Vec3L a1, b1, a2, b2, w; long double e1, b1n, a2s, e2, b2n, K; };

struct DFT17L {
    long double cu[17], su[17], cr[9][17], ci[9][17];
    DFT17L() {
        for (int j=0;j<17;++j) {
            long double th = TWO_PI_L*j/17.0L; cu[j]=cosl(th); su[j]=sinl(th);
            for (int k=0;k<=8;++k) { long double a=TWO_PI_L*k*j/17.0L; cr[k][j]=cosl(a)/17.0L; ci[k][j]=-sinl(a)/17.0L; }
        }
    }
};
static const DFT17L G_DFT;

inline GeomL build_geom_L(double a2_, double e1_, double e2_, double Om_, double inc_, double om_) {
    long double a2=a2_, e1=e1_, e2=e2_, Om=Om_, inc=inc_, om=om_;
    long double b1n=sqrtl(max(1e-30L,1.0L-e1*e1)), b2n=sqrtl(max(1e-30L,1.0L-e2*e2));
    long double cO=cosl(Om), sO=sinl(Om), ci=cosl(inc), si=sinl(inc), co=cosl(om), so=sinl(om);
    Vec3L P{cO*co-sO*so*ci, sO*co+cO*so*ci, so*si}, Q{-cO*so-sO*co*ci, -sO*so+cO*co*ci, co*si};
    Vec3L a1v{1,0,0}, b1v{0,b1n,0}, c1v{-e1,0,0};
    Vec3L a2v{a2*P.x,a2*P.y,a2*P.z}, b2v{a2*b2n*Q.x,a2*b2n*Q.y,a2*b2n*Q.z}, c2v{-a2*e2*P.x,-a2*e2*P.y,-a2*e2*P.z};
    GeomL g;
    if (e2 > e1) {
        long double inv = 1.0L/a2;
        g.a1={a2v.x*inv,a2v.y*inv,a2v.z*inv}; g.b1={b2v.x*inv,b2v.y*inv,b2v.z*inv};
        g.a2={a1v.x*inv,a1v.y*inv,a1v.z*inv}; g.b2={b1v.x*inv,b1v.y*inv,b1v.z*inv};
        g.w={(c2v.x-c1v.x)*inv,(c2v.y-c1v.y)*inv,(c2v.z-c1v.z)*inv};
        g.e1=e2; g.b1n=b2n; g.a2s=inv; g.e2=e1; g.b2n=b1n; g.K=inv*inv*e1*e1;
    } else {
        g.a1=a1v; g.b1=b1v; g.a2=a2v; g.b2=b2v; g.w={c1v.x-c2v.x,c1v.y-c2v.y,c1v.z-c2v.z};
        g.e1=e1; g.b1n=b1n; g.a2s=a2; g.e2=e2; g.b2n=b2n; g.K=a2*a2*e2*e2;
    }
    return g;
}

inline long double phi_L(const GeomL& g, long double cu, long double su) {
    Vec3L r1p{-g.a1.x*su+g.b1.x*cu,-g.a1.y*su+g.b1.y*cu,-g.a1.z*su+g.b1.z*cu};
    Vec3L r1m{g.w.x+g.a1.x*cu+g.b1.x*su,g.w.y+g.a1.y*cu+g.b1.y*su,g.w.z+g.a1.z*cu+g.b1.z*su};
    long double A=-dot(g.a2,r1p), B=-dot(g.b2,r1p), C=dot(r1m,r1p), D=dot(r1m,g.b2), E=-dot(r1m,g.a2), K=g.K;
    long double R=A*A+B*B, V=A*E-B*D, C2=C*C;
    return R*(C2*(D*D+E*E)-V*V) + 2.0L*K*C*(A*A*A*E+B*B*B*D-C2*(A*E+B*D)) + K*K*(C2*C2-R*C2+A*A*B*B);
}

struct StatPt {
    double u, v;
    int type; // 0=min, 1=sad, 2=max
    double l1, l2; // eigenvalues l1 <= l2 of Hessian D_{uv} (normalized by ||r1'||, ||r2'||)
    double tr_raw, tr_norm;
};

struct EvalRes {
    bool ok = false;
    int nmin = 0, nsad = 0, nmax = 0, nreal = 0;
    double d11_u = 1e9, d13_u = 1e9;
    vector<StatPt> pts;
    // Closest complex pair's real projection (for (4,5,1))
    double fold_u = 0, fold_v = 0, fold_tr_norm = 1e9, fold_sep_min = 1e9, fold_sep_max = 1e9;
};

inline double ang_dist(double a, double b) {
    double d = fabs(remainder(a - b, TWO_PI));
    return d;
}

EvalRes analyze(double a2, double e1, double e2, double Om, double inc, double om) {
    EvalRes res;
    GeomL g = build_geom_L(a2, e1, e2, Om, inc, om);
    long double vals[17];
    for (int j=0;j<17;++j) vals[j] = phi_L(g, G_DFT.cu[j], G_DFT.su[j]);
    complex<long double> c[17]; long double maxc=0;
    for (int k=0;k<=8;++k) {
        long double re=0,im=0;
        for (int j=0;j<17;++j) { re+=vals[j]*G_DFT.cr[k][j]; im+=vals[j]*G_DFT.ci[k][j]; }
        c[8+k]={re,im}; c[8-k]={re,-im}; maxc=max(maxc, hypotl(re,im));
    }
    if (maxc==0 || abs(c[16])<1e-20L*maxc) return res;
    complex<long double> inv = 1.0L/c[16]; for (int m=0;m<=16;++m) c[m]*=inv;
    complex<long double> z[16];
    for (int i=0;i<16;++i) { long double r=(i%2==0)?0.93L:1.07L, a=TWO_PI_L*(i+0.137L)/16.0L; z[i]={r*cosl(a),r*sinl(a)}; }
    bool conv=false;
    for (int it=0;it<140;++it) {
        long double md=0;
        for (int i=0;i<16;++i) {
            complex<long double> zi=z[i];
            if (norm(zi)<=1.0L) {
                complex<long double> pv=c[16], dpv=0; for(int m=15;m>=0;--m){dpv=dpv*zi+pv; pv=pv*zi+c[m];}
                if (abs(pv)<1e-18L) continue;
                complex<long double> w=pv/dpv, s=0; for(int j=0;j<16;++j) if(j!=i) s+=1.0L/(zi-z[j]);
                complex<long double> dz=w/(1.0L-w*s); if(abs(dz)>0.8L) dz*=0.8L/abs(dz);
                z[i]-=dz; md=max(md,abs(dz));
            } else {
                complex<long double> u=1.0L/zi, q=c[0], dq=0; for(int m=1;m<=16;++m){dq=dq*u+q; q=q*u+c[m];}
                if (abs(q)<1e-18L) continue;
                complex<long double> w=zi/(16.0L-u*(dq/q)), s=0; for(int j=0;j<16;++j) if(j!=i) s+=1.0L/(zi-z[j]);
                complex<long double> dz=w/(1.0L-w*s); long double rel=abs(dz)/max(1.0L,abs(zi)); if(rel>0.5L) dz*=0.5L/rel;
                z[i]-=dz; md=max(md,rel);
            }
        }
        if (md<1e-14L) { conv=true; break; }
    }
    if (!conv) return res;

    vector<pair<double, pair<double,double>>> dists; // (dist_u, (re_u, re_v))
    for (int i=0;i<16;++i) {
        complex<long double> zi=z[i], invz=1.0L/zi;
        complex<long double> cu=0.5L*(zi+invz), su=complex<long double>(0,-0.5L)*(zi-invz);
        complex<long double> r1px=-g.a1.x*su+g.b1.x*cu, r1py=-g.a1.y*su+g.b1.y*cu, r1pz=-g.a1.z*su+g.b1.z*cu;
        complex<long double> r1mx=g.w.x+g.a1.x*cu+g.b1.x*su, r1my=g.w.y+g.a1.y*cu+g.b1.y*su, r1mz=g.w.z+g.a1.z*cu+g.b1.z*su;
        complex<long double> A=-(g.a2.x*r1px+g.a2.y*r1py+g.a2.z*r1pz), B=-(g.b2.x*r1px+g.b2.y*r1py+g.b2.z*r1pz);
        complex<long double> C=r1mx*r1px+r1my*r1py+r1mz*r1pz, D=r1mx*g.b2.x+r1my*g.b2.y+r1mz*g.b2.z, E=-(r1mx*g.a2.x+r1my*g.a2.y+r1mz*g.a2.z);
        complex<long double> R=A*A+B*B;
        if (abs(R)<1e-16L) return res;
        complex<long double> U=A*D+B*E, V=A*E-B*D, M=-R*C*U+g.K*A*B*(2.0L*C*C-R), N=R*V+g.K*C*(B*B-A*A);
        complex<long double> s;
        if (abs(N)>1e-16L*(abs(M)+abs(R)+1e-16L)) s=-M/N;
        else {
            complex<long double> sd=sqrt(R-C*C), X1=(-A*C-B*sd)/R, Y1=(-B*C+A*sd)/R, X2=(-A*C+B*sd)/R, Y2=(-B*C-A*sd)/R;
            s = (abs(D*X1+E*Y1+g.K*X1*Y1)<=abs(D*X2+E*Y2+g.K*X2*Y2)) ? sd : -sd;
        }
        complex<long double> cv=(-A*C-B*s)/R, sv=(-B*C+A*s)/R;
        complex<long double> wv = cv + complex<long double>(0,1)*sv;
        double du = fabs((double)logl(max(1e-30L, abs(zi))));
        double dv = fabs((double)logl(max(1e-30L, abs(wv))));
        double dd = max(du, dv);
        double u_re = (double)arg(zi), v_re = (double)arg(wv);
        dists.push_back({dd, {u_re, v_re}});

        if (dd < 1e-6) {
            // Compute exact real Hessian of 0.5*||r1(u)-r2(v)||^2
            long double u = u_re, v = v_re;
            long double c1=cosl(u), s1=sinl(u), c2=cosl(v), s2=sinl(v);
            Vec3L r1{g.w.x+g.a1.x*c1+g.b1.x*s1, g.w.y+g.a1.y*c1+g.b1.y*s1, g.w.z+g.a1.z*c1+g.b1.z*s1};
            Vec3L r2{g.a2.x*c2+g.b2.x*s2, g.a2.y*c2+g.b2.y*s2, g.a2.z*c2+g.b2.z*s2};
            Vec3L dr{r1.x-r2.x, r1.y-r2.y, r1.z-r2.z};
            Vec3L r1p{-g.a1.x*s1+g.b1.x*c1, -g.a1.y*s1+g.b1.y*c1, -g.a1.z*s1+g.b1.z*c1};
            Vec3L r1pp{-g.a1.x*c1-g.b1.x*s1, -g.a1.y*c1-g.b1.y*s1, -g.a1.z*c1-g.b1.z*s1};
            Vec3L r2p{-g.a2.x*s2+g.b2.x*c2, -g.a2.y*s2+g.b2.y*c2, -g.a2.z*s2+g.b2.z*c2};
            Vec3L r2pp{-g.a2.x*c2-g.b2.x*s2, -g.a2.y*c2-g.b2.y*s2, -g.a2.z*c2-g.b2.z*s2};
            double huu = (double)(dot(r1p,r1p) + dot(dr,r1pp));
            double hvv = (double)(dot(r2p,r2p) - dot(dr,r2pp));
            double huv = (double)(-dot(r1p,r2p));
            // Scale-normalized Hessian (unit speed in u, v)
            double n1 = sqrt((double)dot(r1p,r1p)), n2 = sqrt((double)dot(r2p,r2p));
            double nuu = huu/(n1*n1), nvv = hvv/(n2*n2), nuv = huv/(n1*n2);
            double tr = nuu + nvv, det = nuu*nvv - nuv*nuv;
            double disc = sqrt(max(0.0, tr*tr - 4.0*det));
            double l1 = 0.5*(tr - disc), l2 = 0.5*(tr + disc);
            int tp = (l1 > 0) ? 0 : (l2 < 0 ? 2 : 1);
            double nrm = max(fabs(l1), fabs(l2));
            res.pts.push_back({u_re, v_re, tp, l1, l2, huu+hvv, tr/max(1e-12, nrm)});
            if (tp==0) res.nmin++; else if (tp==1) res.nsad++; else res.nmax++;
        }
    }
    sort(dists.begin(), dists.end(), [](auto& a, auto& b){ return a.first < b.first; });
    res.nreal = (int)res.pts.size();
    res.d11_u = dists[10].first;
    res.d13_u = dists[12].first;
    res.ok = true;

    // For (4,5,1), evaluate Hessian at real projection of the 11th/12th complex pair!
    if (res.nmin == 4 && res.nsad == 5 && res.nmax == 1) {
        double fu = dists[10].second.first, fv = dists[10].second.second;
        long double u = fu, v = fv;
        long double c1=cosl(u), s1=sinl(u), c2=cosl(v), s2=sinl(v);
        Vec3L r1{g.w.x+g.a1.x*c1+g.b1.x*s1, g.w.y+g.a1.y*c1+g.b1.y*s1, g.w.z+g.a1.z*c1+g.b1.z*s1};
        Vec3L r2{g.a2.x*c2+g.b2.x*s2, g.a2.y*c2+g.b2.y*s2, g.a2.z*c2+g.b2.z*s2};
        Vec3L dr{r1.x-r2.x, r1.y-r2.y, r1.z-r2.z};
        Vec3L r1p{-g.a1.x*s1+g.b1.x*c1, -g.a1.y*s1+g.b1.y*c1, -g.a1.z*s1+g.b1.z*c1};
        Vec3L r1pp{-g.a1.x*c1-g.b1.x*s1, -g.a1.y*c1-g.b1.y*s1, -g.a1.z*c1-g.b1.z*s1};
        Vec3L r2p{-g.a2.x*s2+g.b2.x*c2, -g.a2.y*s2+g.b2.y*c2, -g.a2.z*s2+g.b2.z*c2};
        Vec3L r2pp{-g.a2.x*c2-g.b2.x*s2, -g.a2.y*c2-g.b2.y*s2, -g.a2.z*c2-g.b2.z*s2};
        double n1 = sqrt((double)dot(r1p,r1p)), n2 = sqrt((double)dot(r2p,r2p));
        double nuu = (double)(dot(r1p,r1p) + dot(dr,r1pp))/(n1*n1);
        double nvv = (double)(dot(r2p,r2p) - dot(dr,r2pp))/(n2*n2);
        double nuv = (double)(-dot(r1p,r2p))/(n1*n2);
        double tr = nuu + nvv, det = nuu*nvv - nuv*nuv;
        double disc = sqrt(max(0.0, tr*tr - 4.0*det));
        double l1 = 0.5*(tr - disc), l2 = 0.5*(tr + disc);
        res.fold_u = fu; res.fold_v = fv;
        res.fold_tr_norm = tr / max(1e-12, max(fabs(l1), fabs(l2)));
        for (const auto& pt : res.pts) {
            double d = hypot(ang_dist(fu, pt.u), ang_dist(fv, pt.v));
            if (pt.type == 0) res.fold_sep_min = min(res.fold_sep_min, d);
            if (pt.type == 2) res.fold_sep_max = min(res.fold_sep_max, d);
        }
    }
    return res;
}

int main() {
    // 1. Sample 300k confocal configs across [0.1, 1] x [0.1, 0.99]^2 x SO(3) to harvest (4,5,1) and (4,6,2)!
    mutex mtx;
    int n451 = 0, n462 = 0;
    double max_fold_tr_near = -1e9; // worst tr_norm among (4,5,1) with d11_u < 0.08
    double min_fold_sep_min = 1e9, min_fold_sep_max = 1e9;
    double max_d11_pos_tr = 0.0;    // among (4,5,1) with fold_tr_norm >= 0, what is the SMALLEST d11_u?
    double min_d11_if_tr_pos = 1e9;
    array<double,6> worst_p{};
    vector<array<double,6>> seeds451;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xF01D2026ULL ^ (uint64_t)(tid*999983+13));
        uniform_real_distribution<double> U(0,1);
        #pragma omp for schedule(dynamic, 512)
        for (int i = 0; i < 300000; ++i) {
            double a2 = 0.1 + 0.9*U(rng);
            double e1 = 0.2 + 0.79*U(rng);
            double e2 = 0.2 + 0.79*U(rng);
            double Om = TWO_PI*U(rng), inc = 0.005 + (PI-0.01)*U(rng), om = TWO_PI*U(rng);
            auto r = analyze(a2, e1, e2, Om, inc, om);
            if (!r.ok) continue;
            if (r.nmin == 4 && r.nsad == 5 && r.nmax == 1) {
                lock_guard<mutex> lk(mtx);
                n451++;
                if (seeds451.size() < 200) seeds451.push_back({a2, e1, e2, Om, inc, om});
                if (r.d11_u < 0.08) {
                    if (r.fold_tr_norm > max_fold_tr_near) {
                        max_fold_tr_near = r.fold_tr_norm;
                        worst_p = {a2, e1, e2, Om, inc, om};
                    }
                    min_fold_sep_min = min(min_fold_sep_min, r.fold_sep_min);
                    min_fold_sep_max = min(min_fold_sep_max, r.fold_sep_max);
                }
                if (r.fold_tr_norm > -0.1) {
                    min_d11_if_tr_pos = min(min_d11_if_tr_pos, r.d11_u);
                }
            } else if (r.nmin == 4 && r.nsad == 6 && r.nmax == 2) {
                lock_guard<mutex> lk(mtx);
                n462++;
            }
        }
    }
    cout << "300k harvest: n451=" << n451 << " n462=" << n462 << "\n";
    cout << "  Among (4,5,1) with d11_u < 0.08:\n";
    cout << "    MAX (least neg) fold_tr_norm = " << setprecision(6) << max_fold_tr_near << "\n";
    cout << "    MIN dist(fold, any local min)= " << min_fold_sep_min << "\n";
    cout << "    MIN dist(fold, strict max)   = " << min_fold_sep_max << "\n";
    cout << "  Among (4,5,1) with fold_tr_norm > -0.1:\n";
    cout << "    MIN d11_u                    = " << min_d11_if_tr_pos << " (large => Case (i) handles it!)\n" << flush;

    // 2. Adversarial DE specifically trying to MAXIMIZE fold_tr_norm on (4,5,1) WITH d11_u < 0.05!
    // (Trying to BREAK Case (iii) by finding a (4,5,1) fold wall where tr(H) >= 0!)
    if (!seeds451.empty()) {
        const int POP = 108, GENS = 150;
        vector<array<double,6>> pop(POP);
        vector<double> fit(POP);
        mt19937_64 rng0(0x451F01DULL);
        uniform_real_distribution<double> U(0,1);
        for (int i = 0; i < POP; ++i) pop[i] = seeds451[i % seeds451.size()];
        auto eval_adv = [&](const array<double,6>& x) -> double {
            double a2=max(0.02,min(1.0,x[0])), e1=max(0.02,min(0.995,x[1])), e2=max(0.02,min(0.995,x[2]));
            double Om=x[3], inc=max(0.002,min(PI-0.002,x[4])), om=x[5];
            auto r = analyze(a2,e1,e2,Om,inc,om);
            if (!r.ok) return -1e9;
            if (r.nmin == 4 && r.nsad == 5 && r.nmax == 1) {
                // Maximize tr_norm while penalizing d11_u > 0.03
                return r.fold_tr_norm - 30.0 * max(0.0, r.d11_u - 0.03);
            }
            if (r.nmin == 4 && r.nsad == 6 && r.nmax == 2) {
                // On the (4,6,2) side, check the smaller-eigenvalue max (the one closest to folding!)
                double best_m_tr = -1e9;
                for (const auto& pt : r.pts) if (pt.type == 2) best_m_tr = max(best_m_tr, pt.tr_norm);
                return -5.0 + best_m_tr;
            }
            return -1e8;
        };
        #pragma omp parallel for schedule(dynamic, 2)
        for (int i = 0; i < POP; ++i) fit[i] = eval_adv(pop[i]);
        for (int gen = 0; gen < GENS; ++gen) {
            auto np = pop; auto nf = fit;
            int bi = (int)(max_element(fit.begin(), fit.end()) - fit.begin());
            #pragma omp parallel for schedule(dynamic, 2)
            for (int i = 0; i < POP; ++i) {
                mt19937_64 rng(0x7777ULL ^ ((uint64_t)gen*7919 + i*3571));
                uniform_int_distribution<int> Ri(0, POP-1); uniform_real_distribution<double> U2(0,1);
                int a,b,c; do{a=Ri(rng);}while(a==i); do{b=Ri(rng);}while(b==i||b==a); do{c=Ri(rng);}while(c==i||c==a||c==b);
                auto cand = pop[i]; int jr = Ri(rng)%6;
                for (int d=0;d<6;++d) if (d==jr || U2(rng)<0.8)
                    cand[d] = (gen%2==0) ? pop[bi][d] + 0.5*(pop[a][d]-pop[b][d]) : pop[a][d] + 0.5*(pop[b][d]-pop[c][d]);
                double fc = eval_adv(cand);
                if (fc > fit[i]) { np[i]=cand; nf[i]=fc; }
            }
            pop = np; fit = nf;
        }
        int bi = (int)(max_element(fit.begin(), fit.end()) - fit.begin());
        auto best = pop[bi];
        auto r = analyze(max(0.02,min(1.0,best[0])), max(0.02,min(0.995,best[1])), max(0.02,min(0.995,best[2])),
                         best[3], max(0.002,min(PI-0.002,best[4])), best[5]);
        cout << "\nAdversarial 6D DE worst (4,5,1) fold wall:\n";
        cout << "  sig=(" << r.nmin << "," << r.nsad << "," << r.nmax << ") d11_u=" << r.d11_u
             << " fold_tr_norm=" << r.fold_tr_norm << " sep_min=" << r.fold_sep_min << " sep_max=" << r.fold_sep_max << "\n";
        cout << "  params: a2=" << best[0] << " e1=" << best[1] << " e2=" << best[2] << " inc=" << best[4] << "\n";
    }
    return 0;
}
