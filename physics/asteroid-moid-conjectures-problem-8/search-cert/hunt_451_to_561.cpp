#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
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
struct Params { double a2, e1, e2, Om, inc, om; };
struct GeomL { Vec3L a1, b1, a2, b2, w; long double e1, a2s, e2, K; };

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

inline GeomL build_geom_L(const Params& p) {
    long double a2=p.a2, e1=p.e1, e2=p.e2, Om=p.Om, inc=p.inc, om=p.om;
    long double b1s=sqrtl(max(1e-30L,1.0L-e1*e1)), b2s=a2*sqrtl(max(1e-30L,1.0L-e2*e2));
    long double cO=cosl(Om), sO=sinl(Om), ci=cosl(inc), si=sinl(inc), co=cosl(om), so=sinl(om);
    Vec3L P{cO*co-sO*so*ci, sO*co+cO*so*ci, so*si}, Q{-cO*so-sO*co*ci, -sO*so+cO*co*ci, co*si};
    Vec3L a1v{1,0,0}, b1v{0,b1s,0}, c1v{-e1,0,0}, a2v{a2*P.x,a2*P.y,a2*P.z}, b2v{b2s*Q.x,b2s*Q.y,b2s*Q.z}, c2v{-a2*e2*P.x,-a2*e2*P.y,-a2*e2*P.z};
    GeomL g;
    if (e2 > e1) {
        long double inv = 1.0L/a2;
        g.a1={a2v.x*inv,a2v.y*inv,a2v.z*inv}; g.b1={b2v.x*inv,b2v.y*inv,b2v.z*inv};
        g.a2={a1v.x*inv,a1v.y*inv,a1v.z*inv}; g.b2={b1v.x*inv,b1v.y*inv,b1v.z*inv};
        g.w={(c2v.x-c1v.x)*inv,(c2v.y-c1v.y)*inv,(c2v.z-c1v.z)*inv};
        g.e1=e2; g.a2s=inv; g.e2=e1; g.K=inv*inv*e1*e1;
    } else {
        g.a1=a1v; g.b1=b1v; g.a2=a2v; g.b2=b2v; g.w={c1v.x-c2v.x,c1v.y-c2v.y,c1v.z-c2v.z};
        g.e1=e1; g.a2s=a2; g.e2=e2; g.K=a2*a2*e2*e2;
    }
    return g;
}

inline long double phi_L(const GeomL& g, long double cu, long double su) {
    Vec3L r1p{-g.a1.x*su+g.b1.x*cu, -g.a1.y*su+g.b1.y*cu, -g.a1.z*su+g.b1.z*cu};
    Vec3L r1m{g.w.x+g.a1.x*cu+g.b1.x*su, g.w.y+g.a1.y*cu+g.b1.y*su, g.w.z+g.a1.z*cu+g.b1.z*su};
    long double A=-dot(g.a2,r1p), B=-dot(g.b2,r1p), C=dot(r1m,r1p), D=dot(r1m,g.b2), E=-dot(r1m,g.a2), K=g.K;
    long double R=A*A+B*B, V=A*E-B*D, C2=C*C;
    return R*(C2*(D*D+E*E)-V*V) + 2.0L*K*C*(A*A*A*E+B*B*B*D-C2*(A*E+B*D)) + K*K*(C2*C2-R*C2+A*A*B*B);
}

struct StatPt { double u, v, D, lam1, lam2; int idx; };

inline bool refine_L(const GeomL& g, long double u, long double v, StatPt& out) {
    for (int it=0;it<24;++it) {
        long double cu=cosl(u), su=sinl(u), cv=cosl(v), sv=sinl(v);
        Vec3L r1p{-g.a1.x*su+g.b1.x*cu,-g.a1.y*su+g.b1.y*cu,-g.a1.z*su+g.b1.z*cu};
        Vec3L r1pp{-g.a1.x*cu-g.b1.x*su,-g.a1.y*cu-g.b1.y*su,-g.a1.z*cu-g.b1.z*su};
        Vec3L r2p{-g.a2.x*sv+g.b2.x*cv,-g.a2.y*sv+g.b2.y*cv,-g.a2.z*sv+g.b2.z*cv};
        Vec3L r2pp{-g.a2.x*cv-g.b2.x*sv,-g.a2.y*cv-g.b2.y*sv,-g.a2.z*cv-g.b2.z*sv};
        Vec3L diff{g.w.x+g.a1.x*cu+g.b1.x*su-g.a2.x*cv-g.b2.x*sv, g.w.y+g.a1.y*cu+g.b1.y*su-g.a2.y*cv-g.b2.y*sv, g.w.z+g.a1.z*cu+g.b1.z*su-g.a2.z*cv-g.b2.z*sv};
        long double f1=dot(diff,r1p), f2=-dot(diff,r2p);
        long double n1=sqrtl(dot(r1p,r1p)), n2=sqrtl(dot(r2p,r2p)), nd=sqrtl(dot(diff,diff));
        long double rn=fabsl(f1)/max(1e-14L,n1*max(1e-7L,nd))+fabsl(f2)/max(1e-14L,n2*max(1e-7L,nd));
        long double huu=dot(r1p,r1p)+dot(diff,r1pp), hvv=dot(r2p,r2p)-dot(diff,r2pp), huv=-dot(r1p,r2p);
        long double det=huu*hvv-huv*huv;
        if (rn<1e-13L && it>=1) {
            long double tr=huu+hvv, disc=sqrtl(max(0.0L,(huu-hvv)*(huu-hvv)+4.0L*huv*huv));
            long double l1=0.5L*(tr-disc), l2=0.5L*(tr+disc), sc=max(1e-14L,max(fabsl(l1),fabsl(l2)));
            out.u=(double)atan2l(sinl(u),cosl(u)); out.v=(double)atan2l(sinl(v),cosl(v));
            out.D=(double)dot(diff,diff); out.lam1=(double)l1; out.lam2=(double)l2;
            if (l1>1e-10L*sc) out.idx=0; else if (l2<-1e-10L*sc) out.idx=2;
            else if (l1<-1e-10L*sc && l2>1e-10L*sc) out.idx=1; else out.idx=-1;
            return true;
        }
        if (fabsl(det)<1e-28L) break;
        long double du=-(hvv*f1-huv*f2)/det, dv=-(-huv*f1+huu*f2)/det;
        long double st=hypotl(du,dv); if(st>0.3L){du*=0.3L/st; dv*=0.3L/st;}
        u+=du; v+=dv;
    }
    return false;
}

struct Res {
    bool ok=false, morse=false;
    int n_stat=0, n_min=0, n_sad=0, n_max=0;
    double d11=1e9, d13=1e9, max_sad_lam1=-1e9;
    vector<StatPt> pts;
};

Res solve_L(const Params& p) {
    Res res;
    GeomL g = build_geom_L(p);
    long double vals[17];
    for (int j=0;j<17;++j) vals[j] = phi_L(g, G_DFT.cu[j], G_DFT.su[j]);
    complex<long double> c[17]; long double maxc=0;
    for (int k=0;k<=8;++k) {
        long double re=0,im=0;
        for (int j=0;j<17;++j) { re+=vals[j]*G_DFT.cr[k][j]; im+=vals[j]*G_DFT.ci[k][j]; }
        c[8+k]={re,im}; c[8-k]={re,-im}; maxc=max(maxc, hypotl(re,im));
    }
    if (maxc==0 || abs(c[16])<1e-22L*maxc) return res;
    complex<long double> inv = 1.0L/c[16]; for (int m=0;m<=16;++m) c[m]*=inv;
    complex<long double> z[16];
    for (int i=0;i<16;++i) { long double r=(i%2==0)?0.93L:1.07L, a=TWO_PI_L*(i+0.137L)/16.0L; z[i]={r*cosl(a),r*sinl(a)}; }
    bool conv=false;
    for (int it=0;it<120;++it) {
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
        if (md<1e-15L) { conv=true; break; }
    }
    if (!conv) return res;
    res.ok = true;
    array<double, 16> d; vector<long double> real_u;
    for (int i=0;i<16;++i) {
        complex<long double> zi=z[i]; long double az=abs(zi);
        long double iu=(az>1e-18L&&az<1e18L)?fabsl(logl(az)):50.0L;
        complex<long double> invz=1.0L/zi, cu=0.5L*(zi+invz), su=complex<long double>(0,-0.5L)*(zi-invz);
        complex<long double> r1px=-g.a1.x*su+g.b1.x*cu, r1py=-g.a1.y*su+g.b1.y*cu, r1pz=-g.a1.z*su+g.b1.z*cu;
        complex<long double> r1mx=g.w.x+g.a1.x*cu+g.b1.x*su, r1my=g.w.y+g.a1.y*cu+g.b1.y*su, r1mz=g.w.z+g.a1.z*cu+g.b1.z*su;
        complex<long double> A=-(g.a2.x*r1px+g.a2.y*r1py+g.a2.z*r1pz), B=-(g.b2.x*r1px+g.b2.y*r1py+g.b2.z*r1pz);
        complex<long double> C=r1mx*r1px+r1my*r1py+r1mz*r1pz, D=r1mx*g.b2.x+r1my*g.b2.y+r1mz*g.b2.z, E=-(r1mx*g.a2.x+r1my*g.a2.y+r1mz*g.a2.z);
        complex<long double> R=A*A+B*B; long double iv=50.0L;
        if (abs(R)>1e-18L) {
            complex<long double> U=A*D+B*E, V=A*E-B*D, M=-R*C*U+g.K*A*B*(2.0L*C*C-R), N=R*V+g.K*C*(B*B-A*A);
            complex<long double> s;
            if (abs(N)>1e-18L*(abs(M)+abs(R)+1e-18L)) s=-M/N;
            else {
                complex<long double> sd=sqrt(R-C*C), X1=(-A*C-B*sd)/R, Y1=(-B*C+A*sd)/R, X2=(-A*C+B*sd)/R, Y2=(-B*C-A*sd)/R;
                s = (abs(D*X1+E*Y1+g.K*X1*Y1)<=abs(D*X2+E*Y2+g.K*X2*Y2)) ? sd : -sd;
            }
            long double aw=abs((-A*C-B*s)/R + complex<long double>(0,1)*((-B*C+A*s)/R));
            iv=(aw>1e-18L&&aw<1e18L)?fabsl(logl(aw)):50.0L;
        }
        d[i] = (double)max(iu, iv);
        if (d[i] < 1e-6) real_u.push_back(arg(zi));
    }
    sort(d.begin(), d.end());
    res.d11 = d[10]; res.d13 = d[12];
    for (long double u0 : real_u) {
        long double cu=cosl(u0), su=sinl(u0);
        Vec3L r1p{-g.a1.x*su+g.b1.x*cu,-g.a1.y*su+g.b1.y*cu,-g.a1.z*su+g.b1.z*cu};
        Vec3L r1m{g.w.x+g.a1.x*cu+g.b1.x*su,g.w.y+g.a1.y*cu+g.b1.y*su,g.w.z+g.a1.z*cu+g.b1.z*su};
        long double A=-dot(g.a2,r1p), B=-dot(g.b2,r1p), C=dot(r1m,r1p), R=A*A+B*B;
        vector<long double> vc;
        if (R>1e-16L) {
            long double disc=R-C*C;
            if (disc>=-1e-6L*R) {
                long double sd=sqrtl(max(0.0L,disc));
                vc.push_back(atan2l((-B*C+A*sd)/R,(-A*C-B*sd)/R));
                vc.push_back(atan2l((-B*C-A*sd)/R,(-A*C+B*sd)/R));
            }
        } else for(int k=0;k<8;++k) vc.push_back(TWO_PI_L*k/8.0L);
        for (long double v0 : vc) {
            StatPt sp;
            if (refine_L(g, u0, v0, sp)) {
                bool dup=false;
                for (const auto& q : res.pts)
                    if (hypot(atan2(sin(q.u-sp.u),cos(q.u-sp.u)), atan2(sin(q.v-sp.v),cos(q.v-sp.v)))<1e-5) { dup=true; break; }
                if (!dup) res.pts.push_back(sp);
            }
        }
    }
    res.n_stat=(int)res.pts.size(); int ndeg=0;
    for (const auto& sp : res.pts) {
        if (sp.idx==0) res.n_min++;
        else if (sp.idx==1) { res.n_sad++; res.max_sad_lam1=max(res.max_sad_lam1, sp.lam1); }
        else if (sp.idx==2) res.n_max++;
        else ndeg++;
    }
    res.morse = (ndeg==0 && (res.n_min - res.n_sad + res.n_max == 0));
    return res;
}

template <typename ObjFn>
pair<double, vector<double>> nelder_mead(vector<double> x0, const vector<double>& step, ObjFn obj, int max_iter = 320) {
    int n = (int)x0.size();
    vector<vector<double>> sim(n + 1, x0); vector<double> f(n + 1);
    f[0] = obj(sim[0]);
    for (int i=0;i<n;++i) { sim[i+1][i]+=step[i]; f[i+1]=obj(sim[i+1]); }
    vector<int> idx(n + 1); iota(idx.begin(), idx.end(), 0);
    for (int it=0;it<max_iter;++it) {
        sort(idx.begin(), idx.end(), [&](int a,int b){return f[a]<f[b];});
        int best=idx[0], worst=idx[n], sec=idx[n-1];
        if (f[best] < -1e8 || fabs(f[worst]-f[best]) < 1e-12) break;
        vector<double> cen(n,0.0);
        for(int k=0;k<n;++k) for(int d=0;d<n;++d) cen[d]+=sim[idx[k]][d];
        for(int d=0;d<n;++d) cen[d]/=n;
        vector<double> xr(n); for(int d=0;d<n;++d) xr[d]=cen[d]+(cen[d]-sim[worst][d]);
        double fr=obj(xr);
        if (fr<f[sec] && fr>=f[best]) { sim[worst]=xr; f[worst]=fr; }
        else if (fr<f[best]) {
            vector<double> xe(n); for(int d=0;d<n;++d) xe[d]=cen[d]+2.0*(xr[d]-cen[d]);
            double fe=obj(xe); if(fe<fr){sim[worst]=xe; f[worst]=fe;} else {sim[worst]=xr; f[worst]=fr;}
        } else {
            vector<double> xc(n); for(int d=0;d<n;++d) xc[d]=cen[d]+0.5*((fr<f[worst]?xr[d]:sim[worst][d])-cen[d]);
            double fc=obj(xc);
            if(fc<min(fr,f[worst])){sim[worst]=xc; f[worst]=fc;}
            else for(int k=1;k<=n;++k){int id=idx[k]; for(int d=0;d<n;++d) sim[id][d]=sim[best][d]+0.5*(sim[id][d]-sim[best][d]); f[id]=obj(sim[id]);}
        }
    }
    sort(idx.begin(), idx.end(), [&](int a,int b){return f[a]<f[b];});
    return {f[idx[0]], sim[idx[0]]};
}

int main() {
    cout << "=== HARVESTING (4,5,1) CONFOCAL CONFIGS & HUNTING (4,5,1) -> (5,6,1) ===\n" << flush;
    mutex mtx;
    vector<Params> seeds451;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0x451561451ULL ^ (uint64_t)(tid * 999983 + 7));
        uniform_real_distribution<double> U(0,1);
        vector<Params> loc;
        #pragma omp for schedule(dynamic, 512)
        for (int i=0;i<250000;++i) {
            Params p;
            if (i % 2 == 0) {
                // Near-perpendicular / tilted region where 4-min occurs
                p.inc = PI*0.5 + (U(rng)-0.5)*1.2;
                p.Om = PI + (U(rng)-0.5)*1.6; p.om = (U(rng)-0.5)*1.6;
                p.a2 = 0.2 + 0.8*U(rng); p.e1 = 0.2 + 0.79*U(rng); p.e2 = 0.2 + 0.79*U(rng);
            } else {
                p.inc = PI*U(rng); p.Om = TWO_PI*U(rng); p.om = TWO_PI*U(rng);
                p.a2 = 0.05 + 0.95*U(rng); p.e1 = 0.05 + 0.94*U(rng); p.e2 = 0.05 + 0.94*U(rng);
            }
            auto r = solve_L(p);
            if (!r.ok || !r.morse) continue;
            if (r.n_min >= 5) {
                lock_guard<mutex> lk(mtx);
                cout << "!!! SHOCK SAMPLE 5+ MIN: (" << r.n_min << "," << r.n_sad << "," << r.n_max << ") a2="
                     << p.a2 << " e1=" << p.e1 << " e2=" << p.e2 << " inc=" << p.inc << " Om=" << p.Om << " om=" << p.om << "\n" << flush;
            }
            if (r.n_min == 4 && r.n_max == 1 && loc.size() < 25) loc.push_back(p);
        }
        lock_guard<mutex> lk(mtx);
        seeds451.insert(seeds451.end(), loc.begin(), loc.end());
    }
    cout << "  Harvested " << seeds451.size() << " genuine (4,5,1) confocal seeds!\n";
    if (!seeds451.empty()) {
        auto r0 = solve_L(seeds451[0]);
        cout << "  Sample (4,5,1): a2=" << fixed << setprecision(6) << seeds451[0].a2
             << " e1=" << seeds451[0].e1 << " e2=" << seeds451[0].e2
             << " Om=" << seeds451[0].Om << " inc=" << seeds451[0].inc << " om=" << seeds451[0].om
             << " | d11=" << r0.d11 << " d13=" << r0.d13 << " max_sad_lam1=" << r0.max_sad_lam1 << "\n" << flush;
    }

    // Adversarial NM from ALL harvested (4,5,1) seeds trying to drag d11 -> 0 while KEEPING n_max == 1 AND n_min >= 4!
    int n_try = min((int)seeds451.size(), 180);
    double best_d11_451 = 1e9; Params best_d11_p{};
    double best_sad_451 = -1e9; Params best_sad_p{};
    int hit_5min = 0, trans_to_462 = 0;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int k = 0; k < n_try; ++k) {
        Params p0 = seeds451[k];
        int mode = k % 2; // 0: minimize d11 keeping (4,5,1); 1: push saddle lam1->0 keeping (4,5,1)
        auto obj = [&](const vector<double>& x) -> double {
            Params p{max(1e-3,min(1.0,x[0])), max(1e-3,min(0.995,x[1])), max(1e-3,min(0.995,x[2])), x[3], max(0.0,min(PI,x[4])), x[5]};
            if (fabs(p.a2-1.0)+fabs(p.e1-p.e2)+fabs(sin(p.inc))+fabs(sin(0.5*(p.Om+p.om))) < 3e-3) return 100.0;
            auto r = solve_L(p);
            if (!r.ok || !r.morse) return 50.0;
            if (r.n_min >= 5) return -1e9 - r.n_min;
            if (mode == 0) {
                // Keep n_min >= 4 AND n_max == 1 while dragging 6th complex pair d11 -> 0!
                return r.d11 + 5.0 * max(0, 4 - r.n_min) + 5.0 * max(0, r.n_max - 1);
            } else {
                return -r.max_sad_lam1 + 5.0 * max(0, 4 - r.n_min) + 5.0 * max(0, r.n_max - 1);
            }
        };
        vector<double> x0 = {p0.a2, p0.e1, p0.e2, p0.Om, p0.inc, p0.om};
        auto [v1, xb1] = nelder_mead(x0, {0.06, 0.06, 0.06, 0.12, 0.12, 0.12}, obj, 300);
        auto [v2, xb2] = nelder_mead(xb1, {0.01, 0.01, 0.01, 0.02, 0.02, 0.02}, obj, 250);
        Params pf{max(1e-3,min(1.0,xb2[0])), max(1e-3,min(0.995,xb2[1])), max(1e-3,min(0.995,xb2[2])), xb2[3], max(0.0,min(PI,xb2[4])), xb2[5]};
        auto rf = solve_L(pf);
        if (!rf.ok || !rf.morse) continue;
        lock_guard<mutex> lk(mtx);
        if (rf.n_min >= 5) {
            hit_5min++;
            cout << "!!! SHOCK (5,6,1) COUNTEREXAMPLE FOUND: (" << rf.n_min << "," << rf.n_sad << "," << rf.n_max << ") a2="
                 << setprecision(10) << pf.a2 << " e1=" << pf.e1 << " e2=" << pf.e2
                 << " Om=" << pf.Om << " inc=" << pf.inc << " om=" << pf.om << "\n" << flush;
        }
        if (rf.n_min == 4 && rf.n_max == 2) trans_to_462++;
        if (rf.n_min == 4 && rf.n_max == 1) {
            if (rf.d11 < best_d11_451) { best_d11_451 = rf.d11; best_d11_p = pf; }
            if (rf.max_sad_lam1 > best_sad_451) { best_sad_451 = rf.max_sad_lam1; best_sad_p = pf; }
        }
    }

    cout << "=== RESULTS OF (4,5,1) -> (5,6,1) ADVERSARIAL ATTACK ===\n";
    cout << "  5+ min hits: " << hit_5min << " | transitions to (4,6,2): " << trans_to_462 << "\n";
    cout << "  Smallest d11 while staying (4,5,1): " << setprecision(6) << best_d11_451 << "\n";
    if (best_d11_451 < 1e8) {
        cout << "    at a2=" << best_d11_p.a2 << " e1=" << best_d11_p.e1 << " e2=" << best_d11_p.e2
             << " Om=" << best_d11_p.Om << " inc=" << best_d11_p.inc << " om=" << best_d11_p.om << "\n";
    }
    cout << "  Largest saddle lam1 while staying (4,5,1): " << best_sad_451 << "\n";
    if (best_sad_451 > -1e8) {
        cout << "    at a2=" << best_sad_p.a2 << " e1=" << best_sad_p.e1 << " e2=" << best_sad_p.e2
             << " Om=" << best_sad_p.Om << " inc=" << best_sad_p.inc << " om=" << best_sad_p.om << "\n";
    }
    return 0;
}
