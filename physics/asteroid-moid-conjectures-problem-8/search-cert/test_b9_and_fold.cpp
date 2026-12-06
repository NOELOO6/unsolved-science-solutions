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
    Vec3L a1v{1,0,0}, b1v{0,b1n,0}, c1v{-e1,0,0}, a2v{a2*P.x,a2*P.y,a2*P.z}, b2v{a2*b2n*Q.x,a2*b2n*Q.y,a2*b2n*Q.z}, c2v{-a2*e2*P.x,-a2*e2*P.y,-a2*e2*P.z};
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

template <int N>
array<long double, N> sym_eigs_L(long double M[N][N]) {
    long double A[N][N];
    for (int i=0;i<N;++i) for (int j=0;j<N;++j) A[i][j]=M[i][j];
    for (int it=0;it<70*N*N;++it) {
        int p=0, q=1; long double mx=0;
        for (int i=0;i<N;++i) for (int j=i+1;j<N;++j) if (fabsl(A[i][j])>mx){mx=fabsl(A[i][j]); p=i; q=j;}
        if (mx < 1e-16L * (1.0L + fabsl(A[p][p]) + fabsl(A[q][q]))) break;
        long double th = (fabsl(A[p][p]-A[q][q])<1e-18L) ? 0.7853981633974483096L : 0.5L*atan2l(2.0L*A[p][q], A[p][p]-A[q][q]);
        long double c=cosl(th), s=sinl(th);
        for (int i=0;i<N;++i) if (i!=p && i!=q) {
            long double aip=A[i][p], aiq=A[i][q];
            A[i][p]=A[p][i]=c*aip+s*aiq; A[i][q]=A[q][i]=-s*aip+c*aiq;
        }
        long double app=A[p][p], aqq=A[q][q], apq=A[p][q];
        A[p][p]=c*c*app+2*s*c*apq+s*s*aqq; A[q][q]=s*s*app-2*s*c*apq+c*c*aqq; A[p][q]=A[q][p]=0.0L;
    }
    array<long double, N> e; for (int i=0;i<N;++i) e[i]=A[i][i];
    sort(e.begin(), e.end());
    return e;
}

// B9 = {1, cf1, sf1, cf2, sf2, 1/(r1+r2), (r1-r2)/(r1+r2), sf1/(r1+r2), sf2/(r1+r2)}
double eval_b9(double a2, double e1, double e2, double Om, double inc, double om) {
    GeomL g = build_geom_L(a2, e1, e2, Om, inc, om);
    long double vals[17];
    for (int j=0;j<17;++j) vals[j] = phi_L(g, G_DFT.cu[j], G_DFT.su[j]);
    complex<long double> c[17]; long double maxc=0;
    for (int k=0;k<=8;++k) {
        long double re=0,im=0;
        for (int j=0;j<17;++j) { re+=vals[j]*G_DFT.cr[k][j]; im+=vals[j]*G_DFT.ci[k][j]; }
        c[8+k]={re,im}; c[8-k]={re,-im}; maxc=max(maxc, hypotl(re,im));
    }
    if (maxc==0 || abs(c[16])<1e-22L*maxc) return -1e9;
    complex<long double> inv = 1.0L/c[16]; for (int m=0;m<=16;++m) c[m]*=inv;
    complex<long double> z[16];
    for (int i=0;i<16;++i) { long double r=(i%2==0)?0.93L:1.07L, a=TWO_PI_L*(i+0.137L)/16.0L; z[i]={r*cosl(a),r*sinl(a)}; }
    bool conv=false;
    for (int it=0;it<130;++it) {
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
    if (!conv) return -1e9;

    long double M9[9][9]={{0}};
    for (int i=0;i<16;++i) {
        complex<long double> zi=z[i], invz=1.0L/zi;
        complex<long double> cu=0.5L*(zi+invz), su=complex<long double>(0,-0.5L)*(zi-invz);
        complex<long double> r1px=-g.a1.x*su+g.b1.x*cu, r1py=-g.a1.y*su+g.b1.y*cu, r1pz=-g.a1.z*su+g.b1.z*cu;
        complex<long double> r1mx=g.w.x+g.a1.x*cu+g.b1.x*su, r1my=g.w.y+g.a1.y*cu+g.b1.y*su, r1mz=g.w.z+g.a1.z*cu+g.b1.z*su;
        complex<long double> A=-(g.a2.x*r1px+g.a2.y*r1py+g.a2.z*r1pz), B=-(g.b2.x*r1px+g.b2.y*r1py+g.b2.z*r1pz);
        complex<long double> C=r1mx*r1px+r1my*r1py+r1mz*r1pz, D=r1mx*g.b2.x+r1my*g.b2.y+r1mz*g.b2.z, E=-(r1mx*g.a2.x+r1my*g.a2.y+r1mz*g.a2.z);
        complex<long double> R=A*A+B*B;
        if (abs(R)<1e-16L) return -1e9;
        complex<long double> U=A*D+B*E, V=A*E-B*D, M=-R*C*U+g.K*A*B*(2.0L*C*C-R), N=R*V+g.K*C*(B*B-A*A);
        complex<long double> s;
        if (abs(N)>1e-16L*(abs(M)+abs(R)+1e-16L)) s=-M/N;
        else {
            complex<long double> sd=sqrt(R-C*C), X1=(-A*C-B*sd)/R, Y1=(-B*C+A*sd)/R, X2=(-A*C+B*sd)/R, Y2=(-B*C-A*sd)/R;
            s = (abs(D*X1+E*Y1+g.K*X1*Y1)<=abs(D*X2+E*Y2+g.K*X2*Y2)) ? sd : -sd;
        }
        complex<long double> cv=(-A*C-B*s)/R, sv=(-B*C+A*s)/R;
        complex<long double> r1n = 1.0L - g.e1*cu, r2n = 1.0L - g.e2*cv;
        complex<long double> r1 = r1n, r2 = g.a2s * r2n;
        if (abs(r1n)<1e-11L || abs(r2n)<1e-11L || abs(r1+r2)<1e-11L) return -1e9;
        complex<long double> cf1=(cu-g.e1)/r1n, sf1=g.b1n*su/r1n;
        complex<long double> cf2=(cv-g.e2)/r2n, sf2=g.b2n*sv/r2n;
        complex<long double> invs = 1.0L / (r1 + r2);
        complex<long double> difs = (r1 - r2) * invs;
        complex<long double> v[9] = {1.0L, cf1, sf1, cf2, sf2, invs, difs, sf1*invs, sf2*invs};
        for(int a=0;a<9;++a) for(int b=0;b<9;++b) M9[a][b]+=(v[a]*v[b]).real();
    }
    return (double)sym_eigs_L<9>(M9)[1];
}

int main() {
    // 1. 100k random + near-coincidence + near-e=1/0 test of B9
    int tot=0, fails=0; double max_l2 = -1e18; array<double,6> wp{};
    mutex mtx;
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xB9B9B9B9ULL ^ (uint64_t)(tid*999983+19));
        uniform_real_distribution<double> U(0,1);
        int lt=0, lf=0; double lm=-1e18; array<double,6> lw{};
        #pragma omp for schedule(dynamic, 512)
        for (int i=0;i<100000;++i) {
            double a2, e1, e2, Om, inc, om;
            if (i % 5 == 0) { // near coincidence!
                e1 = 0.05 + 0.94*U(rng); e2 = min(0.999, max(0.01, e1 + (U(rng)-0.5)*0.05));
                a2 = 0.95 + 0.05*U(rng); inc = 0.002 + 0.08*U(rng);
                Om = TWO_PI*U(rng); om = -Om + (U(rng)-0.5)*0.1;
            } else if (i % 5 == 1) { // extreme e->1 or e->0
                e1 = (U(rng)<0.5) ? (0.005+0.05*U(rng)) : (0.95+0.049*U(rng));
                e2 = (U(rng)<0.5) ? (0.005+0.05*U(rng)) : (0.95+0.049*U(rng));
                a2 = 0.01 + 0.99*U(rng); Om = TWO_PI*U(rng); inc = 0.002 + (PI-0.004)*U(rng); om = TWO_PI*U(rng);
            } else {
                a2 = 0.01 + 0.99*U(rng); e1 = 0.01 + 0.98*U(rng); e2 = 0.01 + 0.98*U(rng);
                Om = TWO_PI*U(rng); inc = 0.002 + (PI-0.004)*U(rng); om = TWO_PI*U(rng);
            }
            double l2 = eval_b9(a2, e1, e2, Om, inc, om);
            if (l2 < -1e8) continue;
            lt++; if (l2 >= 0) lf++;
            if (l2 > lm) { lm = l2; lw = {a2,e1,e2,Om,inc,om}; }
        }
        lock_guard<mutex> lk(mtx);
        tot+=lt; fails+=lf; if (lm > max_l2) { max_l2=lm; wp=lw; }
    }
    cout << "B9 100k stratified (" << tot << " ok): fails(>=0)=" << fails << " max lam2=" << setprecision(6) << max_l2
         << " at a2=" << wp[0] << " e1=" << wp[1] << " e2=" << wp[2] << " inc=" << wp[4] << "\n" << flush;

    // 2. Heavy 6D DE maximizing lam2(B9) over ALL [0.005,1] x [0.005,0.999]^2 x SO(3)
    const int POP = 144, GENS = 220;
    vector<vector<double>> pop(POP); vector<double> fit(POP);
    mt19937_64 rng0(0xBEEF0009ULL); uniform_real_distribution<double> U(0,1);
    for(int i=0;i<POP;++i) pop[i]={0.01+0.99*U(rng0), 0.01+0.98*U(rng0), 0.01+0.98*U(rng0), TWO_PI*U(rng0), 0.003+(PI-0.006)*U(rng0), TWO_PI*U(rng0)};
    auto ev = [&](const vector<double>& x) -> double {
        double a2=max(0.005,min(1.0,x[0])), e1=max(0.005,min(0.999,x[1])), e2=max(0.005,min(0.999,x[2]));
        double Om=x[3], inc=max(0.002,min(PI-0.002,x[4])), om=x[5];
        if (fabs(a2-1.0)+fabs(e1-e2)+fabs(sin(inc))+fabs(sin(0.5*(Om+om))) < 5e-3) return -1e9;
        return eval_b9(a2,e1,e2,Om,inc,om);
    };
    #pragma omp parallel for schedule(dynamic, 2)
    for(int i=0;i<POP;++i) fit[i]=ev(pop[i]);
    for(int gen=0;gen<GENS;++gen) {
        auto np=pop; auto nf=fit; int bi=(int)(max_element(fit.begin(),fit.end())-fit.begin());
        #pragma omp parallel for schedule(dynamic, 2)
        for(int i=0;i<POP;++i) {
            mt19937_64 rng(0x90909090ULL ^ ((uint64_t)gen*7919 + i*3571));
            uniform_int_distribution<int> Ri(0,POP-1); uniform_real_distribution<double> U2(0,1);
            int a,b,c; do{a=Ri(rng);}while(a==i); do{b=Ri(rng);}while(b==i||b==a); do{c=Ri(rng);}while(c==i||c==a||c==b);
            double F=0.5; auto cand=pop[i]; int jr=Ri(rng)%6;
            for(int d=0;d<6;++d) if(d==jr||U2(rng)<0.8) cand[d]=(gen%2==0)?pop[bi][d]+F*(pop[a][d]-pop[b][d]):pop[a][d]+F*(pop[b][d]-pop[c][d]);
            double fc=ev(cand); if(fc>fit[i]){np[i]=cand; nf[i]=fc;}
        }
        pop=np; fit=nf;
    }
    int bi=(int)(max_element(fit.begin(),fit.end())-fit.begin());
    cout << "B9 Adversarial 6D DE MAX lam2 = " << setprecision(8) << fit[bi]
         << " at a2=" << max(0.005,min(1.0,pop[bi][0])) << " e1=" << max(0.005,min(0.999,pop[bi][1]))
         << " e2=" << max(0.005,min(0.999,pop[bi][2])) << " inc=" << max(0.002,min(PI-0.002,pop[bi][4]))
         << " Om=" << fmod(pop[bi][3]+100*TWO_PI,TWO_PI) << " om=" << fmod(pop[bi][5]+100*TWO_PI,TWO_PI) << "\n";
    return 0;
}
