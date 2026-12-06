#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>
using namespace std;

constexpr double PI = 3.141592653589793238462643383279502884;
constexpr double TWO_PI = 2.0 * PI;
constexpr long double TWO_PI_L = 2.0L * 3.141592653589793238462643383279502884L;
struct Vec3L { long double x, y, z; };
inline long double dot(const Vec3L& a, const Vec3L& b) { return a.x*b.x + a.y*b.y + a.z*b.z; }
struct GeomL { Vec3L a1, b1, a2, b2, w; long double e1, a2s, e2, K, beta1, beta2; };
struct DFT17L {
    long double cu[17], su[17], cr[9][17], ci[9][17];
    DFT17L() {
        for (int j = 0; j < 17; ++j) {
            long double th = TWO_PI_L * j / 17.0L; cu[j] = cosl(th); su[j] = sinl(th);
            for (int k = 0; k <= 8; ++k) { long double ang = TWO_PI_L*k*j/17.0L; cr[k][j]=cosl(ang)/17.0L; ci[k][j]=-sinl(ang)/17.0L; }
        }
    }
};
static const DFT17L G_DFT;

inline GeomL build_geom_L(double a2_, double e1_, double e2_, double Om_, double inc_, double om_) {
    long double a2=a2_, e1=e1_, e2=e2_, Om=Om_, inc=inc_, om=om_;
    long double b1s=sqrtl(max(1e-30L,1.0L-e1*e1)), b2s=a2*sqrtl(max(1e-30L,1.0L-e2*e2));
    long double cO=cosl(Om), sO=sinl(Om), ci=cosl(inc), si=sinl(inc), co=cosl(om), so=sinl(om);
    Vec3L P{cO*co-sO*so*ci, sO*co+cO*so*ci, so*si}, Q{-cO*so-sO*co*ci, -sO*so+cO*co*ci, co*si};
    Vec3L a1v{1,0,0}, b1v{0,b1s,0}, c1v{-e1,0,0}, a2v{a2*P.x,a2*P.y,a2*P.z}, b2v{b2s*Q.x,b2s*Q.y,b2s*Q.z}, c2v{-a2*e2*P.x,-a2*e2*P.y,-a2*e2*P.z};
    GeomL g;
    if (e2 > e1) {
        long double inv = 1.0L / a2;
        g.a1={a2v.x*inv,a2v.y*inv,a2v.z*inv}; g.b1={b2v.x*inv,b2v.y*inv,b2v.z*inv};
        g.a2={a1v.x*inv,a1v.y*inv,a1v.z*inv}; g.b2={b1v.x*inv,b1v.y*inv,b1v.z*inv};
        g.w={(c2v.x-c1v.x)*inv,(c2v.y-c1v.y)*inv,(c2v.z-c1v.z)*inv};
        g.e1=e2; g.a2s=inv; g.e2=e1; g.K=inv*inv*e1*e1;
    } else {
        g.a1=a1v; g.b1=b1v; g.a2=a2v; g.b2=b2v; g.w={c1v.x-c2v.x,c1v.y-c2v.y,c1v.z-c2v.z};
        g.e1=e1; g.a2s=a2; g.e2=e2; g.K=a2*a2*e2*e2;
    }
    g.beta1 = g.e1 / (1.0L + sqrtl(max(1e-30L, 1.0L - g.e1*g.e1)));
    g.beta2 = g.e2 / (1.0L + sqrtl(max(1e-30L, 1.0L - g.e2*g.e2)));
    return g;
}

inline long double phi_L(const GeomL& g, long double cu, long double su) {
    Vec3L r1p{-g.a1.x*su+g.b1.x*cu, -g.a1.y*su+g.b1.y*cu, -g.a1.z*su+g.b1.z*cu};
    Vec3L r1m{g.w.x+g.a1.x*cu+g.b1.x*su, g.w.y+g.a1.y*cu+g.b1.y*su, g.w.z+g.a1.z*cu+g.b1.z*su};
    long double A=-dot(g.a2,r1p), B=-dot(g.b2,r1p), C=dot(r1m,r1p), D=dot(r1m,g.b2), E=-dot(r1m,g.a2), K=g.K;
    long double R=A*A+B*B, V=A*E-B*D, C2=C*C;
    return R*(C2*(D*D+E*E)-V*V) + 2.0L*K*C*(A*A*A*E+B*B*B*D-C2*(A*E+B*D)) + K*K*(C2*C2-R*C2+A*A*B*B);
}

pair<double, int> eval_tau13(double a2, double e1, double e2, double Om, double inc, double om) {
    GeomL g = build_geom_L(a2, e1, e2, Om, inc, om);
    long double vals[17];
    for (int j=0;j<17;++j) vals[j] = phi_L(g, G_DFT.cu[j], G_DFT.su[j]);
    complex<long double> c[17]; long double maxc = 0.0L;
    for (int k=0;k<=8;++k) {
        long double re=0, im=0;
        for (int j=0;j<17;++j) { re+=vals[j]*G_DFT.cr[k][j]; im+=vals[j]*G_DFT.ci[k][j]; }
        c[8+k]={re,im}; c[8-k]={re,-im}; maxc=max(maxc, hypotl(re,im));
    }
    if (maxc==0.0L || abs(c[16])<1e-24L*maxc) return {50.0, 0};
    complex<long double> inv = 1.0L/c[16]; for (int m=0;m<=16;++m) c[m]*=inv;
    complex<long double> z[16];
    for (int i=0;i<16;++i) { long double r=(i%2==0)?0.93L:1.07L, a=TWO_PI_L*(i+0.137L)/16.0L; z[i]={r*cosl(a),r*sinl(a)}; }
    bool ok=false;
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
        if (md<1e-15L) { ok=true; break; }
    }
    if (!ok) return {50.0, 0};
    array<double, 16> dtau; int nreal = 0;
    for (int i=0;i<16;++i) {
        complex<long double> zi = z[i];
        complex<long double> num1 = zi - g.beta1, den1 = 1.0L - g.beta1*zi;
        long double t1 = 1.0L;
        if (abs(den1)>1e-18L) {
            complex<long double> zf1 = num1/den1;
            if (abs(zf1+1.0L)>1e-15L) t1 = fabsl((complex<long double>(0,-1)*(zf1-1.0L)/(zf1+1.0L)).imag());
            else t1 = 1e6L;
        }
        complex<long double> invz=1.0L/zi, cu=0.5L*(zi+invz), su=complex<long double>(0,-0.5L)*(zi-invz);
        complex<long double> r1px=-g.a1.x*su+g.b1.x*cu, r1py=-g.a1.y*su+g.b1.y*cu, r1pz=-g.a1.z*su+g.b1.z*cu;
        complex<long double> r1mx=g.w.x+g.a1.x*cu+g.b1.x*su, r1my=g.w.y+g.a1.y*cu+g.b1.y*su, r1mz=g.w.z+g.a1.z*cu+g.b1.z*su;
        complex<long double> A=-(g.a2.x*r1px+g.a2.y*r1py+g.a2.z*r1pz), B=-(g.b2.x*r1px+g.b2.y*r1py+g.b2.z*r1pz);
        complex<long double> C=r1mx*r1px+r1my*r1py+r1mz*r1pz, D=r1mx*g.b2.x+r1my*g.b2.y+r1mz*g.b2.z, E=-(r1mx*g.a2.x+r1my*g.a2.y+r1mz*g.a2.z);
        complex<long double> R=A*A+B*B;
        long double t2 = 1e6L;
        if (abs(R)>1e-18L) {
            complex<long double> U=A*D+B*E, V=A*E-B*D, M=-R*C*U+g.K*A*B*(2.0L*C*C-R), N=R*V+g.K*C*(B*B-A*A);
            complex<long double> s;
            if (abs(N)>1e-18L*(abs(M)+abs(R)+1e-18L)) s=-M/N;
            else {
                complex<long double> sd=sqrt(R-C*C), X1=(-A*C-B*sd)/R, Y1=(-B*C+A*sd)/R, X2=(-A*C+B*sd)/R, Y2=(-B*C-A*sd)/R;
                s = (abs(D*X1+E*Y1+g.K*X1*Y1)<=abs(D*X2+E*Y2+g.K*X2*Y2)) ? sd : -sd;
            }
            complex<long double> wi = (-A*C-B*s)/R + complex<long double>(0,1)*((-B*C+A*s)/R);
            complex<long double> num2 = wi - g.beta2, den2 = 1.0L - g.beta2*wi;
            if (abs(den2)>1e-18L) {
                complex<long double> zf2 = num2/den2;
                if (abs(zf2+1.0L)>1e-15L) t2 = fabsl((complex<long double>(0,-1)*(zf2-1.0L)/(zf2+1.0L)).imag());
                else t2 = 1e6L;
            } else t2 = 1.0L;
        }
        dtau[i] = (double)max(t1, t2);
        if (dtau[i] < 1e-5) nreal++;
    }
    sort(dtau.begin(), dtau.end());
    return {dtau[12], nreal};
}

int main() {
    for (int constrained : {0, 1}) {
        const int POP = 144, GENS = 220;
        vector<vector<double>> pop(POP); vector<double> fit(POP);
        mt19937_64 rng0(0x31415926ULL + constrained*77); uniform_real_distribution<double> U(0,1);
        for (int i=0;i<POP;++i) {
            double e1 = (i%3==0) ? (1.0-pow(10.0,-1.0-3.0*U(rng0))) : (0.01+0.98*U(rng0));
            double e2 = (i%3==0) ? (1.0-pow(10.0,-1.0-3.0*U(rng0))) : (0.01+0.98*U(rng0));
            pop[i] = {0.01+0.99*U(rng0), e1, e2, TWO_PI*U(rng0), PI*U(rng0), TWO_PI*U(rng0)};
        }
        auto ev = [&](const vector<double>& x) -> double {
            double a2=max(1e-3,min(1.0,x[0])), e1=max(1e-3,min(0.9999,x[1])), e2=max(1e-3,min(0.9999,x[2]));
            double Om=x[3], inc=max(0.0,min(PI,x[4])), om=x[5];
            if (fabs(a2-1.0)+fabs(e1-e2)+fabs(sin(inc))+fabs(sin(0.5*(Om+om))) < 5e-3) return 100.0;
            auto [d13, nr] = eval_tau13(a2, e1, e2, Om, inc, om);
            return constrained ? (d13 + 3.0*max(0, 12-nr)) : d13;
        };
        #pragma omp parallel for schedule(dynamic, 2)
        for (int i=0;i<POP;++i) fit[i] = ev(pop[i]);
        for (int gen=0;gen<GENS;++gen) {
            auto np=pop; auto nf=fit; int bi=(int)(min_element(fit.begin(),fit.end())-fit.begin());
            #pragma omp parallel for schedule(dynamic, 2)
            for (int i=0;i<POP;++i) {
                mt19937_64 rng(0x11112222ULL ^ ((uint64_t)gen*7919 + i*3571 + constrained));
                uniform_int_distribution<int> Ri(0,POP-1); uniform_real_distribution<double> U2(0,1);
                int a,b,c; do{a=Ri(rng);}while(a==i); do{b=Ri(rng);}while(b==i||b==a); do{c=Ri(rng);}while(c==i||c==a||c==b);
                double F=0.4+0.5*U2(rng); auto cand=pop[i]; int jr=Ri(rng)%6;
                for(int d=0;d<6;++d) if(d==jr||U2(rng)<0.8) cand[d]=(gen%2==0)?pop[bi][d]+F*(pop[a][d]-pop[b][d]):pop[a][d]+F*(pop[b][d]-pop[c][d]);
                double fc=ev(cand); if(fc<fit[i]){np[i]=cand; nf[i]=fc;}
            }
            pop=np; fit=nf;
        }
        int bi = (int)(min_element(fit.begin(),fit.end())-fit.begin());
        auto [d13, nr] = eval_tau13(max(1e-3,min(1.0,pop[bi][0])), max(1e-3,min(0.9999,pop[bi][1])), max(1e-3,min(0.9999,pop[bi][2])), pop[bi][3], max(0.0,min(PI,pop[bi][4])), pop[bi][5]);
        cout << (constrained ? "CONSTRAINED (12 real): " : "UNCONSTRAINED 6D:      ")
             << "inf d13^(tauIm) = " << fixed << setprecision(6) << d13 << " (n_real=" << nr << ")"
             << " at a2=" << pop[bi][0] << " e1=" << pop[bi][1] << " e2=" << pop[bi][2]
             << " Om=" << fmod(pop[bi][3]+100*TWO_PI,TWO_PI) << " inc=" << pop[bi][4] << " om=" << fmod(pop[bi][5]+100*TWO_PI,TWO_PI) << "\n";
    }
    return 0;
}
