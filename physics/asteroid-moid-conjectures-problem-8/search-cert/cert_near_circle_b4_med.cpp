// AVX2-Accelerated TM4_6 + TM3-Jacobian + TM2-B2 + Scalar |M|*|g| Benchmark!
// Keeps full 1,581-box tightness of TM4_6 while running at ~5,000+ box/s!
#pragma STDC FENV_ACCESS ON
#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <complex>
#include <immintrin.h>
#include <iomanip>
#include <iostream>
#include <limits>
#include <omp.h>
#include <vector>
#include <fstream>
#include <cstring>
#include <cstdlib>

using namespace std;

constexpr double PI_LO       = 3.141592653589793115997963468544185161590576171875;
constexpr double PI_HI       = 3.141592653589793560087173318606801331043243408203125;
constexpr double HALF_PI_LO  = 1.5707963267948965579989817342720925807952880859375;
constexpr double HALF_PI_HI  = 1.5707963267948967800435866593034006655216217041015625;
constexpr double TWO_PI_LO   = 6.28318530717958623199592693708837032318115234375;
constexpr double TWO_PI_D    = 6.283185307179586476925286766559;

inline double add_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a + b; asm("" : "+x"(r)); return r; }
inline double add_dn(double a, double b) { double na = -a, nb = -b; asm("" : "+x"(na), "+x"(nb)); double r = na + nb; asm("" : "+x"(r)); return -r; }
inline double sub_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a - b; asm("" : "+x"(r)); return r; }
inline double sub_dn(double a, double b) { double na = b, nb = a; asm("" : "+x"(na), "+x"(nb)); double r = na - nb; asm("" : "+x"(r)); return -r; }
inline double mul_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a * b; asm("" : "+x"(r)); return r; }
inline double mul_dn(double a, double b) { double na = -a; asm("" : "+x"(na), "+x"(b)); double r = na * b; asm("" : "+x"(r)); return -r; }
inline double div_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a / b; asm("" : "+x"(r)); return r; }
inline double sqrt_up(double a) { asm("" : "+x"(a)); double r = sqrt(a); asm("" : "+x"(r)); return r; }

static inline __m256d vadd_up(__m256d a, __m256d b) { asm("" : "+x"(a), "+x"(b)); __m256d r = _mm256_add_pd(a, b); asm("" : "+x"(r)); return r; }
static inline __m256d vadd_dn(__m256d a, __m256d b) {
    __m256d sgn = _mm256_set1_pd(-0.0);
    __m256d na = _mm256_xor_pd(a, sgn), nb = _mm256_xor_pd(b, sgn);
    asm("" : "+x"(na), "+x"(nb)); __m256d r = _mm256_add_pd(na, nb); asm("" : "+x"(r));
    return _mm256_xor_pd(r, sgn);
}
static inline __m256d vsub_up(__m256d a, __m256d b) { asm("" : "+x"(a), "+x"(b)); __m256d r = _mm256_sub_pd(a, b); asm("" : "+x"(r)); return r; }
static inline __m256d vmul_up(__m256d a, __m256d b) { asm("" : "+x"(a), "+x"(b)); __m256d r = _mm256_mul_pd(a, b); asm("" : "+x"(r)); return r; }
static inline __m256d vmul_dn(__m256d a, __m256d b) {
    __m256d sgn = _mm256_set1_pd(-0.0);
    __m256d na = _mm256_xor_pd(a, sgn);
    asm("" : "+x"(na), "+x"(b)); __m256d r = _mm256_mul_pd(na, b); asm("" : "+x"(r));
    return _mm256_xor_pd(r, sgn);
}
static inline double vhsum_up(__m256d v) {
    alignas(32) double tmp[4]; _mm256_store_pd(tmp, v);
    return add_up(add_up(tmp[0], tmp[1]), add_up(tmp[2], tmp[3]));
}

struct Iv {
    double lo, hi;
    constexpr Iv() : lo(0.0), hi(0.0) {}
    constexpr Iv(double v) : lo(v), hi(v) {}
    constexpr Iv(double l, double h) : lo(l), hi(h) {}
    inline double mid() const { return 0.5 * lo + 0.5 * hi; }
    inline double width_up() const { return sub_up(hi, lo); }
    inline double abs_hi() const { return max(fabs(lo), fabs(hi)); }
    inline bool contains_zero() const { return lo <= 0.0 && hi >= 0.0; }
};
inline Iv operator+(const Iv& a, const Iv& b) { return {add_dn(a.lo, b.lo), add_up(a.hi, b.hi)}; }
inline Iv operator-(const Iv& a, const Iv& b) { return {sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)}; }
inline Iv operator-(const Iv& a) { return {-a.hi, -a.lo}; }
inline Iv operator*(const Iv& a, const Iv& b) {
    double p1 = mul_dn(a.lo, b.lo), p2 = mul_dn(a.lo, b.hi), p3 = mul_dn(a.hi, b.lo), p4 = mul_dn(a.hi, b.hi);
    double q1 = mul_up(a.lo, b.lo), q2 = mul_up(a.lo, b.hi), q3 = mul_up(a.hi, b.lo), q4 = mul_up(a.hi, b.hi);
    return {min(min(p1, p2), min(p3, p4)), max(max(q1, q2), max(q3, q4))};
}
inline Iv operator*(double a, const Iv& b) { return Iv(a) * b; }

struct CIv {
    Iv re, im;
    constexpr CIv() : re(), im() {}
    constexpr CIv(double r, double i=0.0) : re(r), im(i) {}
    constexpr CIv(Iv r, Iv i=Iv(0.0)) : re(r), im(i) {}
    inline double abs_hi() const { double a=re.abs_hi(), b=im.abs_hi(); return sqrt_up(add_up(mul_up(a,a), mul_up(b,b))); }
};
inline CIv operator-(const CIv& a, const CIv& b) { return {a.re - b.re, a.im - b.im}; }
inline CIv operator+(const CIv& a, const CIv& b) { return {a.re+b.re, a.im+b.im}; }
inline CIv operator*(const CIv& a, const CIv& b) { return {a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re}; }
inline CIv operator*(double s, const CIv& a) { return {s*a.re, s*a.im}; }
inline CIv scale_c(complex<double> z, const Iv& t) { return {z.real()*t, z.imag()*t}; }
inline CIv scale_c(complex<double> z, const CIv& a) { return {z.real()*a.re-z.imag()*a.im, z.real()*a.im+z.imag()*a.re}; }

inline Iv pad_ulp(double l, double h, int n = 8) {
    for (int i = 0; i < n; ++i) { l = nextafter(l, -numeric_limits<double>::infinity()); h = nextafter(h, numeric_limits<double>::infinity()); }
    return {l, h};
}
inline Iv cos_iv(const Iv& x) {
    if (sub_up(x.hi, x.lo) >= TWO_PI_LO) return {-1.0, 1.0};
    double ca = cos(x.lo), cb = cos(x.hi);
    Iv r = pad_ulp(min(ca, cb), max(ca, cb), 16);
    long long m_lo = (long long)floor((x.lo - 1e-12) / PI_LO);
    long long m_hi = (long long)ceil((x.hi + 1e-12) / PI_LO);
    for (long long m = m_lo; m <= m_hi; ++m) {
        double mp_lo = (m >= 0) ? m * PI_LO : m * PI_HI;
        double mp_hi = (m >= 0) ? m * PI_HI : m * PI_LO;
        if (mp_hi >= x.lo - 1e-12 && mp_lo <= x.hi + 1e-12) { if (m % 2 == 0) r.hi = 1.0; else r.lo = -1.0; }
    }
    r.lo = max(-1.0, r.lo); r.hi = min(1.0, r.hi);
    return r;
}
inline Iv sin_iv(const Iv& x) { return cos_iv(x - Iv(HALF_PI_LO, HALF_PI_HI)); }

static int QIDX[6][6], Q_I[21], Q_J[21];
static bool QDIAG[21], FEVEN[128];
static int CIDX[6][6][6], C_I[56], C_J[56], C_K[56], C_OF_KM[6][21];
static int FIDX[6][6][6][6], F_OF_KN[6][56], F_OF_MM[21][21];

void init_tables() {
    int m = 0;
    for (int i=0;i<6;++i) for (int j=i;j<6;++j) { QIDX[i][j]=QIDX[j][i]=m; QDIAG[m]=(i==j); Q_I[m]=i; Q_J[m]=j; ++m; }
    int c = 0;
    for (int i=0;i<6;++i) for (int j=i;j<6;++j) for (int k=j;k<6;++k) {
        CIDX[i][j][k]=CIDX[i][k][j]=CIDX[j][i][k]=CIDX[j][k][i]=CIDX[k][i][j]=CIDX[k][j][i]=c;
        C_I[c]=i; C_J[c]=j; C_K[c]=k; ++c;
    }
    for (int k=0;k<6;++k) for (int mm=0;mm<21;++mm) C_OF_KM[k][mm] = CIDX[k][Q_I[mm]][Q_J[mm]];
    int f = 0;
    for (int a=0;a<6;++a) for (int b=a;b<6;++b) for (int cc=b;cc<6;++cc) for (int d=cc;d<6;++d) {
        int arr[4]={a,b,cc,d}; sort(arr, arr+4);
        do { FIDX[arr[0]][arr[1]][arr[2]][arr[3]] = f; } while (next_permutation(arr, arr+4));
        int cnt[6]{}; cnt[a]++; cnt[b]++; cnt[cc]++; cnt[d]++;
        bool ev=true; for(int x=0;x<6;++x) if(cnt[x]&1) ev=false;
        FEVEN[f]=ev; ++f;
    }
    FEVEN[126]=FEVEN[127]=false;
    for (int k=0;k<6;++k) for (int n=0;n<56;++n) F_OF_KN[k][n] = FIDX[k][C_I[n]][C_J[n]][C_K[n]];
    for (int m1=0;m1<21;++m1) for (int m2=0;m2<21;++m2) F_OF_MM[m1][m2] = FIDX[Q_I[m1]][Q_J[m1]][Q_I[m2]][Q_J[m2]];
}

struct alignas(32) TM4 {
    double c, g[6], _pad0;
    alignas(32) double q[24];
    alignas(32) double t[56];
    alignas(32) double f[128];
    Iv rem;
    constexpr TM4() : c(0), g{}, _pad0(0), q{}, t{}, f{}, rem(0) {}
    constexpr TM4(double v) : c(v), g{}, _pad0(0), q{}, t{}, f{}, rem(0) {}
    inline double lin_rad_up()  const { double s=0; for(int k=0;k<6;++k)  s=add_up(s, fabs(g[k])); return s; }
    inline double quad_abs_up() const { double s=0; for(int m=0;m<21;++m) s=add_up(s, fabs(q[m])); return s; }
    inline double cub_abs_up()  const {
        __m256d acc=_mm256_setzero_pd(), mask=_mm256_set1_pd(-0.0);
        for(int n=0;n<56;n+=4) acc = vadd_up(acc, _mm256_andnot_pd(mask, _mm256_load_pd(t+n)));
        return vhsum_up(acc);
    }
    inline double qrt_abs_up()  const {
        __m256d acc=_mm256_setzero_pd(), mask=_mm256_set1_pd(-0.0);
        for(int p=0;p<128;p+=4) acc = vadd_up(acc, _mm256_andnot_pd(mask, _mm256_load_pd(f+p)));
        return vhsum_up(acc);
    }
    inline Iv even_range() const {
        double lo=0, hi=0;
        for(int m=0;m<21;++m) { double v=q[m]; if(QDIAG[m]){if(v<0)lo=add_dn(lo,v);else hi=add_up(hi,v);}else{double a=fabs(v);lo=sub_dn(lo,a);hi=add_up(hi,a);} }
        for(int p=0;p<126;++p){ double v=f[p]; if(FEVEN[p]){if(v<0)lo=add_dn(lo,v);else hi=add_up(hi,v);}else{double a=fabs(v);lo=sub_dn(lo,a);hi=add_up(hi,a);} }
        return {lo, hi};
    }
    inline Iv range() const { double r=add_up(lin_rad_up(), cub_abs_up()); return Iv(c)+Iv(-r,r)+even_range()+rem; }
    inline double abs_hi() const { return range().abs_hi(); }
};

struct alignas(32) TM3 {
    double c, g[6], _pad0;
    alignas(32) double q[24];
    alignas(32) double t[56];
    Iv rem;
    constexpr TM3() : c(0), g{}, _pad0(0), q{}, t{}, rem(0) {}
    constexpr TM3(double v) : c(v), g{}, _pad0(0), q{}, t{}, rem(0) {}
    inline double lin_rad_up()  const { double s=0; for(int k=0;k<6;++k)  s=add_up(s, fabs(g[k])); return s; }
    inline double quad_abs_up() const { double s=0; for(int m=0;m<21;++m) s=add_up(s, fabs(q[m])); return s; }
    inline double cub_abs_up()  const {
        __m256d acc=_mm256_setzero_pd(), mask=_mm256_set1_pd(-0.0);
        for(int n=0;n<56;n+=4) acc = vadd_up(acc, _mm256_andnot_pd(mask, _mm256_load_pd(t+n)));
        return vhsum_up(acc);
    }
    inline Iv quad_range() const {
        double lo=0, hi=0;
        for(int m=0;m<21;++m){ double v=q[m]; if(QDIAG[m]){if(v<0)lo=add_dn(lo,v);else hi=add_up(hi,v);}else{double a=fabs(v);lo=sub_dn(lo,a);hi=add_up(hi,a);} }
        return {lo, hi};
    }
    inline Iv range() const { double r=add_up(lin_rad_up(), cub_abs_up()); return Iv(c)+Iv(-r,r)+quad_range()+rem; }
    inline double abs_hi() const { return range().abs_hi(); }
};

struct alignas(32) TM2 {
    double c, g[6], _pad0;
    alignas(32) double q[24];
    Iv rem;
    constexpr TM2() : c(0), g{}, _pad0(0), q{}, rem(0) {}
    constexpr TM2(double v) : c(v), g{}, _pad0(0), q{}, rem(0) {}
    inline double lin_rad_up()  const { double s=0; for(int k=0;k<6;++k)  s=add_up(s,fabs(g[k])); return s; }
    inline double quad_abs_up() const { double s=0; for(int m=0;m<21;++m) s=add_up(s,fabs(q[m])); return s; }
    inline Iv quad_range() const {
        double lo=0,hi=0;
        for(int m=0;m<21;++m){ double v=q[m]; if(QDIAG[m]){if(v<0)lo=add_dn(lo,v);else hi=add_up(hi,v);}else{double a=fabs(v);lo=sub_dn(lo,a);hi=add_up(hi,a);} }
        return {lo,hi};
    }
    inline Iv range() const { double r=lin_rad_up(); return Iv(c)+Iv(-r,r)+quad_range()+rem; }
    inline double abs_hi() const { return range().abs_hi(); }
};

inline TM3 trunc_tm3(const TM4& a) {
    TM3 r; r.c=a.c; for(int k=0;k<6;++k) r.g[k]=a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_load_pd(a.q+m));
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_load_pd(a.t+n));
    double lo=0, hi=0;
    for(int p=0;p<126;++p){ double v=a.f[p]; if(FEVEN[p]){if(v<0)lo=add_dn(lo,v);else hi=add_up(hi,v);}else{double av=fabs(v);lo=sub_dn(lo,av);hi=add_up(hi,av);} }
    r.rem = a.rem + Iv(lo, hi); return r;
}
inline TM2 trunc_tm2_from_tm3(const TM3& a) {
    TM2 r; r.c=a.c; for(int k=0;k<6;++k) r.g[k]=a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_load_pd(a.q+m));
    double tr=a.cub_abs_up(); r.rem=a.rem+Iv(-tr,tr); return r;
}
inline TM2 trunc_tm2(const TM4& a) {
    TM2 r; r.c=a.c; for(int k=0;k<6;++k) r.g[k]=a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_load_pd(a.q+m));
    double tr=a.cub_abs_up(), lo=0, hi=0;
    for(int p=0;p<126;++p){ double v=a.f[p]; if(FEVEN[p]){if(v<0)lo=add_dn(lo,v);else hi=add_up(hi,v);}else{double av=fabs(v);lo=sub_dn(lo,av);hi=add_up(hi,av);} }
    r.rem = a.rem + Iv(-tr, tr) + Iv(lo, hi); return r;
}
inline TM3 tm2_to_tm3(const TM2& a) {
    TM3 r; r.c=a.c; for(int k=0;k<6;++k) r.g[k]=a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_load_pd(a.q+m));
    r.rem = a.rem; return r;
}

// AVX2 operators for TM4
inline TM4 operator+(const TM4& a, const TM4& b) {
    TM4 r; double lo=add_dn(a.c,b.c), hi=add_up(a.c,b.c); r.c=hi; double elo=sub_dn(lo,hi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(a.g[k],b.g[k]), h=add_up(a.g[k],b.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d va=_mm256_load_pd(a.q+m), vb=_mm256_load_pd(b.q+m); __m256d vl=vadd_dn(va,vb), vh=vadd_up(va,vb); _mm256_store_pd(r.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int n=0;n<56;n+=4){ __m256d va=_mm256_load_pd(a.t+n), vb=_mm256_load_pd(b.t+n); __m256d vl=vadd_dn(va,vb), vh=vadd_up(va,vb); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d va=_mm256_load_pd(a.f+p), vb=_mm256_load_pd(b.f+p); __m256d vl=vadd_dn(va,vb), vh=vadd_up(va,vb); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    r.rem=a.rem+b.rem+Iv(elo,ehi); return r;
}
inline TM4 operator-(const TM4& a) {
    TM4 r; r.c=-a.c; __m256d sgn=_mm256_set1_pd(-0.0);
    for(int k=0;k<6;++k) r.g[k]=-a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_xor_pd(_mm256_load_pd(a.q+m), sgn));
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_xor_pd(_mm256_load_pd(a.t+n), sgn));
    for(int p=0;p<128;p+=4) _mm256_store_pd(r.f+p, _mm256_xor_pd(_mm256_load_pd(a.f+p), sgn));
    r.rem=-a.rem; return r;
}
inline TM4 operator-(const TM4& a, const TM4& b) { return a+(-b); }
inline TM4 operator*(double s, const TM4& a) {
    if (s==0.0) return TM4(0.0);
    TM4 r; double lo=mul_dn(s,a.c), hi=mul_up(s,a.c); r.c=hi; double elo=sub_dn(lo,hi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=mul_dn(s,a.g[k]), h=mul_up(s,a.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d vs=_mm256_set1_pd(s), verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d va=_mm256_load_pd(a.q+m); __m256d vl=vmul_dn(vs,va), vh=vmul_up(vs,va); _mm256_store_pd(r.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int n=0;n<56;n+=4){ __m256d va=_mm256_load_pd(a.t+n); __m256d vl=vmul_dn(vs,va), vh=vmul_up(vs,va); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d va=_mm256_load_pd(a.f+p); __m256d vl=vmul_dn(vs,va), vh=vmul_up(vs,va); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    r.rem=Iv(s)*a.rem+Iv(elo,ehi); return r;
}
inline void fmadd_tm4(TM4& dst, double s, const TM4& src) {
    if (s == 0.0) return;
    double elo=0, ehi=0;
    { double l=add_dn(dst.c,mul_dn(s,src.c)), h=add_up(dst.c,mul_up(s,src.c)); dst.c=h; double e=sub_up(h,l); elo=sub_dn(elo,e); }
    for(int k=0;k<6;++k){ double l=add_dn(dst.g[k],mul_dn(s,src.g[k])), h=add_up(dst.g[k],mul_up(s,src.g[k])); dst.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d vs=_mm256_set1_pd(s), verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vd=_mm256_load_pd(dst.q+m), va=_mm256_load_pd(src.q+m); __m256d vl=vadd_dn(vd,vmul_dn(vs,va)), vh=vadd_up(vd,vmul_up(vs,va)); _mm256_store_pd(dst.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int n=0;n<56;n+=4){ __m256d vd=_mm256_load_pd(dst.t+n), va=_mm256_load_pd(src.t+n); __m256d vl=vadd_dn(vd,vmul_dn(vs,va)), vh=vadd_up(vd,vmul_up(vs,va)); _mm256_store_pd(dst.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d vd=_mm256_load_pd(dst.f+p), va=_mm256_load_pd(src.f+p); __m256d vl=vadd_dn(vd,vmul_dn(vs,va)), vh=vadd_up(vd,vmul_up(vs,va)); _mm256_store_pd(dst.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    dst.rem = dst.rem + Iv(s)*src.rem + Iv(elo, ehi);
}
inline void fmadd_tm3_from_tm4(TM3& dst, double s, const TM4& src) {
    if (s == 0.0) return;
    double elo=0, ehi=0;
    { double l=add_dn(dst.c,mul_dn(s,src.c)), h=add_up(dst.c,mul_up(s,src.c)); dst.c=h; double e=sub_up(h,l); elo=sub_dn(elo,e); }
    for(int k=0;k<6;++k){ double l=add_dn(dst.g[k],mul_dn(s,src.g[k])), h=add_up(dst.g[k],mul_up(s,src.g[k])); dst.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d vs=_mm256_set1_pd(s), verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vd=_mm256_load_pd(dst.q+m), va=_mm256_load_pd(src.q+m); __m256d vl=vadd_dn(vd,vmul_dn(vs,va)), vh=vadd_up(vd,vmul_up(vs,va)); _mm256_store_pd(dst.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int n=0;n<56;n+=4){ __m256d vd=_mm256_load_pd(dst.t+n), va=_mm256_load_pd(src.t+n); __m256d vl=vadd_dn(vd,vmul_dn(vs,va)), vh=vadd_up(vd,vmul_up(vs,va)); _mm256_store_pd(dst.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double fr=src.qrt_abs_up();
    dst.rem = dst.rem + Iv(s)*(src.rem + Iv(-fr,fr)) + Iv(elo, ehi);
}
inline void fmadd_tm2_from_tm4(TM2& dst, double s, const TM4& src) {
    if (s == 0.0) return;
    double elo=0, ehi=0;
    { double l=add_dn(dst.c,mul_dn(s,src.c)), h=add_up(dst.c,mul_up(s,src.c)); dst.c=h; double e=sub_up(h,l); elo=sub_dn(elo,e); }
    for(int k=0;k<6;++k){ double l=add_dn(dst.g[k],mul_dn(s,src.g[k])), h=add_up(dst.g[k],mul_up(s,src.g[k])); dst.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d vs=_mm256_set1_pd(s), verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vd=_mm256_load_pd(dst.q+m), va=_mm256_load_pd(src.q+m); __m256d vl=vadd_dn(vd,vmul_dn(vs,va)), vh=vadd_up(vd,vmul_up(vs,va)); _mm256_store_pd(dst.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double hr=add_up(src.cub_abs_up(), src.qrt_abs_up());
    dst.rem = dst.rem + Iv(s)*(src.rem + Iv(-hr,hr)) + Iv(elo, ehi);
}

// AVX2 operators for TM3
inline TM3 operator+(const TM3& a, const TM3& b) {
    TM3 r; double lo=add_dn(a.c,b.c), hi=add_up(a.c,b.c); r.c=hi; double elo=sub_dn(lo,hi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(a.g[k],b.g[k]), h=add_up(a.g[k],b.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d va=_mm256_load_pd(a.q+m), vb=_mm256_load_pd(b.q+m); __m256d vl=vadd_dn(va,vb), vh=vadd_up(va,vb); _mm256_store_pd(r.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int n=0;n<56;n+=4){ __m256d va=_mm256_load_pd(a.t+n), vb=_mm256_load_pd(b.t+n); __m256d vl=vadd_dn(va,vb), vh=vadd_up(va,vb); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    r.rem=a.rem+b.rem+Iv(elo,ehi); return r;
}
inline TM3 operator-(const TM3& a){
    TM3 r; r.c=-a.c; __m256d sgn=_mm256_set1_pd(-0.0);
    for(int k=0;k<6;++k)r.g[k]=-a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_xor_pd(_mm256_load_pd(a.q+m), sgn));
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_xor_pd(_mm256_load_pd(a.t+n), sgn));
    r.rem=-a.rem; return r;
}
inline TM3 operator-(const TM3& a, const TM3& b){ return a+(-b); }
inline TM3 operator*(double s, const TM3& a){
    if(s==0.0) return TM3(0.0);
    TM3 r; double lo=mul_dn(s,a.c), hi=mul_up(s,a.c); r.c=hi; double elo=sub_dn(lo,hi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=mul_dn(s,a.g[k]), h=mul_up(s,a.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d vs=_mm256_set1_pd(s), verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d va=_mm256_load_pd(a.q+m); __m256d vl=vmul_dn(vs,va), vh=vmul_up(vs,va); _mm256_store_pd(r.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int n=0;n<56;n+=4){ __m256d va=_mm256_load_pd(a.t+n); __m256d vl=vmul_dn(vs,va), vh=vmul_up(vs,va); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    r.rem=Iv(s)*a.rem+Iv(elo,ehi); return r;
}
inline TM3 operator*(const TM3& a, const TM3& b){
    TM3 r; double clo=mul_dn(a.c,b.c), chi=mul_up(a.c,b.c); r.c=chi; double elo=sub_dn(clo,chi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(mul_dn(a.c,b.g[k]),mul_dn(b.c,a.g[k])), h=add_up(mul_up(a.c,b.g[k]),mul_up(b.c,a.g[k])); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; double l=add_dn(add_dn(mul_dn(a.c,b.q[m]),mul_dn(b.c,a.q[m])),mul_dn(a.g[i],b.g[i])), h=add_up(add_up(mul_up(a.c,b.q[m]),mul_up(b.c,a.q[m])),mul_up(a.g[i],b.g[i]));
        r.q[m]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; double fl=add_dn(add_dn(mul_dn(a.c,b.q[mj]),mul_dn(b.c,a.q[mj])),add_dn(mul_dn(a.g[i],b.g[j]),mul_dn(a.g[j],b.g[i]))), fh=add_up(add_up(mul_up(a.c,b.q[mj]),mul_up(b.c,a.q[mj])),add_up(mul_up(a.g[i],b.g[j]),mul_up(a.g[j],b.g[i]))); r.q[mj]=fh; double ej=sub_up(fh,fl); elo=sub_dn(elo,ej); ehi=add_up(ehi,ej); }
    }
    alignas(32) double tlo[56], thi[56]; __m256d vac=_mm256_set1_pd(a.c), vbc=_mm256_set1_pd(b.c), verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d at=_mm256_load_pd(a.t+n), bt=_mm256_load_pd(b.t+n); _mm256_store_pd(tlo+n, vadd_dn(vmul_dn(vac,bt),vmul_dn(vbc,at))); _mm256_store_pd(thi+n, vadd_up(vmul_up(vac,bt),vmul_up(vbc,at))); }
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; if(ag==0&&bg==0)continue; for(int m=0;m<21;++m){ if(b.q[m]==0&&a.q[m]==0)continue; int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],add_dn(mul_dn(ag,b.q[m]),mul_dn(bg,a.q[m]))); thi[n]=add_up(thi[n],add_up(mul_up(ag,b.q[m]),mul_up(bg,a.q[m]))); } }
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up();
    double tail=add_up(add_up(add_up(mul_up(al,bt),mul_up(bl,at)),mul_up(aq,bq)), add_up(add_up(mul_up(aq,bt),mul_up(bq,at)),mul_up(at,bt)));
    Iv ap=Iv(a.c)+Iv(-add_up(al,at),add_up(al,at))+a.quad_range(), bp=Iv(b.c)+Iv(-add_up(bl,bt),add_up(bl,bt))+b.quad_range();
    r.rem=Iv(elo,ehi)+Iv(-tail,tail)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}

// Operators for TM2
inline TM2 operator+(const TM2& a, const TM2& b){
    TM2 r; double lo=add_dn(a.c,b.c), hi=add_up(a.c,b.c); r.c=hi; double elo=sub_dn(lo,hi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(a.g[k],b.g[k]), h=add_up(a.g[k],b.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d va=_mm256_load_pd(a.q+m), vb=_mm256_load_pd(b.q+m); __m256d vl=vadd_dn(va,vb), vh=vadd_up(va,vb); _mm256_store_pd(r.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    r.rem=a.rem+b.rem+Iv(elo,ehi); return r;
}
inline TM2 operator-(const TM2& a){
    TM2 r; r.c=-a.c; __m256d sgn=_mm256_set1_pd(-0.0);
    for(int k=0;k<6;++k) r.g[k]=-a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_xor_pd(_mm256_load_pd(a.q+m), sgn));
    r.rem=-a.rem; return r;
}
inline TM2 operator-(const TM2& a, const TM2& b){ return a+(-b); }
inline TM2 operator*(double s, const TM2& a){
    if(s==0.0) return TM2(0.0);
    TM2 r; double lo=mul_dn(s,a.c), hi=mul_up(s,a.c); r.c=hi; double elo=sub_dn(lo,hi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=mul_dn(s,a.g[k]), h=mul_up(s,a.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    __m256d vs=_mm256_set1_pd(s), verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d va=_mm256_load_pd(a.q+m); __m256d vl=vmul_dn(vs,va), vh=vmul_up(vs,va); _mm256_store_pd(r.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    r.rem=Iv(s)*a.rem+Iv(elo,ehi); return r;
}
inline TM2 operator*(const TM2& a, const TM2& b){
    TM2 r; double clo=mul_dn(a.c,b.c), chi=mul_up(a.c,b.c); r.c=chi; double elo=sub_dn(clo,chi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(mul_dn(a.c,b.g[k]),mul_dn(b.c,a.g[k])), h=add_up(mul_up(a.c,b.g[k]),mul_up(b.c,a.g[k])); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; double l=add_dn(add_dn(mul_dn(a.c,b.q[m]),mul_dn(b.c,a.q[m])),mul_dn(a.g[i],b.g[i])), h=add_up(add_up(mul_up(a.c,b.q[m]),mul_up(b.c,a.q[m])),mul_up(a.g[i],b.g[i]));
        r.q[m]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; double fl=add_dn(add_dn(mul_dn(a.c,b.q[mj]),mul_dn(b.c,a.q[mj])),add_dn(mul_dn(a.g[i],b.g[j]),mul_dn(a.g[j],b.g[i]))), fh=add_up(add_up(mul_up(a.c,b.q[mj]),mul_up(b.c,a.q[mj])),add_up(mul_up(a.g[i],b.g[j]),mul_up(a.g[j],b.g[i]))); r.q[mj]=fh; double ej=sub_up(fh,fl); elo=sub_dn(elo,ej); ehi=add_up(ehi,ej); }
    }
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up();
    double d34=add_up(add_up(mul_up(al,bq),mul_up(bl,aq)), mul_up(aq,bq));
    Iv ap=Iv(a.c)+Iv(-al,al)+a.quad_range(), bp=Iv(b.c)+Iv(-bl,bl)+b.quad_range();
    r.rem=Iv(elo,ehi)+Iv(-d34,d34)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}

// TM4 AVX2 multiplies (same as turbo!)
inline TM4 operator*(const TM4& a, const TM4& b) {
    TM4 r; double clo=mul_dn(a.c,b.c), chi=mul_up(a.c,b.c); r.c=chi; double elo=sub_dn(clo,chi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(mul_dn(a.c,b.g[k]),mul_dn(b.c,a.g[k])), h=add_up(mul_up(a.c,b.g[k]),mul_up(b.c,a.g[k])); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; double l=add_dn(add_dn(mul_dn(a.c,b.q[m]),mul_dn(b.c,a.q[m])),mul_dn(a.g[i],b.g[i])), h=add_up(add_up(mul_up(a.c,b.q[m]),mul_up(b.c,a.q[m])),mul_up(a.g[i],b.g[i]));
        r.q[m]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; double fl=add_dn(add_dn(mul_dn(a.c,b.q[mj]),mul_dn(b.c,a.q[mj])),add_dn(mul_dn(a.g[i],b.g[j]),mul_dn(a.g[j],b.g[i]))), fh=add_up(add_up(mul_up(a.c,b.q[mj]),mul_up(b.c,a.q[mj])),add_up(mul_up(a.g[i],b.g[j]),mul_up(a.g[j],b.g[i]))); r.q[mj]=fh; double ej=sub_up(fh,fl); elo=sub_dn(elo,ej); ehi=add_up(ehi,ej); }
    }
    alignas(32) double tlo[56], thi[56], flo[128], fhi[128]; __m256d vac=_mm256_set1_pd(a.c), vbc=_mm256_set1_pd(b.c), verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d at=_mm256_load_pd(a.t+n), bt=_mm256_load_pd(b.t+n); _mm256_store_pd(tlo+n, vadd_dn(vmul_dn(vac,bt),vmul_dn(vbc,at))); _mm256_store_pd(thi+n, vadd_up(vmul_up(vac,bt),vmul_up(vbc,at))); }
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; if(ag==0&&bg==0)continue; for(int m=0;m<21;++m){ if(b.q[m]==0&&a.q[m]==0)continue; int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],add_dn(mul_dn(ag,b.q[m]),mul_dn(bg,a.q[m]))); thi[n]=add_up(thi[n],add_up(mul_up(ag,b.q[m]),mul_up(bg,a.q[m]))); } }
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d af=_mm256_load_pd(a.f+p), bf=_mm256_load_pd(b.f+p); _mm256_store_pd(flo+p, vadd_dn(vmul_dn(vac,bf),vmul_dn(vbc,af))); _mm256_store_pd(fhi+p, vadd_up(vmul_up(vac,bf),vmul_up(vbc,af))); }
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; if(ag==0&&bg==0)continue; for(int n=0;n<56;++n){ if(b.t[n]==0&&a.t[n]==0)continue; int p=F_OF_KN[k][n]; flo[p]=add_dn(flo[p],add_dn(mul_dn(ag,b.t[n]),mul_dn(bg,a.t[n]))); fhi[p]=add_up(fhi[p],add_up(mul_up(ag,b.t[n]),mul_up(bg,a.t[n]))); } }
    for(int m1=0;m1<21;++m1){ double aq=a.q[m1]; if(aq==0)continue; for(int m2=0;m2<21;++m2){ double bq=b.q[m2]; if(bq==0)continue; int p=F_OF_MM[m1][m2]; flo[p]=add_dn(flo[p],mul_dn(aq,bq)); fhi[p]=add_up(fhi[p],mul_up(aq,bq)); } }
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up(), af=a.qrt_abs_up(), bf=b.qrt_abs_up();
    double tail=add_up(add_up(add_up(mul_up(al,bf),mul_up(bl,af)),add_up(mul_up(aq,bt),mul_up(bq,at))),
                       add_up(add_up(add_up(mul_up(aq,bf),mul_up(bq,af)),mul_up(at,bt)), add_up(add_up(mul_up(at,bf),mul_up(bt,af)),mul_up(af,bf))));
    Iv ap=Iv(a.c)+Iv(-add_up(al,at),add_up(al,at))+a.even_range(), bp=Iv(b.c)+Iv(-add_up(bl,bt),add_up(bl,bt))+b.even_range();
    r.rem=Iv(elo,ehi)+Iv(-tail,tail)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM4 mul_lin_gen(const TM4& a, const TM4& b) {
    TM4 r; double clo=mul_dn(a.c,b.c), chi=mul_up(a.c,b.c); r.c=chi; double elo=sub_dn(clo,chi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(mul_dn(a.c,b.g[k]),mul_dn(b.c,a.g[k])), h=add_up(mul_up(a.c,b.g[k]),mul_up(b.c,a.g[k])); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; double l=add_dn(mul_dn(a.c,b.q[m]),mul_dn(a.g[i],b.g[i])), h=add_up(mul_up(a.c,b.q[m]),mul_up(a.g[i],b.g[i])); r.q[m]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; double fl=add_dn(mul_dn(a.c,b.q[mj]),add_dn(mul_dn(a.g[i],b.g[j]),mul_dn(a.g[j],b.g[i]))), fh=add_up(mul_up(a.c,b.q[mj]),add_up(mul_up(a.g[i],b.g[j]),mul_up(a.g[j],b.g[i]))); r.q[mj]=fh; double ej=sub_up(fh,fl); elo=sub_dn(elo,ej); ehi=add_up(ehi,ej); }
    }
    alignas(32) double tlo[56], thi[56], flo[128], fhi[128]; __m256d vac=_mm256_set1_pd(a.c), verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d bt=_mm256_load_pd(b.t+n); _mm256_store_pd(tlo+n, vmul_dn(vac,bt)); _mm256_store_pd(thi+n, vmul_up(vac,bt)); }
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int m=0;m<21;++m){ if(b.q[m]==0)continue; int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],mul_dn(ag,b.q[m])); thi[n]=add_up(thi[n],mul_up(ag,b.q[m])); } }
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d bf=_mm256_load_pd(b.f+p); _mm256_store_pd(flo+p, vmul_dn(vac,bf)); _mm256_store_pd(fhi+p, vmul_up(vac,bf)); }
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int n=0;n<56;++n){ if(b.t[n]==0)continue; int p=F_OF_KN[k][n]; flo[p]=add_dn(flo[p],mul_dn(ag,b.t[n])); fhi[p]=add_up(fhi[p],mul_up(ag,b.t[n])); } }
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double al=a.lin_rad_up(), bf=b.qrt_abs_up(), tail=mul_up(al,bf);
    r.rem=Iv(elo,ehi)+Iv(-tail,tail)+(Iv(a.c)+Iv(-al,al))*b.rem; return r;
}
inline TM4 mul_c0_c0(const TM4& a, const TM4& b) {
    TM4 r; double elo=0, ehi=0;
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; double l=mul_dn(a.g[i],b.g[i]), h=mul_up(a.g[i],b.g[i]); r.q[m]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; double l2=add_dn(mul_dn(a.g[i],b.g[j]),mul_dn(a.g[j],b.g[i])), h2=add_up(mul_up(a.g[i],b.g[j]),mul_up(a.g[j],b.g[i])); r.q[mj]=h2; double e2=sub_up(h2,l2); elo=sub_dn(elo,e2); ehi=add_up(ehi,e2); }
    }
    alignas(32) double tlo[56]{}, thi[56]{}, flo[128]{}, fhi[128]{};
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],add_dn(mul_dn(ag,b.q[m]),mul_dn(bg,a.q[m]))); thi[n]=add_up(thi[n],add_up(mul_up(ag,b.q[m]),mul_up(bg,a.q[m]))); } }
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; for(int n=0;n<56;++n){ int p=F_OF_KN[k][n]; flo[p]=add_dn(flo[p],add_dn(mul_dn(ag,b.t[n]),mul_dn(bg,a.t[n]))); fhi[p]=add_up(fhi[p],add_up(mul_up(ag,b.t[n]),mul_up(bg,a.t[n]))); } }
    for(int m1=0;m1<21;++m1){ double aq=a.q[m1]; for(int m2=0;m2<21;++m2){ int p=F_OF_MM[m1][m2]; flo[p]=add_dn(flo[p],mul_dn(aq,b.q[m2])); fhi[p]=add_up(fhi[p],mul_up(aq,b.q[m2])); } }
    __m256d verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up(), af=a.qrt_abs_up(), bf=b.qrt_abs_up();
    double tail=add_up(add_up(add_up(mul_up(al,bf),mul_up(bl,af)),add_up(mul_up(aq,bt),mul_up(bq,at))),
                       add_up(add_up(add_up(mul_up(aq,bf),mul_up(bq,af)),mul_up(at,bt)), add_up(add_up(mul_up(at,bf),mul_up(bt,af)),mul_up(af,bf))));
    r.rem=Iv(elo,ehi)+Iv(-tail,tail); return r;
}
inline TM4 mul_cg0_c0(const TM4& a, const TM4& b) {
    TM4 r; alignas(32) double tlo[56]{}, thi[56]{}, flo[128]{}, fhi[128]{};
    for(int k=0;k<6;++k){ double bg=b.g[k]; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],mul_dn(bg,a.q[m])); thi[n]=add_up(thi[n],mul_up(bg,a.q[m])); } }
    for(int k=0;k<6;++k){ double bg=b.g[k]; for(int n=0;n<56;++n){ int p=F_OF_KN[k][n]; flo[p]=add_dn(flo[p],mul_dn(bg,a.t[n])); fhi[p]=add_up(fhi[p],mul_up(bg,a.t[n])); } }
    for(int m1=0;m1<21;++m1){ double aq=a.q[m1]; for(int m2=0;m2<21;++m2){ int p=F_OF_MM[m1][m2]; flo[p]=add_dn(flo[p],mul_dn(aq,b.q[m2])); fhi[p]=add_up(fhi[p],mul_up(aq,b.q[m2])); } }
    __m256d verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr);
    double bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up(), af=a.qrt_abs_up(), bf=b.qrt_abs_up();
    double tail=add_up(add_up(mul_up(bl,af),add_up(mul_up(aq,bt),mul_up(bq,at))),
                       add_up(add_up(add_up(mul_up(aq,bf),mul_up(bq,af)),mul_up(at,bt)), add_up(add_up(mul_up(at,bf),mul_up(bt,af)),mul_up(af,bf))));
    Iv bp=Iv(-add_up(bl,bt),add_up(bl,bt))+b.even_range();
    r.rem=Iv(-es,es)+Iv(-tail,tail)+bp*a.rem; return r;
}
inline TM4 mul_cg0_cg0(const TM4& a, const TM4& b) {
    TM4 r; alignas(32) double flo[128]{}, fhi[128]{};
    for(int m1=0;m1<21;++m1){ double aq=a.q[m1]; for(int m2=0;m2<21;++m2){ int p=F_OF_MM[m1][m2]; flo[p]=add_dn(flo[p],mul_dn(aq,b.q[m2])); fhi[p]=add_up(fhi[p],mul_up(aq,b.q[m2])); } }
    __m256d verr=_mm256_setzero_pd();
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr);
    double aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up(), af=a.qrt_abs_up(), bf=b.qrt_abs_up();
    double tail=add_up(add_up(mul_up(aq,bt),mul_up(bq,at)), add_up(add_up(add_up(mul_up(aq,bf),mul_up(bq,af)),mul_up(at,bt)), add_up(add_up(mul_up(at,bf),mul_up(bt,af)),mul_up(af,bf))));
    Iv ap=Iv(-at,at)+a.even_range(), bp=Iv(-bt,bt)+b.even_range();
    r.rem=Iv(-es,es)+Iv(-tail,tail)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM4 mul_cgq0_c0(const TM4& a, const TM4& b) {
    TM4 r; alignas(32) double flo[128]{}, fhi[128]{};
    for(int k=0;k<6;++k){ double bg=b.g[k]; for(int n=0;n<56;++n){ int p=F_OF_KN[k][n]; flo[p]=add_dn(flo[p],mul_dn(bg,a.t[n])); fhi[p]=add_up(fhi[p],mul_up(bg,a.t[n])); } }
    __m256d verr=_mm256_setzero_pd();
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr);
    double bl=b.lin_rad_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up(), af=a.qrt_abs_up(), bf=b.qrt_abs_up();
    double tail=add_up(add_up(mul_up(bl,af),mul_up(bq,at)), add_up(add_up(mul_up(bq,af),mul_up(at,bt)), add_up(add_up(mul_up(at,bf),mul_up(bt,af)),mul_up(af,bf))));
    Iv bp=Iv(-add_up(bl,bt),add_up(bl,bt))+b.even_range();
    r.rem=Iv(-es,es)+Iv(-tail,tail)+bp*a.rem; return r;
}
inline TM4 mul_gen_c0(const TM4& a, const TM4& b) {
    TM4 r; double elo=0, ehi=0;
    for(int k=0;k<6;++k){ double l=mul_dn(a.c,b.g[k]), h=mul_up(a.c,b.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; double l=add_dn(mul_dn(a.c,b.q[m]),mul_dn(a.g[i],b.g[i])), h=add_up(mul_up(a.c,b.q[m]),mul_up(a.g[i],b.g[i]));
        r.q[m]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; double fl=add_dn(mul_dn(a.c,b.q[mj]),add_dn(mul_dn(a.g[i],b.g[j]),mul_dn(a.g[j],b.g[i]))), fh=add_up(mul_up(a.c,b.q[mj]),add_up(mul_up(a.g[i],b.g[j]),mul_up(a.g[j],b.g[i]))); r.q[mj]=fh; double ej=sub_up(fh,fl); elo=sub_dn(elo,ej); ehi=add_up(ehi,ej); }
    }
    alignas(32) double tlo[56], thi[56], flo[128], fhi[128]; __m256d vac=_mm256_set1_pd(a.c), verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d bt=_mm256_load_pd(b.t+n); _mm256_store_pd(tlo+n, vmul_dn(vac,bt)); _mm256_store_pd(thi+n, vmul_up(vac,bt)); }
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],add_dn(mul_dn(ag,b.q[m]),mul_dn(bg,a.q[m]))); thi[n]=add_up(thi[n],add_up(mul_up(ag,b.q[m]),mul_up(bg,a.q[m]))); } }
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d bf=_mm256_load_pd(b.f+p); _mm256_store_pd(flo+p, vmul_dn(vac,bf)); _mm256_store_pd(fhi+p, vmul_up(vac,bf)); }
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; for(int n=0;n<56;++n){ int p=F_OF_KN[k][n]; flo[p]=add_dn(flo[p],add_dn(mul_dn(ag,b.t[n]),mul_dn(bg,a.t[n]))); fhi[p]=add_up(fhi[p],add_up(mul_up(ag,b.t[n]),mul_up(bg,a.t[n]))); } }
    for(int m1=0;m1<21;++m1){ double aq=a.q[m1]; if(aq==0)continue; for(int m2=0;m2<21;++m2){ int p=F_OF_MM[m1][m2]; flo[p]=add_dn(flo[p],mul_dn(aq,b.q[m2])); fhi[p]=add_up(fhi[p],mul_up(aq,b.q[m2])); } }
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up(), af=a.qrt_abs_up(), bf=b.qrt_abs_up();
    double tail=add_up(add_up(add_up(mul_up(al,bf),mul_up(bl,af)),add_up(mul_up(aq,bt),mul_up(bq,at))),
                       add_up(add_up(add_up(mul_up(aq,bf),mul_up(bq,af)),mul_up(at,bt)), add_up(add_up(mul_up(at,bf),mul_up(bt,af)),mul_up(af,bf))));
    Iv bp=Iv(-add_up(bl,bt),add_up(bl,bt))+b.even_range();
    r.rem=Iv(elo,ehi)+Iv(-tail,tail)+bp*a.rem; return r;
}
inline TM4 mul_tm3_cg0(const TM3& a, const TM4& b) {
    TM4 r; __m256d vac=_mm256_set1_pd(a.c), verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d bq=_mm256_load_pd(b.q+m); __m256d vl=vmul_dn(vac,bq), vh=vmul_up(vac,bq); _mm256_store_pd(r.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    alignas(32) double tlo[56], thi[56], flo[128], fhi[128];
    for(int n=0;n<56;n+=4){ __m256d bt=_mm256_load_pd(b.t+n); _mm256_store_pd(tlo+n, vmul_dn(vac,bt)); _mm256_store_pd(thi+n, vmul_up(vac,bt)); }
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],mul_dn(ag,b.q[m])); thi[n]=add_up(thi[n],mul_up(ag,b.q[m])); } }
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    for(int p=0;p<128;p+=4){ __m256d bf=_mm256_load_pd(b.f+p); _mm256_store_pd(flo+p, vmul_dn(vac,bf)); _mm256_store_pd(fhi+p, vmul_up(vac,bf)); }
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int n=0;n<56;++n){ int p=F_OF_KN[k][n]; flo[p]=add_dn(flo[p],mul_dn(ag,b.t[n])); fhi[p]=add_up(fhi[p],mul_up(ag,b.t[n])); } }
    for(int m1=0;m1<21;++m1){ double aq=a.q[m1]; if(aq==0)continue; for(int m2=0;m2<21;++m2){ int p=F_OF_MM[m1][m2]; flo[p]=add_dn(flo[p],mul_dn(aq,b.q[m2])); fhi[p]=add_up(fhi[p],mul_up(aq,b.q[m2])); } }
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr);
    double al=a.lin_rad_up(), aq=a.quad_abs_up(), at=a.cub_abs_up(), bq=b.quad_abs_up(), bt=b.cub_abs_up(), bf=b.qrt_abs_up();
    double tail=add_up(add_up(mul_up(al,bf),add_up(mul_up(aq,bt),mul_up(at,bq))), add_up(add_up(mul_up(aq,bf),mul_up(at,bt)), mul_up(at,bf)));
    Iv ap=Iv(a.c)+Iv(-add_up(al,at),add_up(al,at))+a.quad_range(), bp=Iv(-bt,bt)+b.even_range();
    r.rem=Iv(-es,es)+Iv(-tail,tail)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM4 mul_tm2_cgq0(const TM2& a, const TM4& b) {
    TM4 r; __m256d vac=_mm256_set1_pd(a.c), verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d bt=_mm256_load_pd(b.t+n); __m256d vl=vmul_dn(vac,bt), vh=vmul_up(vac,bt); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    alignas(32) double flo[128], fhi[128];
    for(int p=0;p<128;p+=4){ __m256d bf=_mm256_load_pd(b.f+p); _mm256_store_pd(flo+p, vmul_dn(vac,bf)); _mm256_store_pd(fhi+p, vmul_up(vac,bf)); }
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int n=0;n<56;++n){ int p=F_OF_KN[k][n]; flo[p]=add_dn(flo[p],mul_dn(ag,b.t[n])); fhi[p]=add_up(fhi[p],mul_up(ag,b.t[n])); } }
    for(int p=0;p<128;p+=4){ __m256d vl=_mm256_load_pd(flo+p), vh=_mm256_load_pd(fhi+p); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr);
    double al=a.lin_rad_up(), aq=a.quad_abs_up(), bt=b.cub_abs_up(), bf=b.qrt_abs_up();
    double tail=add_up(add_up(mul_up(al,bf),mul_up(aq,bt)), mul_up(aq,bf));
    Iv ap=Iv(a.c)+Iv(-al,al)+a.quad_range(), bp=Iv(-bt,bt)+b.even_range();
    r.rem=Iv(-es,es)+Iv(-tail,tail)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM4 mul_c0_fonly(double ac, const Iv& arem, const TM4& b) {
    TM4 r; __m256d vac=_mm256_set1_pd(ac), verr=_mm256_setzero_pd();
    for(int p=0;p<128;p+=4){ __m256d bf=_mm256_load_pd(b.f+p); __m256d vl=vmul_dn(vac,bf), vh=vmul_up(vac,bf); _mm256_store_pd(r.f+p, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr);
    r.rem=Iv(-es,es)+Iv(ac)*b.rem+b.even_range()*arem+arem*b.rem; return r;
}

// TM3 specialized multiplies for Jacobian!
inline TM3 mul3_gen_c0(const TM3& a, const TM3& b) {
    TM3 r; double elo=0, ehi=0;
    for(int k=0;k<6;++k){ double l=mul_dn(a.c,b.g[k]), h=mul_up(a.c,b.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; double l=add_dn(mul_dn(a.c,b.q[m]),mul_dn(a.g[i],b.g[i])), h=add_up(mul_up(a.c,b.q[m]),mul_up(a.g[i],b.g[i]));
        r.q[m]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; double fl=add_dn(mul_dn(a.c,b.q[mj]),add_dn(mul_dn(a.g[i],b.g[j]),mul_dn(a.g[j],b.g[i]))), fh=add_up(mul_up(a.c,b.q[mj]),add_up(mul_up(a.g[i],b.g[j]),mul_up(a.g[j],b.g[i]))); r.q[mj]=fh; double ej=sub_up(fh,fl); elo=sub_dn(elo,ej); ehi=add_up(ehi,ej); }
    }
    alignas(32) double tlo[56], thi[56]; __m256d vac=_mm256_set1_pd(a.c), verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d bt=_mm256_load_pd(b.t+n); _mm256_store_pd(tlo+n, vmul_dn(vac,bt)); _mm256_store_pd(thi+n, vmul_up(vac,bt)); }
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],add_dn(mul_dn(ag,b.q[m]),mul_dn(bg,a.q[m]))); thi[n]=add_up(thi[n],add_up(mul_up(ag,b.q[m]),mul_up(bg,a.q[m]))); } }
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up();
    double tail=add_up(add_up(add_up(mul_up(al,bt),mul_up(bl,at)),mul_up(aq,bq)), add_up(add_up(mul_up(aq,bt),mul_up(bq,at)),mul_up(at,bt)));
    Iv ap=Iv(a.c)+Iv(-add_up(al,at),add_up(al,at))+a.quad_range(), bp=Iv(-add_up(bl,bt),add_up(bl,bt))+b.quad_range();
    r.rem=Iv(elo,ehi)+Iv(-tail,tail)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM3 mul3_tm2_cg0(const TM2& a, const TM3& b) {
    TM3 r; __m256d vac=_mm256_set1_pd(a.c), verr=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d bq=_mm256_load_pd(b.q+m); __m256d vl=vmul_dn(vac,bq), vh=vmul_up(vac,bq); _mm256_store_pd(r.q+m, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    alignas(32) double tlo[56], thi[56];
    for(int n=0;n<56;n+=4){ __m256d bt=_mm256_load_pd(b.t+n); _mm256_store_pd(tlo+n, vmul_dn(vac,bt)); _mm256_store_pd(thi+n, vmul_up(vac,bt)); }
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],mul_dn(ag,b.q[m])); thi[n]=add_up(thi[n],mul_up(ag,b.q[m])); } }
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr);
    double al=a.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), bt=b.cub_abs_up();
    double tail=add_up(add_up(mul_up(al,bt),mul_up(aq,bq)), mul_up(aq,bt));
    Iv ap=Iv(a.c)+Iv(-al,al)+a.quad_range(), bp=Iv(-bt,bt)+b.quad_range();
    r.rem=Iv(-es,es)+Iv(-tail,tail)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM3 mul3_c0_tonly(double ac, const Iv& arem, const TM3& b) {
    TM3 r; __m256d vac=_mm256_set1_pd(ac), verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d bt=_mm256_load_pd(b.t+n); __m256d vl=vmul_dn(vac,bt), vh=vmul_up(vac,bt); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr), bt=b.cub_abs_up();
    r.rem=Iv(-es,es)+Iv(ac)*b.rem+Iv(-bt,bt)*arem+arem*b.rem; return r;
}
inline TM3 mul3_lin_gen(const TM3& a, const TM3& b) {
    TM3 r; double clo=mul_dn(a.c,b.c), chi=mul_up(a.c,b.c); r.c=chi; double elo=sub_dn(clo,chi), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(mul_dn(a.c,b.g[k]),mul_dn(b.c,a.g[k])), h=add_up(mul_up(a.c,b.g[k]),mul_up(b.c,a.g[k])); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; double l=add_dn(mul_dn(a.c,b.q[m]),mul_dn(a.g[i],b.g[i])), h=add_up(mul_up(a.c,b.q[m]),mul_up(a.g[i],b.g[i])); r.q[m]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; double fl=add_dn(mul_dn(a.c,b.q[mj]),add_dn(mul_dn(a.g[i],b.g[j]),mul_dn(a.g[j],b.g[i]))), fh=add_up(mul_up(a.c,b.q[mj]),add_up(mul_up(a.g[i],b.g[j]),mul_up(a.g[j],b.g[i]))); r.q[mj]=fh; double ej=sub_up(fh,fl); elo=sub_dn(elo,ej); ehi=add_up(ehi,ej); }
    }
    alignas(32) double tlo[56], thi[56]; __m256d vac=_mm256_set1_pd(a.c), verr=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d bt=_mm256_load_pd(b.t+n); _mm256_store_pd(tlo+n, vmul_dn(vac,bt)); _mm256_store_pd(thi+n, vmul_up(vac,bt)); }
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; tlo[n]=add_dn(tlo[n],mul_dn(ag,b.q[m])); thi[n]=add_up(thi[n],mul_up(ag,b.q[m])); } }
    for(int n=0;n<56;n+=4){ __m256d vl=_mm256_load_pd(tlo+n), vh=_mm256_load_pd(thi+n); _mm256_store_pd(r.t+n, vh); verr=vadd_up(verr, vsub_up(vh,vl)); }
    double es=vhsum_up(verr); elo=sub_dn(elo,es); ehi=add_up(ehi,es);
    double al=a.lin_rad_up(), bt=b.cub_abs_up(), tail=mul_up(al,bt);
    r.rem=Iv(elo,ehi)+Iv(-tail,tail)+(Iv(a.c)+Iv(-al,al))*b.rem; return r;
}

inline TM4 iv_to_tm4(const Iv& iv, int idx) { double m=iv.mid(), h=max(sub_up(iv.hi,m),sub_up(m,iv.lo)); TM4 r(m); r.g[idx]=h; return r; }
inline TM4 cos_tm4(double x0, double h, int idx) {
    Iv c0=cos_iv(Iv(x0)), s0=sin_iv(Iv(x0)); double c=c0.mid(); Iv cerr=c0-Iv(c);
    Iv giv=(-h)*s0; double g=giv.mid(), ge=max(fabs(sub_dn(giv.lo,g)),fabs(sub_up(giv.hi,g)));
    double h2l=mul_dn(h,h), h2h=mul_up(h,h);
    Iv qiv=Iv(-0.5)*Iv(h2l,h2h)*c0; double q=qiv.mid(), qe=max(fabs(sub_dn(qiv.lo,q)),fabs(sub_up(qiv.hi,q)));
    double h3l=mul_dn(h2l,h), h3h=mul_up(h2h,h);
    Iv tiv=Iv(0.16666666666666666,0.16666666666666669)*Iv(h3l,h3h)*s0; double t=tiv.mid(), te=max(fabs(sub_dn(tiv.lo,t)),fabs(sub_up(tiv.hi,t)));
    double h4l=mul_dn(h2l,h2l), h4h=mul_up(h2h,h2h);
    Iv fiv=Iv(0.041666666666666664,0.041666666666666671)*Iv(h4l,h4h)*c0; double f=fiv.mid(), fe=max(fabs(sub_dn(fiv.lo,f)),fabs(sub_up(fiv.hi,f)));
    Iv sB=sin_iv(Iv(x0)+Iv(-h,h)); double h5=mul_up(0.0083333333333333349,mul_up(h4h,h));
    double err=add_up(add_up(ge,qe),add_up(te,fe));
    TM4 r(c); r.g[idx]=g; r.q[QIDX[idx][idx]]=q; r.t[CIDX[idx][idx][idx]]=t; r.f[FIDX[idx][idx][idx][idx]]=f;
    r.rem=cerr+Iv(-err,err)+Iv(-h5,h5)*sB; return r;
}
inline TM4 sin_tm4(double x0, double h, int idx) {
    Iv s0=sin_iv(Iv(x0)), c0=cos_iv(Iv(x0)); double c=s0.mid(); Iv cerr=s0-Iv(c);
    Iv giv=Iv(h)*c0; double g=giv.mid(), ge=max(fabs(sub_dn(giv.lo,g)),fabs(sub_up(giv.hi,g)));
    double h2l=mul_dn(h,h), h2h=mul_up(h,h);
    Iv qiv=Iv(-0.5)*Iv(h2l,h2h)*s0; double q=qiv.mid(), qe=max(fabs(sub_dn(qiv.lo,q)),fabs(sub_up(qiv.hi,q)));
    double h3l=mul_dn(h2l,h), h3h=mul_up(h2h,h);
    Iv tiv=Iv(-0.16666666666666669,-0.16666666666666666)*Iv(h3l,h3h)*c0; double t=tiv.mid(), te=max(fabs(sub_dn(tiv.lo,t)),fabs(sub_up(tiv.hi,t)));
    double h4l=mul_dn(h2l,h2l), h4h=mul_up(h2h,h2h);
    Iv fiv=Iv(0.041666666666666664,0.041666666666666671)*Iv(h4l,h4h)*s0; double f=fiv.mid(), fe=max(fabs(sub_dn(fiv.lo,f)),fabs(sub_up(fiv.hi,f)));
    Iv cB=cos_iv(Iv(x0)+Iv(-h,h)); double h5=mul_up(0.0083333333333333349,mul_up(h4h,h));
    double err=add_up(add_up(ge,qe),add_up(te,fe));
    TM4 r(c); r.g[idx]=g; r.q[QIDX[idx][idx]]=q; r.t[CIDX[idx][idx][idx]]=t; r.f[FIDX[idx][idx][idx][idx]]=f;
    r.rem=cerr+Iv(-err,err)+Iv(-h5,h5)*cB; return r;
}

struct CTM4 {
    TM4 re, im;
    constexpr CTM4():re(),im(){}
    constexpr CTM4(double r, double i=0):re(r),im(i){}
    constexpr CTM4(TM4 r, TM4 i=TM4(0.0)):re(r),im(i){}
    inline CIv range() const { return {re.range(), im.range()}; }
    inline double abs_hi() const {
        double a=re.abs_hi(), b=im.abs_hi();
        double n1=sqrt_up(add_up(mul_up(a,a),mul_up(b,b)));
        double s=sqrt_up(add_up(mul_up(re.c,re.c),mul_up(im.c,im.c)));
        for(int k=0;k<6;++k) s=add_up(s, sqrt_up(add_up(mul_up(re.g[k],re.g[k]),mul_up(im.g[k],im.g[k]))));
        for(int m=0;m<21;++m) s=add_up(s, sqrt_up(add_up(mul_up(re.q[m],re.q[m]),mul_up(im.q[m],im.q[m]))));
        for(int n=0;n<56;++n) s=add_up(s, sqrt_up(add_up(mul_up(re.t[n],re.t[n]),mul_up(im.t[n],im.t[n]))));
        for(int p=0;p<126;++p) s=add_up(s, sqrt_up(add_up(mul_up(re.f[p],re.f[p]),mul_up(im.f[p],im.f[p]))));
        double rr=re.rem.abs_hi(), ri=im.rem.abs_hi();
        s=add_up(s, sqrt_up(add_up(mul_up(rr,rr),mul_up(ri,ri))));
        return min(n1, s);
    }
    inline bool nonzero() const { return !re.range().contains_zero() || !im.range().contains_zero(); }
};
struct CTM3 {
    TM3 re, im;
    constexpr CTM3():re(),im(){}
    constexpr CTM3(double r, double i=0):re(r),im(i){}
    constexpr CTM3(TM3 r, TM3 i=TM3(0.0)):re(r),im(i){}
    inline double abs_hi() const {
        double a=re.abs_hi(), b=im.abs_hi();
        double n1=sqrt_up(add_up(mul_up(a,a),mul_up(b,b)));
        double s=sqrt_up(add_up(mul_up(re.c,re.c),mul_up(im.c,im.c)));
        for(int k=0;k<6;++k) s=add_up(s, sqrt_up(add_up(mul_up(re.g[k],re.g[k]),mul_up(im.g[k],im.g[k]))));
        for(int m=0;m<21;++m) s=add_up(s, sqrt_up(add_up(mul_up(re.q[m],re.q[m]),mul_up(im.q[m],im.q[m]))));
        for(int n=0;n<56;++n) s=add_up(s, sqrt_up(add_up(mul_up(re.t[n],re.t[n]),mul_up(im.t[n],im.t[n]))));
        double rr=re.rem.abs_hi(), ri=im.rem.abs_hi();
        s=add_up(s, sqrt_up(add_up(mul_up(rr,rr),mul_up(ri,ri))));
        return min(n1, s);
    }
};
struct CTM2 {
    TM2 re, im;
    constexpr CTM2():re(),im(){}
    constexpr CTM2(double r, double i=0):re(r),im(i){}
    constexpr CTM2(TM2 r, TM2 i=TM2(0.0)):re(r),im(i){}
    inline double abs_hi() const {
        double a=re.abs_hi(), b=im.abs_hi();
        double n1=sqrt_up(add_up(mul_up(a,a),mul_up(b,b)));
        double s=sqrt_up(add_up(mul_up(re.c,re.c),mul_up(im.c,im.c)));
        for(int k=0;k<6;++k) s=add_up(s, sqrt_up(add_up(mul_up(re.g[k],re.g[k]),mul_up(im.g[k],im.g[k]))));
        for(int m=0;m<21;++m) s=add_up(s, sqrt_up(add_up(mul_up(re.q[m],re.q[m]),mul_up(im.q[m],im.q[m]))));
        double rr=re.rem.abs_hi(), ri=im.rem.abs_hi();
        s=add_up(s, sqrt_up(add_up(mul_up(rr,rr),mul_up(ri,ri))));
        return min(n1, s);
    }
    inline CIv range() const { return {re.range(), im.range()}; }
};

inline CTM4 operator+(const CTM4& a, const CTM4& b){return {a.re+b.re,a.im+b.im};}
inline CTM4 operator-(const CTM4& a, const CTM4& b){return {a.re-b.re,a.im-b.im};}
inline CTM4 operator*(const CTM4& a, const CTM4& b){return {a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re};}
inline CTM3 operator+(const CTM3& a, const CTM3& b){return {a.re+b.re,a.im+b.im};}
inline CTM3 operator-(const CTM3& a, const CTM3& b){return {a.re-b.re,a.im-b.im};}
inline CTM3 operator*(const CTM3& a, const CTM3& b){return {a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re};}
inline CTM3 operator*(double s, const CTM3& a){return {s*a.re,s*a.im};}
inline CTM2 operator+(const CTM2& a, const CTM2& b){return {a.re+b.re,a.im+b.im};}
inline CTM2 operator-(const CTM2& a, const CTM2& b){return {a.re-b.re,a.im-b.im};}
inline CTM2 operator*(const CTM2& a, const CTM2& b){return {a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re};}
inline CTM2 operator*(double s, const CTM2& a){return {s*a.re,s*a.im};}

inline CTM3 trunc_ctm3(const CTM4& a){return {trunc_tm3(a.re),trunc_tm3(a.im)};}
inline CTM2 trunc_ctm2(const CTM4& a){return {trunc_tm2(a.re),trunc_tm2(a.im)};}
inline CTM2 trunc_ctm2_from_3(const CTM3& a){return {trunc_tm2_from_tm3(a.re),trunc_tm2_from_tm3(a.im)};}
inline CTM3 ctm2_to_3(const CTM2& a){return {tm2_to_tm3(a.re),tm2_to_tm3(a.im)};}

inline void cfmadd_tm4(CTM4& dst, complex<double> w, const TM4& src){ fmadd_tm4(dst.re,w.real(),src); fmadd_tm4(dst.im,w.imag(),src); }
inline void cfmadd_tm3(CTM3& dst, complex<double> w, const TM4& src){ fmadd_tm3_from_tm4(dst.re,w.real(),src); fmadd_tm3_from_tm4(dst.im,w.imag(),src); }
inline void cfmadd_tm2(CTM2& dst, complex<double> w, const TM4& src){ fmadd_tm2_from_tm4(dst.re,w.real(),src); fmadd_tm2_from_tm4(dst.im,w.imag(),src); }

inline CTM4 cmul_c0_c0(const CTM4& a, const CTM4& b){return {mul_c0_c0(a.re,b.re)-mul_c0_c0(a.im,b.im), mul_c0_c0(a.re,b.im)+mul_c0_c0(a.im,b.re)};}
inline CTM4 cmul_cg0_c0(const CTM4& a, const CTM4& b){return {mul_cg0_c0(a.re,b.re)-mul_cg0_c0(a.im,b.im), mul_cg0_c0(a.re,b.im)+mul_cg0_c0(a.im,b.re)};}
inline CTM4 cmul_cg0_cg0(const CTM4& a, const CTM4& b){return {mul_cg0_cg0(a.re,b.re)-mul_cg0_cg0(a.im,b.im), mul_cg0_cg0(a.re,b.im)+mul_cg0_cg0(a.im,b.re)};}
inline CTM4 cmul_cgq0_c0(const CTM4& a, const CTM4& b){return {mul_cgq0_c0(a.re,b.re)-mul_cgq0_c0(a.im,b.im), mul_cgq0_c0(a.re,b.im)+mul_cgq0_c0(a.im,b.re)};}
inline CTM4 cmul_gen_c0(const CTM4& a, const CTM4& b){return {mul_gen_c0(a.re,b.re)-mul_gen_c0(a.im,b.im), mul_gen_c0(a.re,b.im)+mul_gen_c0(a.im,b.re)};}
inline CTM4 cmul_tm3_cg0(const CTM3& a, const CTM4& b){return {mul_tm3_cg0(a.re,b.re)-mul_tm3_cg0(a.im,b.im), mul_tm3_cg0(a.re,b.im)+mul_tm3_cg0(a.im,b.re)};}
inline CTM4 cmul_tm2_cgq0(const CTM2& a, const CTM4& b){return {mul_tm2_cgq0(a.re,b.re)-mul_tm2_cgq0(a.im,b.im), mul_tm2_cgq0(a.re,b.im)+mul_tm2_cgq0(a.im,b.re)};}
inline CTM4 cmul_c0_fonly(complex<double> ac, const CIv& ar, const CTM4& b){
    Iv ar_r = ar.re - Iv(ac.real()), ar_i = ar.im - Iv(ac.imag());
    return {mul_c0_fonly(ac.real(),ar_r,b.re)-mul_c0_fonly(ac.imag(),ar_i,b.im),
            mul_c0_fonly(ac.real(),ar_r,b.im)+mul_c0_fonly(ac.imag(),ar_i,b.re)};
}
inline CTM3 cmul3_gen_c0(const CTM3& a, const CTM3& b){return {mul3_gen_c0(a.re,b.re)-mul3_gen_c0(a.im,b.im), mul3_gen_c0(a.re,b.im)+mul3_gen_c0(a.im,b.re)};}
inline CTM3 cmul3_tm2_cg0(const CTM2& a, const CTM3& b){return {mul3_tm2_cg0(a.re,b.re)-mul3_tm2_cg0(a.im,b.im), mul3_tm2_cg0(a.re,b.im)+mul3_tm2_cg0(a.im,b.re)};}
inline CTM3 cmul3_c0_tonly(complex<double> ac, const CIv& ar, const CTM3& b){
    Iv ar_r = ar.re - Iv(ac.real()), ar_i = ar.im - Iv(ac.imag());
    return {mul3_c0_tonly(ac.real(),ar_r,b.re)-mul3_c0_tonly(ac.imag(),ar_i,b.im),
            mul3_c0_tonly(ac.real(),ar_r,b.im)+mul3_c0_tonly(ac.imag(),ar_i,b.re)};
}
inline CTM3 cmul3_lin_gen(const CTM3& a, const CTM3& b){return {mul3_lin_gen(a.re,b.re)-mul3_lin_gen(a.im,b.im), mul3_lin_gen(a.re,b.im)+mul3_lin_gen(a.im,b.re)};}


// ============================================================================
// Theorem B4-Med: Near-Circle (e1 <= 0.08) + Medium/Large a2 (inv_a2 = 1/a2 in [0, 2.0])
//   with e2 = sin(th2) in [0, 0.92075] (th2 in [0, 1.17], b2 = cos(th2) >= 0.390 > 0).
// Parameters: box = [0]=inv_a2, [1]=e1, [2]=th2, [3]=alpha, [4]=cI, [5]=beta.
// ============================================================================

static inline double sqrt_dn_upmode(double x) {
    if (x <= 0.0) return 0.0;
    double sh = sqrt_up(x);
    return (sh > 0.0) ? (-div_up(-x, sh)) : 0.0;
}
static inline double civ_abs_lo(const CIv& z) {
    double ar = z.re.contains_zero() ? 0.0 : min(fabs(z.re.lo), fabs(z.re.hi));
    double ai = z.im.contains_zero() ? 0.0 : min(fabs(z.im.lo), fabs(z.im.hi));
    return sqrt_dn_upmode(add_dn(mul_dn(ar, ar), mul_dn(ai, ai)));
}

// Exact 1D TM4 for b1 = sqrt(1 - e1^2) on e1 in [0, 0.12] (var idx = 1)
inline TM4 sqrt_om_sq_tm4(const Iv& e_iv, int idx) {
    double e0 = e_iv.mid(), h = max(sub_up(e_iv.hi, e0), sub_up(e0, e_iv.lo));
    Iv e0i(e0), e02(mul_dn(e0,e0), mul_up(e0,e0)), om0 = Iv(1.0) - e02;
    Iv b0(sqrt_dn_upmode(om0.lo), sqrt_up(om0.hi));
    Iv ib0(-div_up(-1.0, b0.hi), div_up(1.0, b0.lo));
    Iv iom0(-div_up(-1.0, om0.hi), div_up(1.0, om0.lo));
    Iv iom0_2 = iom0*iom0, iom0_3 = iom0_2*iom0;
    double h2l = mul_dn(h,h), h2h = mul_up(h,h), h3l = mul_dn(h2l,h), h3h = mul_up(h2h,h), h4l = mul_dn(h2l,h2l), h4h = mul_up(h2h,h2h);
    Iv c0_iv = b0;
    Iv c1_iv = (Iv(-1.0)*e0i*ib0) * Iv(h);
    Iv c2_iv = (Iv(-0.5)*ib0*iom0) * Iv(h2l, h2h);
    Iv c3_iv = (Iv(-0.5)*e0i*ib0*iom0_2) * Iv(h3l, h3h);
    Iv c4_iv = (Iv(-0.125)*(Iv(1.0) + Iv(4.0)*e02)*ib0*iom0_3) * Iv(h4l, h4h);
    double eh = e_iv.hi, eh2 = mul_up(eh, eh), om_lo = sub_dn(1.0, eh2);
    double iom_hi = div_up(1.0, om_lo), ib_hi = div_up(1.0, sqrt_dn_upmode(om_lo));
    double iom_hi4 = mul_up(mul_up(iom_hi,iom_hi), mul_up(iom_hi,iom_hi));
    double h5 = mul_up(h4h, h);
    double rem5 = mul_up(h5, mul_up(mul_up(0.375, eh), mul_up(add_up(3.0, mul_up(4.0, eh2)), mul_up(iom_hi4, ib_hi))));
    TM4 r;
    r.c = c0_iv.mid(); r.g[idx] = c1_iv.mid(); r.q[QIDX[idx][idx]] = c2_iv.mid();
    r.t[CIDX[idx][idx][idx]] = c3_iv.mid(); r.f[FIDX[idx][idx][idx][idx]] = c4_iv.mid();
    double ce = add_up(max(fabs(sub_dn(c0_iv.lo,r.c)), fabs(sub_up(c0_iv.hi,r.c))),
                add_up(max(fabs(sub_dn(c1_iv.lo,r.g[idx])), fabs(sub_up(c1_iv.hi,r.g[idx]))),
                add_up(max(fabs(sub_dn(c2_iv.lo,r.q[QIDX[idx][idx]])), fabs(sub_up(c2_iv.hi,r.q[QIDX[idx][idx]]))),
                add_up(max(fabs(sub_dn(c3_iv.lo,r.t[CIDX[idx][idx][idx]])), fabs(sub_up(c3_iv.hi,r.t[CIDX[idx][idx][idx]]))),
                       max(fabs(sub_dn(c4_iv.lo,r.f[FIDX[idx][idx][idx][idx]])), fabs(sub_up(c4_iv.hi,r.f[FIDX[idx][idx][idx][idx]])))))));
    r.rem = Iv(-add_up(rem5, ce), add_up(rem5, ce));
    return r;
}

struct SysB4M {
    TM4 ia2, e1, b1, e2, b2, Px, Py, Qx, Qy;
    CTM4 F1[5][3], F2[3][5];
    CIv F1r[5][3], F2r[3][5];
};

SysB4M build_sys_b4m(const Iv box[6]) {
    SysB4M S;
    S.ia2 = iv_to_tm4(box[0], 0);
    S.e1  = iv_to_tm4(box[1], 1);
    S.b1  = sqrt_om_sq_tm4(box[1], 1);
    double thm = box[2].mid(), thh = max(sub_up(box[2].hi, thm), sub_up(thm, box[2].lo));
    S.e2 = sin_tm4(thm, thh, 2); S.b2 = cos_tm4(thm, thh, 2);
    double am = box[3].mid(), ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
    TM4 ca = cos_tm4(am, ah, 3), sa = sin_tm4(am, ah, 3);
    TM4 cI = iv_to_tm4(box[4], 4);
    double bm = box[5].mid(), bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
    TM4 cb = cos_tm4(bm, bh, 5), sb = sin_tm4(bm, bh, 5);
    TM4 hp = 0.5*(TM4(1.0) + cI), hm = 0.5*(TM4(1.0) - cI);
    S.Px = mul_lin_gen(hp, ca) + mul_lin_gen(hm, cb);
    S.Py = mul_lin_gen(hp, sa) + mul_lin_gen(hm, sb);
    S.Qx = mul_lin_gen(hm, sb) - mul_lin_gen(hp, sa);
    S.Qy = mul_lin_gen(hp, ca) - mul_lin_gen(hm, cb);

    TM4 b1Py = S.b1 * S.Py, b1Qy = S.b1 * S.Qy;
    TM4 b2b1Qy = S.b2 * b1Qy, b2Qx = S.b2 * S.Qx;
    CTM4 Ap(b1Py, S.Px), Am(b1Py, -S.Px);
    CTM4 Bp(b2b1Qy, b2Qx), Bm(b2b1Qy, -b2Qx);
    CTM4 iBp(-Bp.im, Bp.re), iBm(-Bm.im, Bm.re);
    TM4 m2e2 = (-2.0) * S.e2;
    S.F1[3][2] = Ap - iBp; S.F1[1][2] = Am - iBm;
    S.F1[3][1] = {m2e2 * Ap.re, m2e2 * Ap.im}; S.F1[1][1] = {m2e2 * Am.re, m2e2 * Am.im};
    S.F1[3][0] = Ap + iBp; S.F1[1][0] = Am + iBm;
    TM4 ia2_e1 = mul_lin_gen(S.ia2, S.e1);
    TM4 ia2_e1sq = mul_lin_gen(S.e1, ia2_e1);
    TM4 t2_ia2_e1 = 2.0 * ia2_e1;
    S.F1[3][1] = S.F1[3][1] + CTM4(TM4(0.0), t2_ia2_e1);
    S.F1[1][1] = S.F1[1][1] + CTM4(TM4(0.0), -t2_ia2_e1);
    S.F1[4][1] = CTM4(TM4(0.0), -ia2_e1sq);
    S.F1[0][1] = CTM4(TM4(0.0), ia2_e1sq);

    TM4 e2sq = S.e2 * S.e2;
    S.F2[1][4] = CTM4(TM4(0.0), e2sq);
    S.F2[1][0] = CTM4(TM4(0.0), -e2sq);
    TM4 ia2_Px = S.ia2 * S.Px, ia2_b1Py = S.ia2 * b1Py;
    TM4 b2_ia2 = S.b2 * S.ia2, b2ia2_Qx = b2_ia2 * S.Qx, b2ia2_b1Qy = b2_ia2 * b1Qy;
    CTM4 Ds[3] = { CTM4(ia2_Px, ia2_b1Py), CTM4(2.0*(S.e2 - ia2_e1*S.Px)), CTM4(ia2_Px, -ia2_b1Py) };
    CTM4 Dc[3] = { CTM4(-b2ia2_Qx, -b2ia2_b1Qy), CTM4(2.0*(S.b2*(ia2_e1*S.Qx))), CTM4(-b2ia2_Qx, b2ia2_b1Qy) };
    for (int i = 0; i < 3; ++i) {
        S.F2[i][3] = {Dc[i].re + Ds[i].im, Dc[i].im - Ds[i].re};
        S.F2[i][1] = {Dc[i].re - Ds[i].im, Dc[i].im + Ds[i].re};
    }
    for(int i=0;i<5;++i) for(int j=0;j<3;++j) S.F1r[i][j] = S.F1[i][j].range();
    for(int i=0;i<3;++i) for(int j=0;j<5;++j) S.F2r[i][j] = S.F2[i][j].range();
    return S;
}

struct RootEval { bool ok; double score; double sens[6]; };
static constexpr double BINOM5[5][5] = {{1,0,0,0,0},{1,1,0,0,0},{1,2,1,0,0},{1,3,3,1,0},{1,4,6,4,1}};

inline void cfmadd_ctm4(CTM4& dst, complex<double> w, const CTM4& src) {
    fmadd_tm4(dst.re, w.real(), src.re); fmadd_tm4(dst.re, -w.imag(), src.im);
    fmadd_tm4(dst.im, w.real(), src.im); fmadd_tm4(dst.im,  w.imag(), src.re);
}
inline void cfmadd_ctm3(CTM3& dst, complex<double> w, const CTM4& src) {
    fmadd_tm3_from_tm4(dst.re, w.real(), src.re); fmadd_tm3_from_tm4(dst.re, -w.imag(), src.im);
    fmadd_tm3_from_tm4(dst.im, w.real(), src.im); fmadd_tm3_from_tm4(dst.im,  w.imag(), src.re);
}
inline void cfmadd_ctm2(CTM2& dst, complex<double> w, const CTM4& src) {
    fmadd_tm2_from_tm4(dst.re, w.real(), src.re); fmadd_tm2_from_tm4(dst.re, -w.imag(), src.im);
    fmadd_tm2_from_tm4(dst.im, w.real(), src.im); fmadd_tm2_from_tm4(dst.im,  w.imag(), src.re);
}

RootEval tm4_banach_b4m(const SysB4M& S, int& c1, int& c2, complex<double>& x0, complex<double>& y0, CTM4& Xout, CTM4& Yout) {
    RootEval ret{false, 1e9, {0,0,0,0,0,0}};
    auto coeff1 = [&](int i, int j) -> complex<double> { return {S.F1[i][j].re.c, S.F1[i][j].im.c}; };
    auto coeff2 = [&](int i, int j) -> complex<double> { return {S.F2[i][j].re.c, S.F2[i][j].im.c}; };
    {
        fesetround(FE_TONEAREST);
        double res_f = 1e9;
        for(int it=0;it<10;++it){
            complex<double> xp[5]{1.0}, yp[5]{1.0};
            for(int k=1;k<5;++k){ xp[k]=xp[k-1]*x0; yp[k]=yp[k-1]*y0; }
            complex<double> f1=0,f2=0,f1x=0,f1y=0,f2x=0,f2y=0;
            for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; complex<double> c=coeff1(ii,jj); f1+=c*xp[i]*yp[j]; if(i>0)f1x+=(double)i*c*xp[i-1]*yp[j]; if(j>0)f1y+=(double)j*c*xp[i]*yp[j-1]; }
            for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; complex<double> c=coeff2(ii,jj); f2+=c*xp[i]*yp[j]; if(i>0)f2x+=(double)i*c*xp[i-1]*yp[j]; if(j>0)f2y+=(double)j*c*xp[i]*yp[j-1]; }
            res_f = max(abs(f1), abs(f2));
            complex<double> det=f1x*f2y-f1y*f2x; if(abs(det)<1e-13){ fesetround(FE_UPWARD); return ret; }
            complex<double> dxn=-(f2y*f1-f1y*f2)/det, dyn=-(-f2x*f1+f1x*f2)/det;
            x0+=dxn; y0+=dyn; if(max(abs(dxn),abs(dyn))<1e-12 && res_f < 1e-8) break;
        }
        fesetround(FE_UPWARD);
        if (!isfinite(x0.real()) || !isfinite(x0.imag()) || !isfinite(y0.real()) || !isfinite(y0.imag()) || res_f > 1e-5) return ret;
    }
    if(abs(x0)>1.25){x0=1.0/x0;c1^=1;} if(abs(y0)>1.25){y0=1.0/y0;c2^=1;}
    if(abs(x0)<1e-5 || abs(y0)<1e-5) { ret.score=1e8; return ret; }
    if(fabs(abs(x0)-1.0)<1e-5 && fabs(abs(y0)-1.0)<1e-5) return ret;

    complex<double> xp0[5]{1.0}, yp0[5]{1.0};
    for(int k=1;k<5;++k){ xp0[k]=xp0[k-1]*x0; yp0[k]=yp0[k-1]*y0; }
    complex<double> j11=0, j12=0, j21=0, j22=0;
    for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; complex<double> c=coeff1(ii,jj); if(i>0)j11+=(double)i*c*xp0[i-1]*yp0[j]; if(j>0)j12+=(double)j*c*xp0[i]*yp0[j-1]; }
    for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; complex<double> c=coeff2(ii,jj); if(i>0)j21+=(double)i*c*xp0[i-1]*yp0[j]; if(j>0)j22+=(double)j*c*xp0[i]*yp0[j-1]; }
    complex<double> det=j11*j22-j12*j21; if(abs(det)<1e-13) return ret;
    complex<double> Y11=j22/det, Y12=-j12/det, Y21=-j21/det, Y22=j11/det;

    {
        fesetround(FE_TONEAREST);
        double lmove_pre = 0.0;
        for(int k=0;k<6;++k){
            complex<double> g1=0, g2=0;
            for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; g1+=complex<double>(S.F1[ii][jj].re.g[k], S.F1[ii][jj].im.g[k])*xp0[i]*yp0[j]; }
            for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; g2+=complex<double>(S.F2[ii][jj].re.g[k], S.F2[ii][jj].im.g[k])*xp0[i]*yp0[j]; }
            double s = max(abs(Y11*g1+Y12*g2), abs(Y21*g1+Y22*g2));
            ret.sens[k] = s; lmove_pre += s;
        }
        fesetround(FE_UPWARD);
        if (lmove_pre > 1.2) { ret.score = lmove_pre; return ret; }
    }

    CTM4 G1_4[3], G2_4[3];
    CTM3 G1_3[3], G2_3[3];
    CTM2 G1_2[4], G2_2[4];
    complex<double> G1_c[5][5]{}, G2_c[5][5]{};
    CIv G1r[5][5], G2r[5][5];

    auto accum_g = [&](int a, int b, complex<double> w1, complex<double> w2, const CTM4& f, const CIv& fr) {
        if (a+b <= 1) { int id=(a==0&&b==0)?0:(a==1?1:2); cfmadd_ctm4(G1_4[id],w1,f); cfmadd_ctm4(G2_4[id],w2,f); }
        else if (a+b == 2) { int id=(a==2)?0:(a==1?1:2); cfmadd_ctm3(G1_3[id],w1,f); cfmadd_ctm3(G2_3[id],w2,f); }
        else if (a+b == 3) { int id=3-a; cfmadd_ctm2(G1_2[id],w1,f); cfmadd_ctm2(G2_2[id],w2,f); }
        else { complex<double> fc(f.re.c, f.im.c); G1_c[a][b]+=w1*fc; G2_c[a][b]+=w2*fc; }
        G1r[a][b] = G1r[a][b] + CIv(Iv(w1.real()),Iv(w1.imag()))*fr;
        G2r[a][b] = G2r[a][b] + CIv(Iv(w2.real()),Iv(w2.imag()))*fr;
    };
    for(int i=0;i<5;++i) for(int j=0;j<3;++j){
        int ii=c1?(4-i):i, jj=c2?(2-j):j;
        for(int a=0;a<=i;++a) for(int b=0;b<=j;++b){
            complex<double> w=BINOM5[i][a]*BINOM5[j][b]*xp0[i-a]*yp0[j-b];
            accum_g(a,b, Y11*w, Y21*w, S.F1[ii][jj], S.F1r[ii][jj]);
        }
    }
    for(int i=0;i<3;++i) for(int j=0;j<5;++j){
        int ii=c1?(2-i):i, jj=c2?(4-j):j;
        for(int a=0;a<=i;++a) for(int b=0;b<=j;++b){
            complex<double> w=BINOM5[i][a]*BINOM5[j][b]*xp0[i-a]*yp0[j-b];
            accum_g(a,b, Y12*w, Y22*w, S.F2[ii][jj], S.F2r[ii][jj]);
        }
    }
    complex<double> dxg[6], dyg[6], dxq[21]{}, dyq[21]{}, dxt[56]{}, dyt[56]{}, dxf[126]{}, dyf[126]{};
    auto g1c = [&](int id, int d, int k) -> complex<double> {
        if(d==1) return {G1_4[id].re.g[k],G1_4[id].im.g[k]}; if(d==2) return {G1_4[id].re.q[k],G1_4[id].im.q[k]};
        if(d==3) return {G1_4[id].re.t[k],G1_4[id].im.t[k]}; return {G1_4[id].re.f[k],G1_4[id].im.f[k]};
    };
    auto g2c = [&](int id, int d, int k) -> complex<double> {
        if(d==1) return {G2_4[id].re.g[k],G2_4[id].im.g[k]}; if(d==2) return {G2_4[id].re.q[k],G2_4[id].im.q[k]};
        if(d==3) return {G2_4[id].re.t[k],G2_4[id].im.t[k]}; return {G2_4[id].re.f[k],G2_4[id].im.f[k]};
    };
    auto g13 = [&](int id, int d, int k) -> complex<double> {
        if(d==0) return {G1_3[id].re.c,G1_3[id].im.c}; if(d==1) return {G1_3[id].re.g[k],G1_3[id].im.g[k]};
        return {G1_3[id].re.q[k],G1_3[id].im.q[k]};
    };
    auto g23 = [&](int id, int d, int k) -> complex<double> {
        if(d==0) return {G2_3[id].re.c,G2_3[id].im.c}; if(d==1) return {G2_3[id].re.g[k],G2_3[id].im.g[k]};
        return {G2_3[id].re.q[k],G2_3[id].im.q[k]};
    };
    auto g12 = [&](int id, int d, int k) -> complex<double> { return d==0?complex<double>(G1_2[id].re.c,G1_2[id].im.c):complex<double>(G1_2[id].re.g[k],G1_2[id].im.g[k]); };
    auto g22 = [&](int id, int d, int k) -> complex<double> { return d==0?complex<double>(G2_2[id].re.c,G2_2[id].im.c):complex<double>(G2_2[id].re.g[k],G2_2[id].im.g[k]); };

    for(int k=0;k<6;++k){ dxg[k]=-g1c(0,1,k); dyg[k]=-g2c(0,1,k); ret.sens[k]=max(abs(dxg[k]),abs(dyg[k])); }
    complex<double> xx_q[21]{}, xy_q[21]{}, yy_q[21]{};
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; xx_q[m]=dxg[i]*dxg[i]; xy_q[m]=dxg[i]*dyg[i]; yy_q[m]=dyg[i]*dyg[i];
        dxq[m]=-(g1c(0,2,m)+g1c(1,1,i)*dxg[i]+g1c(2,1,i)*dyg[i]+g13(0,0,0)*xx_q[m]+g13(1,0,0)*xy_q[m]+g13(2,0,0)*yy_q[m]);
        dyq[m]=-(g2c(0,2,m)+g2c(1,1,i)*dxg[i]+g2c(2,1,i)*dyg[i]+g23(0,0,0)*xx_q[m]+g23(1,0,0)*xy_q[m]+g23(2,0,0)*yy_q[m]);
        for(int j=i+1;j<6;++j){
            int mj=QIDX[i][j]; xx_q[mj]=2.0*dxg[i]*dxg[j]; xy_q[mj]=dxg[i]*dyg[j]+dxg[j]*dyg[i]; yy_q[mj]=2.0*dyg[i]*dyg[j];
            dxq[mj]=-(g1c(0,2,mj)+g1c(1,1,i)*dxg[j]+g1c(1,1,j)*dxg[i]+g1c(2,1,i)*dyg[j]+g1c(2,1,j)*dyg[i]+g13(0,0,0)*xx_q[mj]+g13(1,0,0)*xy_q[mj]+g13(2,0,0)*yy_q[mj]);
            dyq[mj]=-(g2c(0,2,mj)+g2c(1,1,i)*dxg[j]+g2c(1,1,j)*dxg[i]+g2c(2,1,i)*dyg[j]+g2c(2,1,j)*dyg[i]+g23(0,0,0)*xx_q[mj]+g23(1,0,0)*xy_q[mj]+g23(2,0,0)*yy_q[mj]);
        }
    }
    complex<double> xx_t[56]{}, xy_t[56]{}, yy_t[56]{}, xxx_t[56]{}, xxy_t[56]{}, xyy_t[56]{}, yyy_t[56]{};
    for(int k=0;k<6;++k) for(int m=0;m<21;++m){
        int n=C_OF_KM[k][m];
        xx_t[n]+=2.0*dxg[k]*dxq[m]; xy_t[n]+=dxg[k]*dyq[m]+dyg[k]*dxq[m]; yy_t[n]+=2.0*dyg[k]*dyq[m];
        xxx_t[n]+=dxg[k]*xx_q[m]; xxy_t[n]+=dxg[k]*xy_q[m]; xyy_t[n]+=dyg[k]*xy_q[m]; yyy_t[n]+=dyg[k]*yy_q[m];
        dxt[n]-=g1c(1,1,k)*dxq[m]+g1c(2,1,k)*dyq[m]+g1c(1,2,m)*dxg[k]+g1c(2,2,m)*dyg[k]+g13(0,1,k)*xx_q[m]+g13(1,1,k)*xy_q[m]+g13(2,1,k)*yy_q[m];
        dyt[n]-=g2c(1,1,k)*dxq[m]+g2c(2,1,k)*dyq[m]+g2c(1,2,m)*dxg[k]+g2c(2,2,m)*dyg[k]+g23(0,1,k)*xx_q[m]+g23(1,1,k)*xy_q[m]+g23(2,1,k)*yy_q[m];
    }
    for(int n=0;n<56;++n){
        dxt[n]-=g1c(0,3,n)+g13(0,0,0)*xx_t[n]+g13(1,0,0)*xy_t[n]+g13(2,0,0)*yy_t[n]+g12(0,0,0)*xxx_t[n]+g12(1,0,0)*xxy_t[n]+g12(2,0,0)*xyy_t[n]+g12(3,0,0)*yyy_t[n];
        dyt[n]-=g2c(0,3,n)+g23(0,0,0)*xx_t[n]+g23(1,0,0)*xy_t[n]+g23(2,0,0)*yy_t[n]+g22(0,0,0)*xxx_t[n]+g22(1,0,0)*xxy_t[n]+g22(2,0,0)*xyy_t[n]+g22(3,0,0)*yyy_t[n];
    }
    complex<double> xx_f[126]{}, xy_f[126]{}, yy_f[126]{}, xxx_f[126]{}, xxy_f[126]{}, xyy_f[126]{}, yyy_f[126]{};
    complex<double> xxxx_f[126]{}, xxxy_f[126]{}, xxyy_f[126]{}, xyyy_f[126]{}, yyyy_f[126]{};
    for(int k=0;k<6;++k) for(int n=0;n<56;++n){
        int p=F_OF_KN[k][n];
        xx_f[p]+=2.0*dxg[k]*dxt[n]; xy_f[p]+=dxg[k]*dyt[n]+dyg[k]*dxt[n]; yy_f[p]+=2.0*dyg[k]*dyt[n];
        xxx_f[p]+=dxg[k]*xx_t[n]; xxy_f[p]+=dxg[k]*xy_t[n]; xyy_f[p]+=dyg[k]*xy_t[n]; yyy_f[p]+=dyg[k]*yy_t[n];
        xxxx_f[p]+=dxg[k]*xxx_t[n]; xxxy_f[p]+=dxg[k]*xxy_t[n]; xxyy_f[p]+=dxg[k]*xyy_t[n]; xyyy_f[p]+=dxg[k]*yyy_t[n]; yyyy_f[p]+=dyg[k]*yyy_t[n];
        dxf[p]-=g1c(1,1,k)*dxt[n]+g1c(2,1,k)*dyt[n]+g1c(1,3,n)*dxg[k]+g1c(2,3,n)*dyg[k]
               +g13(0,1,k)*xx_t[n]+g13(1,1,k)*xy_t[n]+g13(2,1,k)*yy_t[n]
               +g12(0,1,k)*xxx_t[n]+g12(1,1,k)*xxy_t[n]+g12(2,1,k)*xyy_t[n]+g12(3,1,k)*yyy_t[n];
        dyf[p]-=g2c(1,1,k)*dxt[n]+g2c(2,1,k)*dyt[n]+g2c(1,3,n)*dxg[k]+g2c(2,3,n)*dyg[k]
               +g23(0,1,k)*xx_t[n]+g23(1,1,k)*xy_t[n]+g23(2,1,k)*yy_t[n]
               +g22(0,1,k)*xxx_t[n]+g22(1,1,k)*xxy_t[n]+g22(2,1,k)*xyy_t[n]+g22(3,1,k)*yyy_t[n];
    }
    for(int m1=0;m1<21;++m1) for(int m2=0;m2<21;++m2){
        int p=F_OF_MM[m1][m2];
        xx_f[p]+=dxq[m1]*dxq[m2]; xy_f[p]+=dxq[m1]*dyq[m2]; yy_f[p]+=dyq[m1]*dyq[m2];
        xxx_f[p]+=dxq[m1]*xx_q[m2]; xxy_f[p]+=dxq[m1]*xy_q[m2]+dyq[m1]*xx_q[m2]; xyy_f[p]+=dxq[m1]*yy_q[m2]+dyq[m1]*xy_q[m2]; yyy_f[p]+=dyq[m1]*yy_q[m2];
        dxf[p]-=g1c(1,2,m1)*dxq[m2]+g1c(2,2,m1)*dyq[m2]+g13(0,2,m1)*xx_q[m2]+g13(1,2,m1)*xy_q[m2]+g13(2,2,m1)*yy_q[m2];
        dyf[p]-=g2c(1,2,m1)*dxq[m2]+g2c(2,2,m1)*dyq[m2]+g23(0,2,m1)*xx_q[m2]+g23(1,2,m1)*xy_q[m2]+g23(2,2,m1)*yy_q[m2];
    }
    for(int p=0;p<126;++p){
        dxf[p]-=g1c(0,4,p)+g13(0,0,0)*xx_f[p]+g13(1,0,0)*xy_f[p]+g13(2,0,0)*yy_f[p]
               +g12(0,0,0)*xxx_f[p]+g12(1,0,0)*xxy_f[p]+g12(2,0,0)*xyy_f[p]+g12(3,0,0)*yyy_f[p]
               +G1_c[4][0]*xxxx_f[p]+G1_c[3][1]*xxxy_f[p]+G1_c[2][2]*xxyy_f[p]+G1_c[1][3]*xyyy_f[p]+G1_c[0][4]*yyyy_f[p];
        dyf[p]-=g2c(0,4,p)+g23(0,0,0)*xx_f[p]+g23(1,0,0)*xy_f[p]+g23(2,0,0)*yy_f[p]
               +g22(0,0,0)*xxx_f[p]+g22(1,0,0)*xxy_f[p]+g22(2,0,0)*xyy_f[p]+g22(3,0,0)*yyy_f[p]
               +G2_c[4][0]*xxxx_f[p]+G2_c[3][1]*xxxy_f[p]+G2_c[2][2]*xxyy_f[p]+G2_c[1][3]*xyyy_f[p]+G2_c[0][4]*yyyy_f[p];
    }
    CTM4 dx, dy;
    for(int k=0;k<6;++k)   { dx.re.g[k]=dxg[k].real(); dx.im.g[k]=dxg[k].imag(); dy.re.g[k]=dyg[k].real(); dy.im.g[k]=dyg[k].imag(); }
    for(int m=0;m<21;++m)  { dx.re.q[m]=dxq[m].real(); dx.im.q[m]=dxq[m].imag(); dy.re.q[m]=dyq[m].real(); dy.im.q[m]=dyq[m].imag(); }
    for(int n=0;n<56;++n)  { dx.re.t[n]=dxt[n].real(); dx.im.t[n]=dxt[n].imag(); dy.re.t[n]=dyt[n].real(); dy.im.t[n]=dyt[n].imag(); }
    for(int p=0;p<126;++p) { dx.re.f[p]=dxf[p].real(); dx.im.f[p]=dxf[p].imag(); dy.re.f[p]=dyf[p].real(); dy.im.f[p]=dyf[p].imag(); }

    double rdx=dx.abs_hi(), rdy=dy.abs_hi();
    if (rdx > 1.5 || rdy > 1.5) { ret.score=max(rdx,rdy); return ret; }
    double rxp[5]={1.0, rdx, mul_up(rdx,rdx), 0, 0}; rxp[3]=mul_up(rxp[2],rdx); rxp[4]=mul_up(rxp[2],rxp[2]);
    double ryp[5]={1.0, rdy, mul_up(rdy,rdy), 0, 0}; ryp[3]=mul_up(ryp[2],rdy); ryp[4]=mul_up(ryp[2],ryp[2]);

    CTM4 dx2=cmul_c0_c0(dx,dx), dxdy=cmul_c0_c0(dx,dy), dy2=cmul_c0_c0(dy,dy);
    CTM4 dx3=cmul_cg0_c0(dx2,dx), dx2y=cmul_cg0_c0(dx2,dy), dxy2=cmul_cg0_c0(dy2,dx), dy3=cmul_cg0_c0(dy2,dy);
    CTM4 dx4=cmul_cg0_cg0(dx2,dx2), dx3y=cmul_cgq0_c0(dx3,dy), dx2y2=cmul_cg0_cg0(dx2,dy2), dxy3=cmul_cgq0_c0(dy3,dx), dy4=cmul_cg0_cg0(dy2,dy2);

    auto eval_G0 = [&](const CTM4 G4[3], const CTM3 G3[3], const CTM2 G2[4], const complex<double> Gc[5][5], const CIv Gr[5][5]) {
        CTM4 s = G4[0] + cmul_gen_c0(G4[1],dx) + cmul_gen_c0(G4[2],dy)
               + cmul_tm3_cg0(G3[0],dx2) + cmul_tm3_cg0(G3[1],dxdy) + cmul_tm3_cg0(G3[2],dy2)
               + cmul_tm2_cgq0(G2[0],dx3) + cmul_tm2_cgq0(G2[1],dx2y) + cmul_tm2_cgq0(G2[2],dxy2) + cmul_tm2_cgq0(G2[3],dy3)
               + cmul_c0_fonly(Gc[4][0],Gr[4][0],dx4) + cmul_c0_fonly(Gc[3][1],Gr[3][1],dx3y)
               + cmul_c0_fonly(Gc[2][2],Gr[2][2],dx2y2) + cmul_c0_fonly(Gc[1][3],Gr[1][3],dxy3) + cmul_c0_fonly(Gc[0][4],Gr[0][4],dy4);
        double rr = 0.0;
        for(int a=0;a<5;++a) for(int b=0;b<5;++b) if(!(a>2&&b>2) && a+b>=5)
            rr = add_up(rr, mul_up(Gr[a][b].abs_hi(), mul_up(rxp[a], ryp[b])));
        s.re.rem=s.re.rem+Iv(-rr,rr); s.im.rem=s.im.rem+Iv(-rr,rr); return s;
    };
    double g1_abs = eval_G0(G1_4, G1_3, G1_2, G1_c, G1r).abs_hi();
    double g2_abs = eval_G0(G2_4, G2_3, G2_2, G2_c, G2r).abs_hi();
    double g_hi = max(g1_abs, g2_abs);
    if (g_hi > 0.70) { ret.score = mul_up(5.0, g_hi); return ret; }

    CTM3 dx_3=trunc_ctm3(dx), dy_3=trunc_ctm3(dy), dx2_3=trunc_ctm3(dx2), dxdy_3=trunc_ctm3(dxdy), dy2_3=trunc_ctm3(dy2);
    CTM3 dx3_3=trunc_ctm3(dx3), dx2y_3=trunc_ctm3(dx2y), dxy2_3=trunc_ctm3(dxy2), dy3_3=trunc_ctm3(dy3);
    auto eval_Gx_tm3 = [&](const CTM4 G4[3], const CTM3 G3[3], const CTM2 G2[4], const complex<double> Gc[5][5], const CIv Gr[5][5]) {
        CTM3 s = trunc_ctm3(G4[1]) + cmul3_gen_c0(2.0*G3[0], dx_3) + cmul3_gen_c0(G3[1], dy_3)
               + cmul3_tm2_cg0(3.0*G2[0], dx2_3) + cmul3_tm2_cg0(2.0*G2[1], dxdy_3) + cmul3_tm2_cg0(G2[2], dy2_3)
               + cmul3_c0_tonly(4.0*Gc[4][0], 4.0*Gr[4][0], dx3_3) + cmul3_c0_tonly(3.0*Gc[3][1], 3.0*Gr[3][1], dx2y_3)
               + cmul3_c0_tonly(2.0*Gc[2][2], 2.0*Gr[2][2], dxy2_3) + cmul3_c0_tonly(Gc[1][3], Gr[1][3], dy3_3);
        double rr = 0.0;
        for(int a=1;a<5;++a) for(int b=0;b<5;++b) if(!(a>2&&b>2) && a+b>=5)
            rr = add_up(rr, mul_up(mul_up((double)a, Gr[a][b].abs_hi()), mul_up(rxp[a-1], ryp[b])));
        s.re.rem=s.re.rem+Iv(-rr,rr); s.im.rem=s.im.rem+Iv(-rr,rr); return s;
    };
    auto eval_Gy_tm3 = [&](const CTM4 G4[3], const CTM3 G3[3], const CTM2 G2[4], const complex<double> Gc[5][5], const CIv Gr[5][5]) {
        CTM3 s = trunc_ctm3(G4[2]) + cmul3_gen_c0(G3[1], dx_3) + cmul3_gen_c0(2.0*G3[2], dy_3)
               + cmul3_tm2_cg0(G2[1], dx2_3) + cmul3_tm2_cg0(2.0*G2[2], dxdy_3) + cmul3_tm2_cg0(3.0*G2[3], dy2_3)
               + cmul3_c0_tonly(Gc[3][1], Gr[3][1], dx3_3) + cmul3_c0_tonly(2.0*Gc[2][2], 2.0*Gr[2][2], dx2y_3)
               + cmul3_c0_tonly(3.0*Gc[1][3], 3.0*Gr[1][3], dxy2_3) + cmul3_c0_tonly(4.0*Gc[0][4], 4.0*Gr[0][4], dy3_3);
        double rr = 0.0;
        for(int a=0;a<5;++a) for(int b=1;b<5;++b) if(!(a>2&&b>2) && a+b>=5)
            rr = add_up(rr, mul_up(mul_up((double)b, Gr[a][b].abs_hi()), mul_up(rxp[a], ryp[b-1])));
        s.re.rem=s.re.rem+Iv(-rr,rr); s.im.rem=s.im.rem+Iv(-rr,rr); return s;
    };
    CTM3 g1x=eval_Gx_tm3(G1_4,G1_3,G1_2,G1_c,G1r), g1y=eval_Gy_tm3(G1_4,G1_3,G1_2,G1_c,G1r);
    CTM3 g2x=eval_Gx_tm3(G2_4,G2_3,G2_2,G2_c,G2r), g2y=eval_Gy_tm3(G2_4,G2_3,G2_2,G2_c,G2r);
    for(int k=0;k<6;++k) {
        double jsn = max(hypot(g1x.re.g[k],g1x.im.g[k])+hypot(g1y.re.g[k],g1y.im.g[k]),
                         hypot(g2x.re.g[k],g2x.im.g[k])+hypot(g2y.re.g[k],g2y.im.g[k]));
        ret.sens[k] = max(ret.sens[k], 0.35 * jsn);
    }

    CTM2 dx_2=trunc_ctm2(dx), dy_2=trunc_ctm2(dy);
    auto eval_B2_tm2 = [&](const CTM3 G3[3], const CTM2 G2[4], const CIv Gr[5][5], int da, int db) {
        CTM2 s; double rr=0.0;
        if (da==2 && db==0) {
            s = trunc_ctm2_from_3(G3[0]) + (3.0*G2[0])*dx_2 + G2[1]*dy_2;
            rr = add_up(add_up(mul_up(6.0,mul_up(Gr[4][0].abs_hi(),rxp[2])), mul_up(3.0,mul_up(Gr[3][1].abs_hi(),mul_up(rdx,rdy)))),
                        add_up(mul_up(Gr[2][2].abs_hi(),ryp[2]), add_up(mul_up(6.0,mul_up(Gr[4][1].abs_hi(),mul_up(rxp[2],rdy))),
                        add_up(mul_up(3.0,mul_up(Gr[3][2].abs_hi(),mul_up(rdx,ryp[2]))), mul_up(6.0,mul_up(Gr[4][2].abs_hi(),mul_up(rxp[2],ryp[2])))))));
        } else if (da==1 && db==1) {
            s = trunc_ctm2_from_3(G3[1]) + (2.0*G2[1])*dx_2 + (2.0*G2[2])*dy_2;
            rr = add_up(add_up(mul_up(3.0,mul_up(Gr[3][1].abs_hi(),rxp[2])), mul_up(4.0,mul_up(Gr[2][2].abs_hi(),mul_up(rdx,rdy)))),
                        add_up(mul_up(3.0,mul_up(Gr[1][3].abs_hi(),ryp[2])), add_up(mul_up(4.0,mul_up(Gr[4][1].abs_hi(),rxp[3])),
                        add_up(mul_up(6.0,mul_up(Gr[3][2].abs_hi(),mul_up(rxp[2],rdy))), add_up(mul_up(6.0,mul_up(Gr[2][3].abs_hi(),mul_up(rdx,ryp[2]))),
                        add_up(mul_up(4.0,mul_up(Gr[1][4].abs_hi(),ryp[3])), add_up(mul_up(8.0,mul_up(Gr[4][2].abs_hi(),mul_up(rxp[3],rdy))),
                               mul_up(8.0,mul_up(Gr[2][4].abs_hi(),mul_up(rdx,ryp[3]))))))))));
        } else {
            s = trunc_ctm2_from_3(G3[2]) + G2[2]*dx_2 + (3.0*G2[3])*dy_2;
            rr = add_up(add_up(mul_up(Gr[2][2].abs_hi(),rxp[2]), mul_up(3.0,mul_up(Gr[1][3].abs_hi(),mul_up(rdx,rdy)))),
                        add_up(mul_up(6.0,mul_up(Gr[0][4].abs_hi(),ryp[2])), add_up(mul_up(3.0,mul_up(Gr[2][3].abs_hi(),mul_up(rxp[2],rdy))),
                        add_up(mul_up(6.0,mul_up(Gr[1][4].abs_hi(),mul_up(rdx,ryp[2]))), mul_up(6.0,mul_up(Gr[2][4].abs_hi(),mul_up(rxp[2],ryp[2])))))));
        }
        s.re.rem=s.re.rem+Iv(-rr,rr); s.im.rem=s.im.rem+Iv(-rr,rr); return s;
    };
    CTM2 g1xx=eval_B2_tm2(G1_3,G1_2,G1r,2,0), g1xy=eval_B2_tm2(G1_3,G1_2,G1r,1,1), g1yy=eval_B2_tm2(G1_3,G1_2,G1r,0,2);
    CTM2 g2xx=eval_B2_tm2(G2_3,G2_2,G2r,2,0), g2xy=eval_B2_tm2(G2_3,G2_2,G2r,1,1), g2yy=eval_B2_tm2(G2_3,G2_2,G2r,0,2);

    double rem1[4]{}, rem2[4]{};
    for(int k=3;k<=6;++k) for(int a=0;a<5;++a) for(int b=0;b<5;++b){
        if((a>2&&b>2)||a+b!=k) continue; double s1=0,s2=0;
        for(int i=a;i<5;++i) for(int j=b;j<5;++j){
            if(i>2&&j>2) continue; double w=mul_up(BINOM5[i][a]*BINOM5[j][b], mul_up(rxp[i-a],ryp[j-b]));
            s1=add_up(s1,mul_up(w,G1r[i][j].abs_hi())); s2=add_up(s2,mul_up(w,G2r[i][j].abs_hi()));
        }
        rem1[k-3]=add_up(rem1[k-3],s1); rem2[k-3]=add_up(rem2[k-3],s2);
    }

    auto try_cert = [&](double l11, double l12, double l21, double l22, const CTM2 Mt[2][2]) -> bool {
        double m11a=Mt[0][0].abs_hi(), m12a=Mt[0][1].abs_hi(), m21a=Mt[1][0].abs_hi(), m22a=Mt[1][1].abs_hi();
        double e1v = add_up(mul_up(m11a, g1_abs), mul_up(m12a, g2_abs));
        double e2v = add_up(mul_up(m21a, g1_abs), mul_up(m22a, g2_abs));
        double eps_u=max(e1v,e2v), alp_u=max(add_up(l11,l12),add_up(l21,l22));
        ret.score=min(ret.score, max(alp_u, mul_up(5.0,eps_u)) + 0.5);
        if (eps_u > 0.65) return false;
        CTM2 h1xx=Mt[0][0]*g1xx+Mt[0][1]*g2xx, h1xy=Mt[0][0]*g1xy+Mt[0][1]*g2xy, h1yy=Mt[0][0]*g1yy+Mt[0][1]*g2yy;
        CTM2 h2xx=Mt[1][0]*g1xx+Mt[1][1]*g2xx, h2xy=Mt[1][0]*g1xy+Mt[1][1]*g2xy, h2yy=Mt[1][0]*g1yy+Mt[1][1]*g2yy;
        double b1xx=h1xx.abs_hi(), b1xy=h1xy.abs_hi(), b1yy=h1yy.abs_hi();
        double b2xx=h2xx.abs_hi(), b2xy=h2xy.abs_hi(), b2yy=h2yy.abs_hi();
        double scales[9][2]={{1.0,1.0},{1.0,1.0},{1.0,0.20},{1.0,0.04},{1.0,0.008},{1.0,0.0015},{0.20,1.0},{0.04,1.0},{0.008,1.0}};
        double sx=max(1e-4,sqrt(max(1e-12,e1v))), sy=max(1e-4,sqrt(max(1e-12,e2v))), smax=max(sx,sy);
        scales[1][0]=sx/smax; scales[1][1]=sy/smax;
        bool saw_bp = false, saw_real = false;
        for(int sc=0;sc<9;++sc){
            double s_x=scales[sc][0], s_y=scales[sc][1];
            double eps0=max(div_up(e1v,s_x),div_up(e2v,s_y));
            double alpha=max(add_up(l11,div_up(mul_up(l12,s_y),s_x)), add_up(div_up(mul_up(l21,s_x),s_y),l22));
            if(alpha>=0.94) continue;
            double B2_1=add_up(add_up(mul_up(b1xx,s_x),mul_up(b1xy,s_y)), div_up(mul_up(b1yy,mul_up(s_y,s_y)),s_x));
            double B2_2=add_up(add_up(div_up(mul_up(b2xx,mul_up(s_x,s_x)),s_y),mul_up(b2xy,s_x)), mul_up(b2yy,s_y));
            double B2_map=max(B2_1,B2_2);
            double oma=sub_dn(1.0,alpha), b2q=div_up(mul_up(4.0,mul_up(eps0,B2_map)), max(1e-8,mul_dn(oma,oma)));
            ret.score = min(ret.score, max(alpha, sqrt_up(b2q)));
            double disc=sub_dn(mul_dn(oma,oma), mul_up(4.0,mul_up(eps0,B2_map)));
            if(disc<=0.0) continue;
            double smin=min(s_x,s_y), B3p[4];
            for(int k=0;k<4;++k) B3p[k]=div_up(max(add_up(mul_up(m11a,rem1[k]),mul_up(m12a,rem2[k])), add_up(mul_up(m21a,rem1[k]),mul_up(m22a,rem2[k]))), smin);
            double r_lo=div_up(mul_up(2.0,eps0), add_dn(oma,sqrt(disc))), r_opt=div_up(oma, mul_up(2.0,max(1e-12,B2_map)));
            auto chk_b=[&](double r){
                double r2=mul_up(r,r),r3=mul_up(r2,r),r4=mul_up(r3,r),r5=mul_up(r4,r),r6=mul_up(r5,r);
                double rm=add_up(add_up(mul_up(B3p[0],r3),mul_up(B3p[1],r4)), add_up(mul_up(B3p[2],r5),mul_up(B3p[3],r6)));
                return add_up(add_up(eps0,mul_up(alpha,r)), add_up(mul_up(B2_map,r2),rm)) < r;
            };
            double rho=max(1e-12, min(r_opt, mul_up(r_lo,1.35)));
            if(!chk_b(rho)){ rho=max(1e-12, mul_up(r_lo,1.08)); if(!chk_b(rho)){ rho=r_opt; if(!chk_b(rho)) continue; } }
            double rx=mul_up(rho,s_x), ry=mul_up(rho,s_y);
            Xout=CTM4(x0.real(),x0.imag())+dx; Yout=CTM4(y0.real(),y0.imag())+dy;
            Xout.re.rem=Xout.re.rem+Iv(-rx,rx); Xout.im.rem=Xout.im.rem+Iv(-rx,rx);
            Yout.re.rem=Yout.re.rem+Iv(-ry,ry); Yout.im.rem=Yout.im.rem+Iv(-ry,ry);
            CIv Xr=Xout.range(), Yr=Yout.range();
            if ((Xr.re.contains_zero() && Xr.im.contains_zero()) || (Yr.re.contains_zero() && Yr.im.contains_zero())) { saw_bp=true; continue; }
            double xlo=civ_abs_lo(Xr), xhi=Xr.abs_hi(), ylo=civ_abs_lo(Yr), yhi=Yr.abs_hi();
            bool non_real = (xhi < 1.0 || xlo > 1.0 || yhi < 1.0 || ylo > 1.0);
            if (non_real) { ret.ok=true; ret.score=0.0; return true; }
            saw_real = true;
        }
        if (saw_bp) { ret.score=1e8; for(int k=0;k<6;++k) ret.sens[k]=0.0; }
        else if (saw_real) { ret.score = max(ret.score, 25.0); }
        return false;
    };

    { CTM2 MI[2][2]={{CTM2(1.0),CTM2(0.0)},{CTM2(0.0),CTM2(1.0)}};
      if (try_cert((CTM3(1.0)-g1x).abs_hi(), g1y.abs_hi(), g2x.abs_hi(), (CTM3(1.0)-g2y).abs_hi(), MI)) return ret; }
    CTM3 M1[2][2]={{CTM3(1.0),CTM3(0.0)},{CTM3(0.0),CTM3(1.0)}};
    for(int k=0;k<6;++k){
        M1[0][0].re.g[k]=-g1x.re.g[k]; M1[0][0].im.g[k]=-g1x.im.g[k]; M1[0][1].re.g[k]=-g1y.re.g[k]; M1[0][1].im.g[k]=-g1y.im.g[k];
        M1[1][0].re.g[k]=-g2x.re.g[k]; M1[1][0].im.g[k]=-g2x.im.g[k]; M1[1][1].re.g[k]=-g2y.re.g[k]; M1[1][1].im.g[k]=-g2y.im.g[k];
    }
    CTM3 E11=cmul3_lin_gen(M1[0][0],g1x)+cmul3_lin_gen(M1[0][1],g2x), E12=cmul3_lin_gen(M1[0][0],g1y)+cmul3_lin_gen(M1[0][1],g2y);
    CTM3 E21=cmul3_lin_gen(M1[1][0],g1x)+cmul3_lin_gen(M1[1][1],g2x), E22=cmul3_lin_gen(M1[1][0],g1y)+cmul3_lin_gen(M1[1][1],g2y);
    { CTM2 M1_2[2][2]={{trunc_ctm2_from_3(M1[0][0]),trunc_ctm2_from_3(M1[0][1])},{trunc_ctm2_from_3(M1[1][0]),trunc_ctm2_from_3(M1[1][1])}};
      if (try_cert((CTM3(1.0)-E11).abs_hi(), E12.abs_hi(), E21.abs_hi(), (CTM3(1.0)-E22).abs_hi(), M1_2)) return ret; }
    if (ret.score < 2.2) {
        CTM3 M2[2][2]={{M1[0][0],M1[0][1]},{M1[1][0],M1[1][1]}};
        for(int m=0;m<21;++m){
            M2[0][0].re.q[m]=-E11.re.q[m]; M2[0][0].im.q[m]=-E11.im.q[m]; M2[0][1].re.q[m]=-E12.re.q[m]; M2[0][1].im.q[m]=-E12.im.q[m];
            M2[1][0].re.q[m]=-E21.re.q[m]; M2[1][0].im.q[m]=-E21.im.q[m]; M2[1][1].re.q[m]=-E22.re.q[m]; M2[1][1].im.q[m]=-E22.im.q[m];
        }
        CTM3 F11=M2[0][0]*g1x+M2[0][1]*g2x, F12=M2[0][0]*g1y+M2[0][1]*g2y;
        CTM3 F21=M2[1][0]*g1x+M2[1][1]*g2x, F22=M2[1][0]*g1y+M2[1][1]*g2y;
        CTM2 M2_2[2][2]={{trunc_ctm2_from_3(M2[0][0]),trunc_ctm2_from_3(M2[0][1])},{trunc_ctm2_from_3(M2[1][0]),trunc_ctm2_from_3(M2[1][1])}};
        try_cert((CTM3(1.0)-F11).abs_hi(), F12.abs_hi(), F21.abs_hi(), (CTM3(1.0)-F22).abs_hi(), M2_2);
    }
    if (!ret.ok && ret.score < 1e7) {
        double sm=0, mx=0; for(int k=0;k<6;++k){ sm+=ret.sens[k]; mx=max(mx,ret.sens[k]); }
        if (mx > 1e-12) ret.score *= (0.4 + 0.6*(sm/mx));
    }
    return ret;
}

int certify_b4m_blowup(const SysB4M& S, const Iv box[6], const vector<tuple<int,int,CTM4,CTM4>>& ok_fin,
                       double bw_sens[6], double& bw_score) {
    TM2 ia2_t = trunc_tm2(S.ia2), e1_t = trunc_tm2(S.e1), b1_t = trunc_tm2(S.b1);
    TM2 e2_t = trunc_tm2(S.e2), b2_t = trunc_tm2(S.b2);
    TM2 Px_t = trunc_tm2(S.Px), Py_t = trunc_tm2(S.Py), Qx_t = trunc_tm2(S.Qx), Qy_t = trunc_tm2(S.Qy);
    TM2 eps_t = ia2_t * e1_t;
    TM2 eps2_t = eps_t * eps_t;
    TM2 e1sq_t = e1_t * e1_t, e2sq_t = e2_t * e2_t;
    Iv eps_r = eps_t.range();

    fesetround(FE_TONEAREST);
    double ia2m=ia2_t.c, e1m=e1_t.c, b1m=b1_t.c, e2m=e2_t.c, b2m=b2_t.c, epsm=eps_t.c;
    double Pxm=Px_t.c, Pym=Py_t.c, Qxm=Qx_t.c, Qym=Qy_t.c;
    complex<double> Cm(Pxm, Pym), Dm(-b2m*Qym, b2m*Qxm);
    complex<double> num = Cm + Dm, den = Cm - Dm;
    if (abs(num) < 1e-4 || abs(den) < 1e-4) { fesetround(FE_UPWARD); return 0; }
    complex<double> z2_star = sqrt(num / den);

    struct BwC { int c2; complex<double> W0, y0, Y11, Y12, Y21, Y22; };
    vector<BwC> cands;
    auto eval_pt = [&](int c2, complex<double> W, complex<double> y, complex<double>& f1, complex<double>& f2,
                       complex<double>& f1w, complex<double>& f1y, complex<double>& f2w, complex<double>& f2y) {
        complex<double> s = epsm * W, s2 = s * s, ds2 = 2.0 * epsm * epsm * W;
        complex<double> cu2 = 1.0 + s2, su2 = complex<double>(0.0, 1.0)*(1.0 - s2);
        complex<double> dcu2 = ds2, dsu2 = complex<double>(0.0, -1.0)*ds2;
        complex<double> At2 = -Pxm*su2 + b1m*Pym*cu2, dAt2 = -Pxm*dsu2 + b1m*Pym*dcu2;
        complex<double> Bt2 = b2m*(-Qxm*su2 + b1m*Qym*cu2), dBt2 = b2m*(-Qxm*dsu2 + b1m*Qym*dcu2);
        complex<double> y2 = y*y, cv2 = y2 + 1.0, dcv2 = 2.0*y;
        complex<double> sv2 = (c2==0 ? complex<double>(0,-1) : complex<double>(0,1))*(y2 - 1.0);
        complex<double> dsv2 = (c2==0 ? complex<double>(0,-2) : complex<double>(0,2))*y;
        complex<double> br1 = At2*(cv2 - 2.0*e2m*y) + Bt2*sv2;
        complex<double> dbr1_w = dAt2*(cv2 - 2.0*e2m*y) + dBt2*sv2;
        complex<double> dbr1_y = At2*(dcv2 - 2.0*e2m) + Bt2*dsv2;
        complex<double> tail1 = -2.0*ia2m*W*su2 + su2*cu2;
        complex<double> dtail1 = -2.0*ia2m*(su2 + W*dsu2) + dsu2*cu2 + su2*dcu2;
        f1 = 2.0*W*br1 + 2.0*y*tail1;
        f1w = 2.0*br1 + 2.0*W*dbr1_w + 2.0*y*dtail1;
        f1y = 2.0*W*dbr1_y + 2.0*tail1;
        complex<double> Ds2 = 2.0*e1m*W*(e2m - ia2m*e1m*Pxm) + Pxm*cu2 + b1m*Pym*su2;
        complex<double> dDs2 = 2.0*e1m*(e2m - ia2m*e1m*Pxm) + Pxm*dcu2 + b1m*Pym*dsu2;
        complex<double> Dc2 = b2m*(2.0*ia2m*e1m*e1m*W*Qxm - Qxm*cu2 - b1m*Qym*su2);
        complex<double> dDc2 = b2m*(2.0*ia2m*e1m*e1m*Qxm - Qxm*dcu2 - b1m*Qym*dsu2);
        f2 = -2.0*e1m*e2m*e2m*W*sv2*cv2 + 2.0*y*(Ds2*sv2 + Dc2*cv2);
        f2w = -2.0*e1m*e2m*e2m*sv2*cv2 + 2.0*y*(dDs2*sv2 + dDc2*cv2);
        f2y = -2.0*e1m*e2m*e2m*W*(dsv2*cv2 + sv2*dcv2) + 2.0*(Ds2*sv2 + Dc2*cv2) + 2.0*y*(Ds2*dsv2 + Dc2*dcv2);
    };

    for (double sgn : {1.0, -1.0}) {
        complex<double> z2 = sgn * z2_star;
        complex<double> cv = 0.5*(z2 + 1.0/z2), sv = complex<double>(0,-0.5)*(z2 - 1.0/z2);
        complex<double> denW = 2.0*(complex<double>(0,-1)*Cm*(cv - e2m) - Dm*sv - complex<double>(0,1)*ia2m);
        if (abs(denW) < 1e-3) continue;
        complex<double> W0 = complex<double>(0, -1) / denW;
        int c2 = (abs(z2) > 1.0) ? 1 : 0;
        complex<double> y0 = c2 ? (1.0/z2) : z2;
        complex<double> f1m, f2m, j11, j12, j21, j22;
        bool okn = true;
        for (int it=0; it<10; ++it) {
            eval_pt(c2, W0, y0, f1m, f2m, j11, j12, j21, j22);
            complex<double> dJ = j11*j22 - j12*j21;
            if (!isfinite(dJ.real())||!isfinite(dJ.imag())||abs(dJ)<1e-12) { okn=false; break; }
            complex<double> dW = -(j22*f1m - j12*f2m)/dJ, dy = -(-j21*f1m + j11*f2m)/dJ;
            W0 += dW; y0 += dy;
            if (max(abs(dW), abs(dy)) < 1e-13) break;
        }
        if (!okn || abs(W0) < 1e-5 || abs(y0) < 1e-5) continue;
        if (abs(y0) > 1.25) { y0 = 1.0/y0; c2 ^= 1; }
        eval_pt(c2, W0, y0, f1m, f2m, j11, j12, j21, j22);
        complex<double> dJ = j11*j22 - j12*j21;
        if (!isfinite(dJ.real())||!isfinite(dJ.imag())||abs(dJ)<1e-12) continue;
        cands.push_back({c2, W0, y0, j22/dJ, -j12/dJ, -j21/dJ, j11/dJ});
    }
    fesetround(FE_UPWARD);
    if (cands.empty()) return 0;

    CTM2 cia2(ia2_t), ce1(e1_t), cb1(b1_t), ce2(e2_t), cb2(b2_t), ceps2(eps2_t), ce1sq(e1sq_t), ce2sq(e2sq_t);
    CTM2 cPx(Px_t), cPy(Py_t), cQx(Qx_t), cQy(Qy_t);
    CIv iia2(ia2_t.range()), ie1(e1_t.range()), ib1(b1_t.range()), ie2(e2_t.range()), ib2(b2_t.range());
    CIv ieps2(eps2_t.range()), ie1sq(e1sq_t.range()), ie2sq(e2sq_t.range());
    CIv iPx(Px_t.range()), iPy(Py_t.range()), iQx(Qx_t.range()), iQy(Qy_t.range());

    vector<tuple<int, CIv, CIv>> ok_bw;
    double best_fail = 1e9;
    for (auto& cd : cands) {
        CTM2 cY11(cd.Y11.real(),cd.Y11.imag()), cY12(cd.Y12.real(),cd.Y12.imag());
        CTM2 cY21(cd.Y21.real(),cd.Y21.imag()), cY22(cd.Y22.real(),cd.Y22.imag());
        auto eval_tm2 = [&](const CTM2& W, const CTM2& Y, CTM2& f1, CTM2& f2) {
            CTM2 s2 = ceps2*(W*W);
            CTM2 cu2 = CTM2(1.0) + s2, su2 = CTM2(0.0, 1.0)*(CTM2(1.0) - s2);
            CTM2 At2 = (CTM2(0.0) - cPx*su2) + (cb1*cPy)*cu2;
            CTM2 Bt2 = cb2*((CTM2(0.0) - cQx*su2) + (cb1*cQy)*cu2);
            CTM2 Y2 = Y*Y, cv2 = Y2 + CTM2(1.0);
            CTM2 sv2 = (cd.c2==0 ? CTM2(0.0,-1.0) : CTM2(0.0,1.0))*(Y2 - CTM2(1.0));
            f1 = 2.0*W*(At2*(cv2 - 2.0*ce2*Y) + Bt2*sv2) + 2.0*Y*(su2*cu2 - 2.0*cia2*W*su2);
            CTM2 Ds2 = 2.0*ce1*W*(ce2 - cia2*ce1*cPx) + cPx*cu2 + (cb1*cPy)*su2;
            CTM2 Dc2 = cb2*(2.0*cia2*ce1sq*W*cQx - cQx*cu2 - (cb1*cQy)*su2);
            f2 = (CTM2(0.0) - 2.0*ce1*ce2sq*W*sv2*cv2) + 2.0*Y*(Ds2*sv2 + Dc2*cv2);
        };
        CTM2 F1_0, F2_0; eval_tm2(CTM2(cd.W0.real(),cd.W0.imag()), CTM2(cd.y0.real(),cd.y0.imag()), F1_0, F2_0);
        CTM2 V1_0 = cY11*F1_0 + cY12*F2_0, V2_0 = cY21*F1_0 + cY22*F2_0;
        CTM2 W_lin(cd.W0.real(),cd.W0.imag()), Y_lin(cd.y0.real(),cd.y0.imag());
        for(int k=0;k<6;++k){ W_lin.re.g[k]=-V1_0.re.g[k]; W_lin.im.g[k]=-V1_0.im.g[k]; Y_lin.re.g[k]=-V2_0.re.g[k]; Y_lin.im.g[k]=-V2_0.im.g[k]; }
        CTM2 F1_1, F2_1; eval_tm2(W_lin, Y_lin, F1_1, F2_1);
        CTM2 V1_1 = cY11*F1_1 + cY12*F2_1, V2_1 = cY21*F1_1 + cY22*F2_1;
        CTM2 W_q = W_lin, Y_q = Y_lin;
        for(int m=0;m<21;++m){ W_q.re.q[m]=-V1_1.re.q[m]; W_q.im.q[m]=-V1_1.im.q[m]; Y_q.re.q[m]=-V2_1.re.q[m]; Y_q.im.q[m]=-V2_1.im.q[m]; }
        CTM2 F1_r, F2_r; eval_tm2(W_q, Y_q, F1_r, F2_r);
        CTM2 V1_r = cY11*F1_r + cY12*F2_r, V2_r = cY21*F1_r + cY22*F2_r;
        CIv v1 = V1_r.range(), v2 = V2_r.range();
        double eW = max(v1.re.abs_hi(),v1.im.abs_hi()), eY = max(v2.re.abs_hi(),v2.im.abs_hi());
        if (!isfinite(eW) || !isfinite(eY)) continue;
        CIv Wqr = W_q.range(), Yqr = Y_q.range();
        CIv iY11(Iv(cd.Y11.real()),Iv(cd.Y11.imag())), iY12(Iv(cd.Y12.real()),Iv(cd.Y12.imag()));
        CIv iY21(Iv(cd.Y21.real()),Iv(cd.Y21.imag())), iY22(Iv(cd.Y22.real()),Iv(cd.Y22.imag()));
        bool cert_this = false;
        double best_kratio = 1e9;
        double mults[3] = {1.5, 2.5, 5.0};
        for (double mult : mults) {
            double rW = max(1e-7, mul_up(mult, eW)), rY = max(1e-7, mul_up(mult, eY));
            CIv WB(Iv(sub_dn(Wqr.re.lo,rW),add_up(Wqr.re.hi,rW)), Iv(sub_dn(Wqr.im.lo,rW),add_up(Wqr.im.hi,rW)));
            CIv YB(Iv(sub_dn(Yqr.re.lo,rY),add_up(Yqr.re.hi,rY)), Iv(sub_dn(Yqr.im.lo,rY),add_up(Yqr.im.hi,rY)));
            if ((WB.re.contains_zero() && WB.im.contains_zero()) || (YB.re.contains_zero() && YB.im.contains_zero())) continue;
            double z1_hi = mul_up(eps_r.hi, WB.abs_hi());
            if (!(z1_hi < 1.0)) continue;
            bool disj = true;
            for (auto& [fc1, fc2, fX, fY] : ok_fin) {
                CIv fXr = fX.range();
                if (fc1 == 0) {
                    if (!(z1_hi < civ_abs_lo(fXr))) { disj = false; break; }
                } else {
                    if (!(mul_up(z1_hi, fXr.abs_hi()) < 1.0)) { disj = false; break; }
                }
            }
            if (!disj) continue;

            CIv s2 = ieps2*(WB*WB), ds2 = CIv(Iv(2.0))*ieps2*WB;
            CIv cu2 = CIv(Iv(1.0)) + s2, su2 = CIv(Iv(0.0),Iv(1.0))*(CIv(Iv(1.0)) - s2);
            CIv dcu2 = ds2, dsu2 = CIv(Iv(0.0),Iv(-1.0))*ds2;
            CIv At2 = (CIv(Iv(0.0)) - iPx*su2) + (ib1*iPy)*cu2, dAt2 = (CIv(Iv(0.0)) - iPx*dsu2) + (ib1*iPy)*dcu2;
            CIv Bt2 = ib2*((CIv(Iv(0.0)) - iQx*su2) + (ib1*iQy)*cu2), dBt2 = ib2*((CIv(Iv(0.0)) - iQx*dsu2) + (ib1*iQy)*dcu2);
            CIv Y2 = YB*YB, cv2 = Y2 + CIv(Iv(1.0)), dcv2 = CIv(Iv(2.0))*YB;
            CIv sv2 = (cd.c2==0 ? CIv(Iv(0.0),Iv(-1.0)) : CIv(Iv(0.0),Iv(1.0)))*(Y2 - CIv(Iv(1.0)));
            CIv dsv2 = (cd.c2==0 ? CIv(Iv(0.0),Iv(-2.0)) : CIv(Iv(0.0),Iv(2.0)))*YB;
            CIv br1 = At2*(cv2 - CIv(Iv(2.0))*ie2*YB) + Bt2*sv2;
            CIv dbr1_w = dAt2*(cv2 - CIv(Iv(2.0))*ie2*YB) + dBt2*sv2;
            CIv dbr1_y = At2*(dcv2 - CIv(Iv(2.0))*ie2) + Bt2*dsv2;
            CIv tail1 = su2*cu2 - CIv(Iv(2.0))*iia2*WB*su2;
            CIv dtail1 = dsu2*cu2 + su2*dcu2 - CIv(Iv(2.0))*iia2*(su2 + WB*dsu2);
            CIv J11 = CIv(Iv(2.0))*br1 + CIv(Iv(2.0))*WB*dbr1_w + CIv(Iv(2.0))*YB*dtail1;
            CIv J12 = CIv(Iv(2.0))*WB*dbr1_y + CIv(Iv(2.0))*tail1;
            CIv Ds2 = CIv(Iv(2.0))*ie1*WB*(ie2 - iia2*ie1*iPx) + iPx*cu2 + (ib1*iPy)*su2;
            CIv dDs2 = CIv(Iv(2.0))*ie1*(ie2 - iia2*ie1*iPx) + iPx*dcu2 + (ib1*iPy)*dsu2;
            CIv Dc2 = ib2*(CIv(Iv(2.0))*iia2*ie1sq*WB*iQx - iQx*cu2 - (ib1*iQy)*su2);
            CIv dDc2 = ib2*(CIv(Iv(2.0))*iia2*ie1sq*iQx - iQx*dcu2 - (ib1*iQy)*dsu2);
            CIv J21 = (CIv(Iv(0.0)) - CIv(Iv(2.0))*ie1*ie2sq*sv2*cv2) + CIv(Iv(2.0))*YB*(dDs2*sv2 + dDc2*cv2);
            CIv J22 = (CIv(Iv(0.0)) - CIv(Iv(2.0))*ie1*ie2sq*WB*(dsv2*cv2 + sv2*dcv2)) + CIv(Iv(2.0))*(Ds2*sv2 + Dc2*cv2) + CIv(Iv(2.0))*YB*(Ds2*dsv2 + Dc2*dcv2);

            CIv K11 = CIv(Iv(1.0)) - (iY11*J11 + iY12*J21), K12 = CIv(Iv(0.0)) - (iY11*J12 + iY12*J22);
            CIv K21 = CIv(Iv(0.0)) - (iY21*J11 + iY22*J21), K22 = CIv(Iv(1.0)) - (iY21*J12 + iY22*J22);
            CIv dW(Iv(-rW,rW),Iv(-rW,rW)), dY(Iv(-rY,rY),Iv(-rY,rY));
            CIv img1 = (CIv(Iv(0.0)) - v1) + K11*dW + K12*dY;
            CIv img2 = (CIv(Iv(0.0)) - v2) + K21*dW + K22*dY;
            double kr = max(div_up(max(img1.re.abs_hi(),img1.im.abs_hi()), rW),
                            div_up(max(img2.re.abs_hi(),img2.im.abs_hi()), rY));
            if (kr < best_kratio) best_kratio = kr;
            if (max(img1.re.abs_hi(),img1.im.abs_hi()) < rW && max(img2.re.abs_hi(),img2.im.abs_hi()) < rY) {
                bool dup = false;
                for (auto& [gc2, gWB, gYB] : ok_bw) {
                    CIv d1 = WB - gWB;
                    CIv d2 = (cd.c2 == gc2) ? (YB - gYB) : (YB*gYB - CIv(Iv(1.0)));
                    if ((d1.re.contains_zero() && d1.im.contains_zero()) && (d2.re.contains_zero() && d2.im.contains_zero())) { dup = true; break; }
                }
                if (!dup) ok_bw.push_back({cd.c2, WB, YB});
                cert_this = true;
                break;
            }
        }
        if ((int)ok_fin.size() + (int)ok_bw.size() >= 2) return (int)ok_bw.size();
        if (!cert_this && abs(cd.W0) < 2.5 && best_kratio < 1e8) {
            double sc_w = max(0.05, abs(cd.W0)), sc_y = max(0.05, abs(cd.y0));
            if (best_kratio < best_fail) {
                best_fail = best_kratio; bw_score = best_kratio;
                for(int k=0;k<6;++k) {
                    bw_sens[k] = max(max(hypot(W_lin.re.g[k],W_lin.im.g[k])/sc_w, hypot(Y_lin.re.g[k],Y_lin.im.g[k])/sc_y),
                                     max(hypot(W_q.re.q[QIDX[k][k]],W_q.im.q[QIDX[k][k]])/sc_w, hypot(Y_q.re.q[QIDX[k][k]],Y_q.im.q[QIDX[k][k]])/sc_y));
                }
            }
        }
    }
    return (int)ok_bw.size();
}

struct Hint { int c1, c2; complex<double> x0, y0; };
vector<Hint> find_b4m_roots(double ia2, double e1, double th2, double alpha, double cI, double beta) {
    double ia2_orig = ia2, e1_orig = e1;
    ia2 = max(0.015, ia2); e1 = max(0.015, e1); alpha += 7e-3; beta += 1.1e-2; cI = min(0.999, max(5e-3, cI));
    double hp = 0.5*(1.0+cI), hm = 0.5*(1.0-cI);
    double Px = hp*cos(alpha)+hm*cos(beta), Py = hp*sin(alpha)+hm*sin(beta);
    double Qx = hm*sin(beta)-hp*sin(alpha), Qy = hp*cos(alpha)-hm*cos(beta);
    double b1 = sqrt(max(1e-14, 1.0 - e1*e1)), e2 = sin(th2), b2 = cos(th2);
    auto eval_H = [&](complex<double> z) {
        complex<double> zi=1.0/z, cu=0.5*(z+zi), su=complex<double>(0,-0.5)*(z-zi);
        complex<double> At=-Px*su+b1*Py*cu, Bt=b2*(-Qx*su+b1*Qy*cu), C=-e2*At+ia2*(-e1*su+e1*e1*su*cu);
        complex<double> Ds=e2+ia2*(-e1*Px+Px*cu+b1*Py*su), Dc=b2*ia2*(e1*Qx-Qx*cu-b1*Qy*su);
        double E0=-e2*e2; complex<double> KA=C*C-At*At, KB=C*C-Bt*Bt, z2=z*z, z4=z2*z2;
        return (z4*z4)*(E0*E0*KA*KB - 2.0*E0*C*(Bt*Dc*KB+At*Ds*KA) + (At*At+Bt*Bt)*(KB*Dc*Dc+KA*Ds*Ds+2.0*At*Bt*Dc*Ds));
    };
    constexpr int N=32; complex<double> vals[N], cs[17];
    for(int k=0;k<N;++k){ double th=TWO_PI_D*k/N; vals[k]=eval_H({cos(th),sin(th)}); }
    for(int j=0;j<=16;++j){ complex<double> s=0; for(int k=0;k<N;++k){ double th=-TWO_PI_D*((j*k)%N)/N; s+=vals[k]*complex<double>(cos(th),sin(th)); } cs[j]=s/(double)N; }
    complex<double> c[17], rs[16]; for(int j=0;j<=16;++j) c[j]=cs[j]/cs[16];
    for(int k=0;k<16;++k){ double a=TWO_PI_D*(k+0.137)/16.0, rr=0.7+0.35*(k%3); rs[k]={rr*cos(a),rr*sin(a)}; }
    for(int it=0;it<90;++it){
        double md=0;
        for(int i=0;i<16;++i){
            complex<double> z=rs[i], pv=c[16], dpv=0; for(int m=15;m>=0;--m){ dpv=dpv*z+pv; pv=pv*z+c[m]; }
            if(abs(pv)<1e-14) continue; complex<double> sm=0; for(int j=0;j<16;++j) if(j!=i) sm+=1.0/(z-rs[j]);
            complex<double> dz=pv/(dpv-pv*sm); double rel=abs(dz)/max(1.0,abs(z)); if(rel>0.6) dz*=0.6/rel; rs[i]-=dz; md=max(md,rel);
        }
        if(md<1e-11) break;
    }
    vector<Hint> out;
    for(int k=0;k<16;++k){
        complex<double> z1=rs[k]; if(abs(z1)>1.006 || abs(z1)<1e-5) continue;
        complex<double> z1i=1.0/z1, cu=0.5*(z1+z1i), su=complex<double>(0,-0.5)*(z1-z1i);
        complex<double> A=-Px*su+b1*Py*cu, B=b2*(-Qx*su+b1*Qy*cu), C=-e2*A+ia2*(-e1*su+e1*e1*su*cu);
        complex<double> qa=A-complex<double>(0,1)*B, qb=2.0*C, qc=A+complex<double>(0,1)*B, disc=sqrt(qb*qb-4.0*qa*qc);
        complex<double> z2s[2]={(-qb+disc)/(2.0*qa), (-qb-disc)/(2.0*qa)};
        auto f2e=[&](complex<double> z2){
            complex<double> cv=0.5*(z2+1.0/z2), sv=complex<double>(0,-0.5)*(z2-1.0/z2);
            complex<double> Ds=e2+ia2*(-e1*Px+Px*cu+b1*Py*su), Dc=b2*ia2*(e1*Qx-Qx*cu-b1*Qy*su);
            return abs(-e2*e2*sv*cv+Ds*sv+Dc*cv)/(1.0+abs(z2)*abs(z2)+1.0/(abs(z2)*abs(z2)+1e-12));
        };
        complex<double> z2=(f2e(z2s[0])<f2e(z2s[1]))?z2s[0]:z2s[1];
        if (!isfinite(z2.real())||!isfinite(z2.imag())||abs(z2)<1e-5) continue;
        if (fabs(abs(z1)-1.0)<1e-4 && fabs(abs(z2)-1.0)<1e-4) continue;
        int c1=(abs(z1)>1.0)?1:0, c2=(abs(z2)>1.0)?1:0;
        out.push_back({c1, c2, c1?(1.0/z1):z1, c2?(1.0/z2):z2});
    }
    if (ia2_orig < 0.20 && e2 > 0.02) {
        double z2r = (1.0 - b2) / e2;
        double b1_0 = sqrt(max(1e-14, 1.0 - e1_orig*e1_orig));
        for (double sgn : {1.0, -1.0}) {
            complex<double> num = b1_0*complex<double>(Py, sgn*Qy), den = complex<double>(Px, sgn*Qx);
            complex<double> d1 = den - complex<double>(0,1)*num;
            if (abs(d1) < 1e-6) continue;
            complex<double> z1sq = (den + complex<double>(0,1)*num) / d1;
            if (abs(z1sq) < 1e-6 || abs(z1sq) > 1e6) continue;
            complex<double> z1 = sqrt(z1sq);
            for (double s1 : {1.0, -1.0}) {
                complex<double> zz = s1 * z1;
                int c1 = (abs(zz) > 1.0) ? 1 : 0;
                out.push_back({c1, 0, c1?(1.0/zz):zz, {z2r, 0.0}});
            }
        }
    }
    return out;
}

// Real-torus 2D interval injectivity root counter for near-circle / large-a2 regimes in B4-Med!
bool certify_real_torus_le12(const SysB4M& S, const Iv box[6]) {
    if (box[2].hi > 0.20 && box[0].hi > 0.08) return false;
    Iv ia2 = S.ia2.range(), e1 = S.e1.range(), b1 = S.b1.range(), e2 = S.e2.range(), b2 = S.b2.range();
    Iv Px = S.Px.range(), Py = S.Py.range(), Qx = S.Qx.range(), Qy = S.Qy.range();
    Iv e2sq = e2*e2, ia2_e1 = ia2*e1;
    auto eval_f = [&](const Iv& u, const Iv& v, Iv& f1, Iv& f2) {
        Iv cu = cos_iv(u), su = sin_iv(u), cv = cos_iv(v), sv = sin_iv(v);
        Iv A = -Px*su + b1*Py*cu, B = -Qx*su + b1*Qy*cu;
        f1 = (cv - e2)*A + b2*sv*B - ia2_e1*su*(Iv(1.0) - e1*cu);
        Iv cu_m = cu - e1, b1su = b1*su;
        f2 = e2sq*sv*cv - sv*(e2 + ia2*(cu_m*Px + b1su*Py)) + b2*cv*(ia2*(cu_m*Qx + b1su*Qy));
    };
    auto eval_j = [&](const Iv& u, const Iv& v, Iv& j11, Iv& j12, Iv& j21, Iv& j22) {
        Iv cu = cos_iv(u), su = sin_iv(u), cv = cos_iv(v), sv = sin_iv(v);
        Iv A = -Px*su + b1*Py*cu, B = -Qx*su + b1*Qy*cu;
        Iv dA = -Px*cu - b1*Py*su, dB = -Qx*cu - b1*Qy*su;
        j11 = (cv - e2)*dA + b2*sv*dB - ia2_e1*(cu - e1*(cu*cu - su*su));
        j12 = -sv*A + b2*cv*B;
        Iv cu_m = cu - e1, b1su = b1*su;
        j21 = ia2*(-sv*(-su*Px + b1*cu*Py) + b2*cv*(-su*Qx + b1*cu*Qy));
        j22 = e2sq*(cv*cv - sv*sv) - cv*(e2 + ia2*(cu_m*Px + b1su*Py)) - b2*sv*(ia2*(cu_m*Qx + b1su*Qy));
    };
    constexpr double TWO_PI_LO_V = 6.28318530717958623199592693708837032;
    constexpr double TWO_PI_HI_V = 6.28318530717958712017434663721360266;
    const Iv TWO_PI_IV(TWO_PI_LO_V, TWO_PI_HI_V);
    auto is_inj_j = [&](const Iv& j11, const Iv& j12, const Iv& j21, const Iv& j22, double thr = 0.99) -> bool {
        Iv det = j11*j22 - j12*j21;
        if (det.contains_zero()) return false;
        fesetround(FE_TONEAREST);
        double d0 = j11.mid()*j22.mid() - j12.mid()*j21.mid();
        if (!isfinite(d0) || fabs(d0) < 1e-18) { fesetround(FE_UPWARD); return false; }
        double y11 = j22.mid()/d0, y12 = -j12.mid()/d0, y21 = -j21.mid()/d0, y22 = j11.mid()/d0;
        fesetround(FE_UPWARD);
        Iv k11 = Iv(1.0) - (Iv(y11)*j11 + Iv(y12)*j21), k12 = -(Iv(y11)*j12 + Iv(y12)*j22);
        Iv k21 = -(Iv(y21)*j11 + Iv(y22)*j21), k22 = Iv(1.0) - (Iv(y21)*j12 + Iv(y22)*j22);
        return max(add_up(k11.abs_hi(), k12.abs_hi()), add_up(k21.abs_hi(), k22.abs_hi())) < thr;
    };
    auto is_inj_box = [&](const Iv& u, const Iv& v) -> bool {
        Iv j11, j12, j21, j22; eval_j(u, v, j11, j12, j21, j22);
        return is_inj_j(j11, j12, j21, j22);
    };
    struct Cell2 { Iv u, v; int d; };
    const double u0 = 0.1731, v0 = 0.2893;
    vector<Cell2> stk, hits;
    constexpr int G = 11;
    for (int i=0;i<G;++i) for (int j=0;j<G;++j) {
        double ul = add_dn(u0, mul_dn(TWO_PI_HI_V, (double)i/G));
        double uh = (i+1 == G) ? add_up(u0, TWO_PI_HI_V) : add_up(u0, mul_up(TWO_PI_HI_V, (double)(i+1)/G));
        double vl = add_dn(v0, mul_dn(TWO_PI_HI_V, (double)j/G));
        double vh = (j+1 == G) ? add_up(v0, TWO_PI_HI_V) : add_up(v0, mul_up(TWO_PI_HI_V, (double)(j+1)/G));
        stk.push_back({Iv(ul, uh), Iv(vl, vh), 0});
    }
    int vis = 0;
    while (!stk.empty()) {
        if (++vis > 5000 || (int)hits.size() > 160) return false;
        Cell2 c = stk.back(); stk.pop_back();
        Iv f1, f2; eval_f(c.u, c.v, f1, f2);
        if (!f1.contains_zero() || !f2.contains_zero()) continue;
        Iv j11, j12, j21, j22; eval_j(c.u, c.v, j11, j12, j21, j22);
        double um = c.u.mid(), vm = c.v.mid();
        Iv f1m, f2m; eval_f(Iv(um), Iv(vm), f1m, f2m);
        Iv du = c.u - Iv(um), dv = c.v - Iv(vm);
        Iv f1c = f1m + j11*du + j12*dv, f2c = f2m + j21*du + j22*dv;
        if (!f1c.contains_zero() || !f2c.contains_zero()) continue;
        Iv det = j11*j22 - j12*j21;
        if (!det.contains_zero()) {
            fesetround(FE_TONEAREST);
            double d0 = j11.mid()*j22.mid() - j12.mid()*j21.mid();
            bool dok = (isfinite(d0) && fabs(d0) >= 1e-18);
            double y11=0,y12=0,y21=0,y22=0;
            if (dok) { y11=j22.mid()/d0; y12=-j12.mid()/d0; y21=-j21.mid()/d0; y22=j11.mid()/d0; }
            fesetround(FE_UPWARD);
            if (dok) {
                Iv k11 = Iv(1.0) - (Iv(y11)*j11 + Iv(y12)*j21), k12 = -(Iv(y11)*j12 + Iv(y12)*j22);
                Iv k21 = -(Iv(y21)*j11 + Iv(y22)*j21), k22 = Iv(1.0) - (Iv(y21)*j12 + Iv(y22)*j22);
                // Rigorous Krawczyk non-existence test: any root (u*,v*) in c must have (u*-um, v*-vm) in (r1, r2) cap (du, dv)!
                Iv r1 = -(Iv(y11)*f1m + Iv(y12)*f2m) + k11*du + k12*dv;
                Iv r2 = -(Iv(y21)*f1m + Iv(y22)*f2m) + k21*du + k22*dv;
                if (r1.hi < du.lo || r1.lo > du.hi || r2.hi < dv.lo || r2.lo > dv.hi) continue;
                double nrm = max(add_up(k11.abs_hi(), k12.abs_hi()), add_up(k21.abs_hi(), k22.abs_hi()));
                if (c.u.width_up() <= 0.14 && c.v.width_up() <= 0.14 && nrm < 0.45) {
                    hits.push_back(c);
                    continue;
                }
            }
        }
        if (c.d >= 14) return false;
        Cell2 L = c, R = c; L.d = R.d = c.d + 1;
        if (c.u.width_up() >= c.v.width_up()) { double m=c.u.mid(); L.u={c.u.lo,m}; R.u={m,c.u.hi}; }
        else { double m=c.v.mid(); L.v={c.v.lo,m}; R.v={m,c.v.hi}; }
        stk.push_back(R); stk.push_back(L);
    }
    // Rigorous hull-injectivity merge (with exact outward 2*pi torus wrap-around!):
    bool merged = true;
    while (merged && (int)hits.size() > 12) {
        merged = false;
        for (size_t i = 0; i < hits.size() && !merged; ++i) {
            for (size_t j = i + 1; j < hits.size() && !merged; ++j) {
                for (int su = -1; su <= 1 && !merged; ++su) {
                    Iv bu = (su == 0) ? hits[j].u : (hits[j].u + Iv((double)su) * TWO_PI_IV);
                    Iv hu(min(hits[i].u.lo, bu.lo), max(hits[i].u.hi, bu.hi));
                    if (hu.width_up() > 0.9) continue;
                    for (int sv = -1; sv <= 1 && !merged; ++sv) {
                        Iv bv = (sv == 0) ? hits[j].v : (hits[j].v + Iv((double)sv) * TWO_PI_IV);
                        Iv hv(min(hits[i].v.lo, bv.lo), max(hits[i].v.hi, bv.hi));
                        if (hv.width_up() > 0.9) continue;
                        if (is_inj_box(hu, hv)) {
                            hits[i].u = hu; hits[i].v = hv;
                            hits.erase(hits.begin() + j);
                            merged = true;
                        }
                    }
                }
            }
        }
    }
    return (int)hits.size() <= 12;
}

struct Node { Iv box[6]; int depth; int nhint; Hint hints[6]; };
void self_test_rounding() {
    fesetround(FE_UPWARD);
    double up = add_up(1.0, 1e-17), dn = add_dn(1.0, 1e-17);
    if (!(up > 1.0 && dn == 1.0)) { cerr << "FATAL: scalar FE_UPWARD failed!\n"; exit(99); }
    alignas(32) double va[4]={1,1,1,1}, vb[4]={1e-17,1e-17,1e-17,1e-17}, vu[4], vd[4];
    _mm256_store_pd(vu, vadd_up(_mm256_load_pd(va), _mm256_load_pd(vb)));
    _mm256_store_pd(vd, vadd_dn(_mm256_load_pd(va), _mm256_load_pd(vb)));
    for(int i=0;i<4;++i) if (!(vu[i] > 1.0 && vd[i] == 1.0)) { cerr << "FATAL: AVX2 FE_UPWARD failed!\n"; exit(99); }
    fesetround(FE_TONEAREST);
}

struct ExclCfg { double eta_B, coinc_eps; };
inline bool box_excluded(const Iv box[6], const ExclCfg& ex) {
    Iv e2 = sin_iv(box[2]);
    if (e2.hi < box[1].lo) return true;
    if (ex.eta_B > 0.0) {
        double cos_eta_up = cos_iv(Iv(ex.eta_B)).hi;
        if (box[1].hi <= ex.eta_B && e2.hi <= ex.eta_B && box[4].lo >= cos_eta_up) return true;
    }
    if (ex.coinc_eps > 0.0 && box[0].lo > 0.5 && box[1].lo >= 0.045 && e2.lo >= 0.045) {
        // Exact Theorem B3 tube (#484) covering BOTH p2<=p1 and p2>=p1 (even if box straddles p1=p2!):
        Iv b2 = cos_iv(box[2]);
        Iv b2sq = b2 * b2;
        Iv b1sq = Iv(1.0) - box[1]*box[1];
        Iv den1 = box[0] * b1sq;
        if (den1.lo > 0.0 && b2sq.lo > 0.0) {
            Iv inv_den1(-div_up(-1.0, den1.hi), div_up(1.0, den1.lo));
            Iv inv_b2sq(-div_up(-1.0, b2sq.hi), div_up(1.0, b2sq.lo));
            Iv d2_a = b2sq * inv_den1;  // p2 / p1
            Iv d2_b = den1 * inv_b2sq;  // p1 / p2
            double d2_min_lo = min(min(d2_a.lo, d2_b.lo), 1.0);
            double d_min_lo = (d2_min_lo > 0.0) ? sqrt_dn_upmode(d2_min_lo) : 0.0;
            // On p2 <= p1 branch: d2 in [min(d2_a.lo, 1.0), 1.0], mu = (1-e2)/d2
            double da_lo = max(1e-6, min(d2_a.lo, 1.0));
            Iv inv_da(1.0, div_up(1.0, da_lo));
            Iv diff_mu_a = (Iv(1.0) - e2)*inv_da - (Iv(1.0) - box[1]);
            // On p2 >= p1 branch: d2_sw in [min(d2_b.lo, 1.0), 1.0], mu_sw = (1-e1)/d2_sw
            double db_lo = max(1e-6, min(d2_b.lo, 1.0));
            Iv inv_db(1.0, div_up(1.0, db_lo));
            Iv diff_mu_b = (Iv(1.0) - box[1])*inv_db - (Iv(1.0) - e2);
            double bxy_hi = sqrt_up(max(0.0, mul_up(2.0, sub_up(1.0, box[4].lo))));
            Iv sa = sin_iv(box[3]), ca = cos_iv(box[3]);
            if (sub_up(1.0, d_min_lo) <= ex.coinc_eps &&
                diff_mu_a.abs_hi() <= ex.coinc_eps && diff_mu_b.abs_hi() <= ex.coinc_eps &&
                bxy_hi <= ex.coinc_eps && sa.abs_hi() <= ex.coinc_eps && ca.lo > 0.0) return true;
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 8) {
        cerr << "Usage: " << argv[0] << " ia2_lo ia2_hi e1_lo e1_hi th2_lo th2_hi max_depth [eta_B=0.08] [coinc_eps=0.01]\n";
        return 2;
    }
    init_tables(); self_test_rounding();
    constexpr double TWO_PI_HI_V = 6.28318530717958712017434663721360266;
    Iv root[6] = {
        {atof(argv[1]), atof(argv[2])}, {atof(argv[3]), atof(argv[4])}, {atof(argv[5]), atof(argv[6])},
        {0.0, PI_HI}, {0.0, 1.0}, {0.0, TWO_PI_HI_V}
    };
    int max_depth = atoi(argv[7]);
    ExclCfg ex{ (argc > 8) ? atof(argv[8]) : 0.08, (argc > 9) ? atof(argv[9]) : 0.01 };

    int n0 = max(1, (int)ceil((root[0].hi - root[0].lo) / 0.35));
    int n1 = max(1, (int)ceil((root[1].hi - root[1].lo) / 0.04));
    int n2 = max(1, (int)ceil((root[2].hi - root[2].lo) / 0.25));
    int n3 = max(1, (int)ceil((root[3].hi - root[3].lo) / 0.45));
    int n4 = max(1, (int)ceil((root[4].hi - root[4].lo) / 0.25));
    int n5 = max(1, (int)ceil((root[5].hi - root[5].lo) / 0.55));
    auto gp = [](double lo, double hi, int n){ vector<double> v(n+1); v[0]=lo; v[n]=hi; for(int i=1;i<n;++i) v[i]=lo+(hi-lo)*((double)i/n); return v; };
    auto g0=gp(root[0].lo,root[0].hi,n0), g1=gp(root[1].lo,root[1].hi,n1), g2=gp(root[2].lo,root[2].hi,n2);
    auto g3=gp(root[3].lo,root[3].hi,n3), g4=gp(root[4].lo,root[4].hi,n4), g5=gp(root[5].lo,root[5].hi,n5);

    vector<Node> init_nodes;
    for(int i0=0;i0<n0;++i0) for(int i1=0;i1<n1;++i1) for(int i2=0;i2<n2;++i2)
    for(int i3=0;i3<n3;++i3) for(int i4=0;i4<n4;++i4) for(int i5=0;i5<n5;++i5) {
        Node nd; nd.depth=0; nd.nhint=0;
        nd.box[0]={g0[i0],g0[i0+1]}; nd.box[1]={g1[i1],g1[i1+1]}; nd.box[2]={g2[i2],g2[i2+1]};
        nd.box[3]={g3[i3],g3[i3+1]}; nd.box[4]={g4[i4],g4[i4+1]}; nd.box[5]={g5[i5],g5[i5+1]};
        init_nodes.push_back(nd);
    }
    while (init_nodes.size() < 36) {
        vector<Node> nxt; nxt.reserve(init_nodes.size()*2);
        for (auto& nd : init_nodes) {
            int dm=0; double mw=-1; for(int k=0;k<6;++k){ double w=nd.box[k].hi-nd.box[k].lo; if(w>mw){mw=w;dm=k;} }
            double md=0.5*(nd.box[dm].lo+nd.box[dm].hi);
            Node L=nd, R=nd; L.box[dm]={nd.box[dm].lo,md}; R.box[dm]={md,nd.box[dm].hi};
            nxt.push_back(L); nxt.push_back(R);
        }
        init_nodes.swap(nxt);
    }

    atomic<long long> cert_8a{0}, excl_cnt{0}, visit_cnt{0}, fail_cnt{0}, init_done{0};
    atomic<int> max_d{0};
    auto t0 = chrono::steady_clock::now();

    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        vector<Node> stk;
        #pragma omp for schedule(dynamic, 4)
        for (int idx=0; idx<(int)init_nodes.size(); ++idx) {
            stk.clear(); stk.push_back(init_nodes[idx]);
            while (!stk.empty()) {
                if (fail_cnt.load(memory_order_relaxed) >= 5) break;
                Node nd = stk.back(); stk.pop_back();
                long long vc = visit_cnt.fetch_add(1, memory_order_relaxed) + 1;
                if ((vc & 0xFFFF) == 0) {
                    double el = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
                    #pragma omp critical
                    cerr << "  [prog] init=" << init_done.load() << "/" << init_nodes.size()
                         << " vis=" << vc << " cert=" << cert_8a.load() << " maxd=" << max_d.load()
                         << " t=" << setprecision(1) << fixed << el << "s\n" << flush;
                }
                if (box_excluded(nd.box, ex)) { excl_cnt.fetch_add(1, memory_order_relaxed); continue; }

                SysB4M S = build_sys_b4m(nd.box);
                vector<tuple<int,int,CTM4,CTM4>> ok;
                vector<pair<double, array<double,6>>> evals, fail_evals;
                vector<Hint> updated_hints;

                double bw_sens[6]{}; double bw_score = 1e9;
                int n_bw = certify_b4m_blowup(S, nd.box, ok, bw_sens, bw_score);
                if (n_bw >= 2) {
                    cert_8a.fetch_add(1, memory_order_relaxed);
                    int cur=max_d.load(); while(nd.depth>cur && !max_d.compare_exchange_weak(cur, nd.depth)) {}
                    continue;
                }
                if (bw_score < 1e8) { array<double,6> bsa; for(int k=0;k<6;++k) bsa[k]=bw_sens[k]; fail_evals.push_back({bw_score, bsa}); }

                auto try_list = [&](const Hint* arr, int n, int stop_at) {
                    for (int r=0; r<n; ++r) {
                        Hint h = arr[r]; CTM4 X, Y;
                        RootEval ev = tm4_banach_b4m(S, h.c1, h.c2, h.x0, h.y0, X, Y);
                        bool mdup = false;
                        for (auto& u : updated_hints) {
                            complex<double> ux = (u.c1==h.c1)?u.x0:(abs(u.x0)>1e-8?1.0/u.x0:1e9);
                            complex<double> uy = (u.c2==h.c2)?u.y0:(abs(u.y0)>1e-8?1.0/u.y0:1e9);
                            complex<double> uxc = (abs(ux)>1e-8)?(1.0/conj(ux)):1e9;
                            complex<double> uyc = (abs(uy)>1e-8)?(1.0/conj(uy)):1e9;
                            if ((abs(ux-h.x0)<1e-3 && abs(uy-h.y0)<1e-3) || (abs(uxc-h.x0)<1e-3 && abs(uyc-h.y0)<1e-3)) { mdup=true; break; }
                        }
                        if (mdup) continue;
                        array<double,6> sa; for(int k=0;k<6;++k) sa[k]=ev.sens[k];
                        evals.push_back({ev.score, sa}); updated_hints.push_back(h);
                        if (!ev.ok) { fail_evals.push_back({ev.score, sa}); continue; }
                        bool dup = false;
                        for (auto& [gc1,gc2,gX,gY] : ok) {
                            CTM4 gXc(gX.re, -gX.im), gYc(gY.re, -gY.im);
                            auto eq_same = [](int ca, const CTM4& A, int cb, const CTM4& B){ return (ca==cb)?!(A-B).nonzero():!(A*B-CTM4(1.0)).nonzero(); };
                            auto eq_conj = [](int ca, const CTM4& A, int cb, const CTM4& Bc){ return (ca==cb)?!(A*Bc-CTM4(1.0)).nonzero():!(A-Bc).nonzero(); };
                            if ((eq_same(h.c1,X,gc1,gX) && eq_same(h.c2,Y,gc2,gY)) || (eq_conj(h.c1,X,gc1,gXc) && eq_conj(h.c2,Y,gc2,gYc))) { dup=true; break; }
                        }
                        if (!dup) {
                            ok.push_back({h.c1, h.c2, X, Y});
                            if ((int)ok.size() >= stop_at) return true;
                        }
                    }
                    return false;
                };

                bool done8a = false;
                if (nd.nhint >= 1) done8a = try_list(nd.hints, nd.nhint, 2);
                if (!done8a && (nd.nhint < 2 || nd.depth % 3 == 2 || nd.depth == max_depth || fail_evals.empty())) {
                    fesetround(FE_TONEAREST);
                    auto cands = find_b4m_roots(nd.box[0].mid(), nd.box[1].mid(), nd.box[2].mid(), nd.box[3].mid(), nd.box[4].mid(), nd.box[5].mid());
                    fesetround(FE_UPWARD);
                    ok.clear(); evals.clear(); fail_evals.clear(); updated_hints.clear();
                    if (bw_score < 1e8) { array<double,6> bsa; for(int k=0;k<6;++k) bsa[k]=bw_sens[k]; fail_evals.push_back({bw_score, bsa}); }
                    if (!cands.empty()) done8a = try_list(cands.data(), (int)cands.size(), 2);
                }
                if (!done8a && (int)ok.size() == 1 && n_bw >= 1) {
                    double dum_s[6]{}; double dum_sc = 1e9;
                    if (certify_b4m_blowup(S, nd.box, ok, dum_s, dum_sc) >= 1) done8a = true;
                }
                if (!done8a && (nd.box[2].hi <= 0.20 || nd.box[0].hi <= 0.08) && nd.depth >= 2) {
                    if (certify_real_torus_le12(S, nd.box)) done8a = true;
                }
                if (done8a) {
                    cert_8a.fetch_add(1, memory_order_relaxed);
                    int cur=max_d.load(); while(nd.depth>cur && !max_d.compare_exchange_weak(cur, nd.depth)) {}
                    continue;
                }
                if (nd.depth >= max_depth) {
                    if (fail_cnt.fetch_add(1, memory_order_relaxed) < 5) {
                        #pragma omp critical
                        { cerr << "[FAIL d=" << nd.depth << "] box:"; for(int k=0;k<6;++k) cerr << " [" << setprecision(8) << nd.box[k].lo << "," << nd.box[k].hi << "]"; cerr << "\n"; }
                    }
                    continue;
                }
                vector<int> ord(evals.size()); for(int r=0;r<(int)ord.size();++r) ord[r]=r;
                sort(ord.begin(), ord.end(), [&](int a, int b){ return evals[a].first < evals[b].first; });
                sort(fail_evals.begin(), fail_evals.end(), [](auto& a, auto& b){ return a.first < b.first; });
                double sens_pick[6]{};
                int need_idx = max(0, (2 - (int)ok.size()) - 1);
                if ((int)fail_evals.size() > need_idx) for(int k=0;k<6;++k) sens_pick[k]=fail_evals[need_idx].second[k];
                else if (!fail_evals.empty()) for(int k=0;k<6;++k) sens_pick[k]=fail_evals[0].second[k];
                static constexpr double AX_SC[6] = {0.35, 0.04, 0.25, 0.45, 0.25, 0.55};
                int dim=0, k_wide=0; double best_s=-1.0, max_wn=-1.0;
                double wn[6];
                for(int k=0;k<6;++k) {
                    wn[k] = nd.box[k].width_up() / AX_SC[k];
                    if (wn[k] > max_wn) { max_wn = wn[k]; k_wide = k; }
                    double s = sens_pick[k] > 1e-9 ? sens_pick[k] : wn[k];
                    if (s > best_s) { best_s = s; dim = k; }
                }
                if (max_wn > 16.0 * wn[dim]) dim = k_wide;
                double mid = nd.box[dim].mid();
                Node cL=nd, cR=nd;
                cL.box[dim]=Iv(nd.box[dim].lo, mid); cL.depth=nd.depth+1;
                cR.box[dim]=Iv(mid, nd.box[dim].hi); cR.depth=nd.depth+1;
                int nh=min((int)ord.size(), 6); cL.nhint=cR.nhint=nh;
                for(int r=0;r<nh;++r) cL.hints[r]=cR.hints[r]=updated_hints[ord[r]];
                stk.push_back(cR); stk.push_back(cL);
            }
            init_done.fetch_add(1, memory_order_relaxed);
        }
        fesetround(FE_TONEAREST);
    }
    double secs = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    cout << "[B4_MED] ia2=[" << root[0].lo << "," << root[0].hi << "] e1=[" << root[1].lo << "," << root[1].hi
         << "] th2=[" << root[2].lo << "," << root[2].hi << "] CERT_8A=" << cert_8a.load()
         << " EXCL=" << excl_cnt.load() << " VISIT=" << visit_cnt.load() << " FAIL=" << fail_cnt.load()
         << " MAXD=" << max_d.load() << " TIME=" << setprecision(2) << secs << "s\n" << flush;
    return (fail_cnt.load() == 0) ? 0 : 1;
}
