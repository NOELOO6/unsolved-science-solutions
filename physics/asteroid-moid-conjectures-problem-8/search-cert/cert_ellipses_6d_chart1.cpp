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
alignas(32) static uint64_t QDIAG_M[24], FEVEN_M[128];
static int CIDX[6][6][6], C_I[56], C_J[56], C_K[56], C_OF_KM[6][21];
static int FIDX[6][6][6][6], F_OF_KN[6][56], F_OF_MM[21][21];

void init_tables() {
    int m = 0;
    for (int i=0;i<6;++i) for (int j=i;j<6;++j) { QIDX[i][j]=QIDX[j][i]=m; QDIAG[m]=(i==j); QDIAG_M[m]=(i==j)?~0ULL:0ULL; Q_I[m]=i; Q_J[m]=j; ++m; }
    for (int k=21;k<24;++k) QDIAG_M[k]=0ULL;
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
        FEVEN[f]=ev; FEVEN_M[f]=ev?~0ULL:0ULL; ++f;
    }
    FEVEN[126]=FEVEN[127]=false; FEVEN_M[126]=FEVEN_M[127]=0ULL;
    for (int k=0;k<6;++k) for (int n=0;n<56;++n) F_OF_KN[k][n] = FIDX[k][C_I[n]][C_J[n]][C_K[n]];
    for (int m1=0;m1<21;++m1) for (int m2=0;m2<21;++m2) F_OF_MM[m1][m2] = FIDX[Q_I[m1]][Q_J[m1]][Q_I[m2]][Q_J[m2]];
}

static inline __m256d vabs_pd(__m256d v) {
    return _mm256_and_pd(v, _mm256_castsi256_pd(_mm256_set1_epi64x(0x7fffffffffffffffLL)));
}
static inline double vhsum_abs_up(__m256d v) {
    alignas(32) double tmp[4]; _mm256_store_pd(tmp, vabs_pd(v));
    return add_up(add_up(tmp[0], tmp[1]), add_up(tmp[2], tmp[3]));
}
static inline __m256d vsqrt_up(__m256d a) { asm("" : "+x"(a)); __m256d r = _mm256_sqrt_pd(a); asm("" : "+x"(r)); return r; }

static inline Iv avx_even_range(const double* ptr, const uint64_t* mask_u64, int len) {
    __m256d vhi = _mm256_setzero_pd(), vneg_lo = _mm256_setzero_pd();
    __m256d z = _mm256_setzero_pd(), sgn = _mm256_set1_pd(-0.0);
    for (int i = 0; i < len; i += 4) {
        __m256d v = _mm256_load_pd(ptr + i);
        __m256d m = _mm256_castsi256_pd(_mm256_load_si256((const __m256i*)(mask_u64 + i)));
        __m256d av = vabs_pd(v);
        __m256d ev_hi = _mm256_max_pd(v, z);
        __m256d ev_nlo = _mm256_max_pd(_mm256_xor_pd(v, sgn), z);
        vhi = vadd_up(vhi, _mm256_blendv_pd(av, ev_hi, m));
        vneg_lo = vadd_up(vneg_lo, _mm256_blendv_pd(av, ev_nlo, m));
    }
    return {-vhsum_up(vneg_lo), vhsum_up(vhi)};
}

struct alignas(32) TM4 {
    double c, g[6], _pad0;
    alignas(32) double q[24];
    alignas(32) double t[56];
    alignas(32) double f[128];
    Iv rem;
    constexpr TM4() : c(0), g{}, _pad0(0), q{}, t{}, f{}, rem(0) {}
    constexpr TM4(double v) : c(v), g{}, _pad0(0), q{}, t{}, f{}, rem(0) {}
    inline double lin_rad_up()  const { double s=0; for(int k=0;k<6;++k) s=add_up(s, fabs(g[k])); return s; }
    inline double quad_abs_up() const {
        __m256d acc=_mm256_setzero_pd();
        for(int m=0;m<24;m+=4) acc = vadd_up(acc, vabs_pd(_mm256_load_pd(q+m)));
        return vhsum_up(acc);
    }
    inline double cub_abs_up()  const {
        __m256d acc=_mm256_setzero_pd();
        for(int n=0;n<56;n+=4) acc = vadd_up(acc, vabs_pd(_mm256_load_pd(t+n)));
        return vhsum_up(acc);
    }
    inline double qrt_abs_up()  const {
        __m256d acc=_mm256_setzero_pd();
        for(int p=0;p<128;p+=4) acc = vadd_up(acc, vabs_pd(_mm256_load_pd(f+p)));
        return vhsum_up(acc);
    }
    inline Iv qrt_even_range() const { return avx_even_range(f, FEVEN_M, 128); }
    inline Iv even_range() const { return avx_even_range(q, QDIAG_M, 24) + avx_even_range(f, FEVEN_M, 128); }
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
    inline double lin_rad_up()  const { double s=0; for(int k=0;k<6;++k) s=add_up(s, fabs(g[k])); return s; }
    inline double quad_abs_up() const {
        __m256d acc=_mm256_setzero_pd();
        for(int m=0;m<24;m+=4) acc = vadd_up(acc, vabs_pd(_mm256_load_pd(q+m)));
        return vhsum_up(acc);
    }
    inline double cub_abs_up()  const {
        __m256d acc=_mm256_setzero_pd();
        for(int n=0;n<56;n+=4) acc = vadd_up(acc, vabs_pd(_mm256_load_pd(t+n)));
        return vhsum_up(acc);
    }
    inline Iv quad_range() const { return avx_even_range(q, QDIAG_M, 24); }
    inline Iv range() const { double r=add_up(lin_rad_up(), cub_abs_up()); return Iv(c)+Iv(-r,r)+quad_range()+rem; }
    inline double abs_hi() const { return range().abs_hi(); }
};

struct alignas(32) TM2 {
    double c, g[6], _pad0;
    alignas(32) double q[24];
    Iv rem;
    constexpr TM2() : c(0), g{}, _pad0(0), q{}, rem(0) {}
    constexpr TM2(double v) : c(v), g{}, _pad0(0), q{}, rem(0) {}
    inline double lin_rad_up()  const { double s=0; for(int k=0;k<6;++k) s=add_up(s,fabs(g[k])); return s; }
    inline double quad_abs_up() const {
        __m256d acc=_mm256_setzero_pd();
        for(int m=0;m<24;m+=4) acc = vadd_up(acc, vabs_pd(_mm256_load_pd(q+m)));
        return vhsum_up(acc);
    }
    inline Iv quad_range() const { return avx_even_range(q, QDIAG_M, 24); }
    inline Iv range() const { double r=lin_rad_up(); return Iv(c)+Iv(-r,r)+quad_range()+rem; }
    inline double abs_hi() const { return range().abs_hi(); }
};

inline TM3 trunc_tm3(const TM4& a) {
    TM3 r; r.c=a.c; for(int k=0;k<6;++k) r.g[k]=a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_load_pd(a.q+m));
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_load_pd(a.t+n));
    r.rem = a.rem + a.qrt_even_range(); return r;
}
inline TM2 trunc_tm2_from_tm3(const TM3& a) {
    TM2 r; r.c=a.c; for(int k=0;k<6;++k) r.g[k]=a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_load_pd(a.q+m));
    double tr=a.cub_abs_up(); r.rem=a.rem+Iv(-tr,tr); return r;
}
inline TM2 trunc_tm2(const TM4& a) {
    TM2 r; r.c=a.c; for(int k=0;k<6;++k) r.g[k]=a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_load_pd(a.q+m));
    double tr=a.cub_abs_up();
    r.rem = a.rem + Iv(-tr, tr) + a.qrt_even_range(); return r;
}
inline TM3 tm2_to_tm3(const TM2& a) {
    TM3 r; r.c=a.c; for(int k=0;k<6;++k) r.g[k]=a.g[k];
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_load_pd(a.q+m));
    r.rem = a.rem; return r;
}

// ============================================================================
// Higham/Rump Single-Pass IEEE-754 Rigorous TM4/TM3/TM2 Arithmetic (FE_UPWARD)
// Strictly guarded against overflow/NaN -> Iv(-HUGE_VAL, HUGE_VAL).
// ============================================================================
static constexpr double U_DIR    = 2.5e-16;   // > 2^-52 / (1 - 2^-52)
static constexpr double GAMMA_16 = 1.0e-14;   // > 16 * 2^-52 / (1 - 16*2^-52) = 3.56e-15
static constexpr double ETA_SUB  = 1.0e-300;  // >> 16384 * 2^-1074

inline TM4 operator+(const TM4& a, const TM4& b) {
    TM4 r; r.c = a.c + b.c; double es = fabs(r.c);
    for (int k=0;k<6;++k){ r.g[k] = a.g[k] + b.g[k]; es = add_up(es, fabs(r.g[k])); }
    __m256d vs = _mm256_setzero_pd();
    for (int m=0;m<24;m+=4){ __m256d vr=_mm256_add_pd(_mm256_load_pd(a.q+m), _mm256_load_pd(b.q+m)); _mm256_store_pd(r.q+m, vr); vs=_mm256_add_pd(vs, vabs_pd(vr)); }
    for (int n=0;n<56;n+=4){ __m256d vr=_mm256_add_pd(_mm256_load_pd(a.t+n), _mm256_load_pd(b.t+n)); _mm256_store_pd(r.t+n, vr); vs=_mm256_add_pd(vs, vabs_pd(vr)); }
    for (int p=0;p<128;p+=4){ __m256d vr=_mm256_add_pd(_mm256_load_pd(a.f+p), _mm256_load_pd(b.f+p)); _mm256_store_pd(r.f+p, vr); vs=_mm256_add_pd(vs, vabs_pd(vr)); }
    es = add_up(es, vhsum_abs_up(vs));
    double err = add_up(mul_up(U_DIR, es), ETA_SUB);
    if (!(err < 1e100)) { TM4 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    r.rem = a.rem + b.rem + Iv(-err, err); return r;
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
    TM4 r; r.c = s * a.c; double es = fabs(r.c);
    for(int k=0;k<6;++k){ r.g[k] = s * a.g[k]; es = add_up(es, fabs(r.g[k])); }
    __m256d vsc=_mm256_set1_pd(s), vs=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vr=_mm256_mul_pd(vsc, _mm256_load_pd(a.q+m)); _mm256_store_pd(r.q+m, vr); vs=_mm256_add_pd(vs, vabs_pd(vr)); }
    for(int n=0;n<56;n+=4){ __m256d vr=_mm256_mul_pd(vsc, _mm256_load_pd(a.t+n)); _mm256_store_pd(r.t+n, vr); vs=_mm256_add_pd(vs, vabs_pd(vr)); }
    for(int p=0;p<128;p+=4){ __m256d vr=_mm256_mul_pd(vsc, _mm256_load_pd(a.f+p)); _mm256_store_pd(r.f+p, vr); vs=_mm256_add_pd(vs, vabs_pd(vr)); }
    es = add_up(es, vhsum_abs_up(vs));
    double err = add_up(mul_up(U_DIR, es), ETA_SUB);
    if (!(err < 1e100)) { TM4 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    r.rem = Iv(s)*a.rem + Iv(-err, err); return r;
}
inline void fmadd_tm4(TM4& dst, double s, const TM4& src) {
    if (s == 0.0) return;
    double pc = s * src.c; dst.c = dst.c + pc; double es = add_up(fabs(pc), fabs(dst.c));
    for(int k=0;k<6;++k){ double pk = s * src.g[k]; dst.g[k] = dst.g[k] + pk; es = add_up(es, add_up(fabs(pk), fabs(dst.g[k]))); }
    __m256d vsc=_mm256_set1_pd(s), vs=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vp=_mm256_mul_pd(vsc,_mm256_load_pd(src.q+m)); __m256d vr=_mm256_add_pd(_mm256_load_pd(dst.q+m),vp); _mm256_store_pd(dst.q+m,vr); vs=_mm256_add_pd(vs,_mm256_add_pd(vabs_pd(vp),vabs_pd(vr))); }
    for(int n=0;n<56;n+=4){ __m256d vp=_mm256_mul_pd(vsc,_mm256_load_pd(src.t+n)); __m256d vr=_mm256_add_pd(_mm256_load_pd(dst.t+n),vp); _mm256_store_pd(dst.t+n,vr); vs=_mm256_add_pd(vs,_mm256_add_pd(vabs_pd(vp),vabs_pd(vr))); }
    for(int p=0;p<128;p+=4){ __m256d vp=_mm256_mul_pd(vsc,_mm256_load_pd(src.f+p)); __m256d vr=_mm256_add_pd(_mm256_load_pd(dst.f+p),vp); _mm256_store_pd(dst.f+p,vr); vs=_mm256_add_pd(vs,_mm256_add_pd(vabs_pd(vp),vabs_pd(vr))); }
    es = add_up(es, vhsum_abs_up(vs));
    double err = add_up(mul_up(U_DIR, es), ETA_SUB);
    if (!(err < 1e100)) { dst = TM4(0.0); dst.rem = Iv(-HUGE_VAL, HUGE_VAL); return; }
    dst.rem = dst.rem + Iv(s)*src.rem + Iv(-err, err);
}
inline void fmadd_tm3_from_tm4(TM3& dst, double s, const TM4& src) {
    if (s == 0.0) return;
    double pc = s * src.c; dst.c = dst.c + pc; double es = add_up(fabs(pc), fabs(dst.c));
    for(int k=0;k<6;++k){ double pk = s * src.g[k]; dst.g[k] = dst.g[k] + pk; es = add_up(es, add_up(fabs(pk), fabs(dst.g[k]))); }
    __m256d vsc=_mm256_set1_pd(s), vs=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vp=_mm256_mul_pd(vsc,_mm256_load_pd(src.q+m)); __m256d vr=_mm256_add_pd(_mm256_load_pd(dst.q+m),vp); _mm256_store_pd(dst.q+m,vr); vs=_mm256_add_pd(vs,_mm256_add_pd(vabs_pd(vp),vabs_pd(vr))); }
    for(int n=0;n<56;n+=4){ __m256d vp=_mm256_mul_pd(vsc,_mm256_load_pd(src.t+n)); __m256d vr=_mm256_add_pd(_mm256_load_pd(dst.t+n),vp); _mm256_store_pd(dst.t+n,vr); vs=_mm256_add_pd(vs,_mm256_add_pd(vabs_pd(vp),vabs_pd(vr))); }
    es = add_up(es, vhsum_abs_up(vs));
    double err = add_up(mul_up(U_DIR, es), ETA_SUB);
    if (!(err < 1e100)) { dst = TM3(0.0); dst.rem = Iv(-HUGE_VAL, HUGE_VAL); return; }
    dst.rem = dst.rem + Iv(s)*(src.rem + src.qrt_even_range()) + Iv(-err, err);
}
inline void fmadd_tm2_from_tm4(TM2& dst, double s, const TM4& src) {
    if (s == 0.0) return;
    double pc = s * src.c; dst.c = dst.c + pc; double es = add_up(fabs(pc), fabs(dst.c));
    for(int k=0;k<6;++k){ double pk = s * src.g[k]; dst.g[k] = dst.g[k] + pk; es = add_up(es, add_up(fabs(pk), fabs(dst.g[k]))); }
    __m256d vsc=_mm256_set1_pd(s), vs=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vp=_mm256_mul_pd(vsc,_mm256_load_pd(src.q+m)); __m256d vr=_mm256_add_pd(_mm256_load_pd(dst.q+m),vp); _mm256_store_pd(dst.q+m,vr); vs=_mm256_add_pd(vs,_mm256_add_pd(vabs_pd(vp),vabs_pd(vr))); }
    es = add_up(es, vhsum_abs_up(vs));
    double err = add_up(mul_up(U_DIR, es), ETA_SUB);
    if (!(err < 1e100)) { dst = TM2(0.0); dst.rem = Iv(-HUGE_VAL, HUGE_VAL); return; }
    double cr = src.cub_abs_up();
    dst.rem = dst.rem + Iv(s)*(src.rem + Iv(-cr,cr) + src.qrt_even_range()) + Iv(-err, err);
}

inline TM3 operator+(const TM3& a, const TM3& b) {
    TM3 r; r.c = a.c + b.c; double es = fabs(r.c);
    for(int k=0;k<6;++k){ r.g[k] = a.g[k] + b.g[k]; es = add_up(es, fabs(r.g[k])); }
    __m256d vs=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vr=_mm256_add_pd(_mm256_load_pd(a.q+m),_mm256_load_pd(b.q+m)); _mm256_store_pd(r.q+m,vr); vs=_mm256_add_pd(vs,vabs_pd(vr)); }
    for(int n=0;n<56;n+=4){ __m256d vr=_mm256_add_pd(_mm256_load_pd(a.t+n),_mm256_load_pd(b.t+n)); _mm256_store_pd(r.t+n,vr); vs=_mm256_add_pd(vs,vabs_pd(vr)); }
    es = add_up(es, vhsum_abs_up(vs));
    double err = add_up(mul_up(U_DIR, es), ETA_SUB);
    if (!(err < 1e100)) { TM3 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    r.rem = a.rem + b.rem + Iv(-err, err); return r;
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
    TM3 r; r.c = s*a.c; double es = fabs(r.c);
    for(int k=0;k<6;++k){ r.g[k]=s*a.g[k]; es=add_up(es,fabs(r.g[k])); }
    __m256d vsc=_mm256_set1_pd(s), vs=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vr=_mm256_mul_pd(vsc,_mm256_load_pd(a.q+m)); _mm256_store_pd(r.q+m,vr); vs=_mm256_add_pd(vs,vabs_pd(vr)); }
    for(int n=0;n<56;n+=4){ __m256d vr=_mm256_mul_pd(vsc,_mm256_load_pd(a.t+n)); _mm256_store_pd(r.t+n,vr); vs=_mm256_add_pd(vs,vabs_pd(vr)); }
    es = add_up(es, vhsum_abs_up(vs));
    double err = add_up(mul_up(U_DIR, es), ETA_SUB);
    if (!(err < 1e100)) { TM3 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    r.rem = Iv(s)*a.rem + Iv(-err, err); return r;
}
inline TM3 operator*(const TM3& a, const TM3& b){
    TM3 r; r.c = a.c*b.c;
    for(int k=0;k<6;++k) r.g[k] = a.c*b.g[k] + b.c*a.g[k];
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; r.q[m] = a.c*b.q[m] + b.c*a.q[m] + a.g[i]*b.g[i];
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; r.q[mj] = a.c*b.q[mj] + b.c*a.q[mj] + a.g[i]*b.g[j] + a.g[j]*b.g[i]; }
    }
    __m256d vac=_mm256_set1_pd(a.c), vbc=_mm256_set1_pd(b.c);
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_add_pd(_mm256_mul_pd(vac,_mm256_load_pd(b.t+n)), _mm256_mul_pd(vbc,_mm256_load_pd(a.t+n))));
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; if(ag==0&&bg==0)continue; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; r.t[n] += ag*b.q[m] + bg*a.q[m]; } }
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up();
    double an = add_up(add_up(fabs(a.c), al), add_up(aq, at)), bn = add_up(add_up(fabs(b.c), bl), add_up(bq, bt));
    double fpe = add_up(mul_up(GAMMA_16, mul_up(an, bn)), ETA_SUB);
    if (!(fpe < 1e100)) { TM3 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    double tail=add_up(add_up(add_up(mul_up(al,bt),mul_up(bl,at)),mul_up(aq,bq)), add_up(add_up(mul_up(aq,bt),mul_up(bq,at)),mul_up(at,bt)));
    double tr = add_up(fpe, tail);
    Iv ap=Iv(a.c)+Iv(-add_up(al,at),add_up(al,at))+a.quad_range(), bp=Iv(b.c)+Iv(-add_up(bl,bt),add_up(bl,bt))+b.quad_range();
    r.rem=Iv(-tr,tr)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}

inline TM2 operator+(const TM2& a, const TM2& b){
    TM2 r; r.c = a.c+b.c; double es=fabs(r.c);
    for(int k=0;k<6;++k){ r.g[k]=a.g[k]+b.g[k]; es=add_up(es,fabs(r.g[k])); }
    __m256d vs=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vr=_mm256_add_pd(_mm256_load_pd(a.q+m),_mm256_load_pd(b.q+m)); _mm256_store_pd(r.q+m,vr); vs=_mm256_add_pd(vs,vabs_pd(vr)); }
    es=add_up(es, vhsum_abs_up(vs));
    double err=add_up(mul_up(U_DIR,es), ETA_SUB);
    if (!(err < 1e100)) { TM2 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    r.rem=a.rem+b.rem+Iv(-err,err); return r;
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
    TM2 r; r.c=s*a.c; double es=fabs(r.c);
    for(int k=0;k<6;++k){ r.g[k]=s*a.g[k]; es=add_up(es,fabs(r.g[k])); }
    __m256d vsc=_mm256_set1_pd(s), vs=_mm256_setzero_pd();
    for(int m=0;m<24;m+=4){ __m256d vr=_mm256_mul_pd(vsc,_mm256_load_pd(a.q+m)); _mm256_store_pd(r.q+m,vr); vs=_mm256_add_pd(vs,vabs_pd(vr)); }
    es=add_up(es, vhsum_abs_up(vs));
    double err=add_up(mul_up(U_DIR,es), ETA_SUB);
    if (!(err < 1e100)) { TM2 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    r.rem=Iv(s)*a.rem+Iv(-err,err); return r;
}
inline TM2 operator*(const TM2& a, const TM2& b){
    TM2 r; r.c=a.c*b.c;
    for(int k=0;k<6;++k) r.g[k]=a.c*b.g[k]+b.c*a.g[k];
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; r.q[m]=a.c*b.q[m]+b.c*a.q[m]+a.g[i]*b.g[i];
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; r.q[mj]=a.c*b.q[mj]+b.c*a.q[mj]+a.g[i]*b.g[j]+a.g[j]*b.g[i]; }
    }
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up();
    double an=add_up(add_up(fabs(a.c),al),aq), bn=add_up(add_up(fabs(b.c),bl),bq);
    double fpe=add_up(mul_up(GAMMA_16, mul_up(an,bn)), ETA_SUB);
    if (!(fpe < 1e100)) { TM2 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    double d34=add_up(add_up(mul_up(al,bq),mul_up(bl,aq)), mul_up(aq,bq));
    double tr=add_up(fpe,d34);
    Iv ap=Iv(a.c)+Iv(-al,al)+a.quad_range(), bp=Iv(b.c)+Iv(-bl,bl)+b.quad_range();
    r.rem=Iv(-tr,tr)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}

inline TM4 operator*(const TM4& a, const TM4& b) {
    TM4 r; r.c=a.c*b.c;
    for(int k=0;k<6;++k) r.g[k]=a.c*b.g[k]+b.c*a.g[k];
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; r.q[m]=a.c*b.q[m]+b.c*a.q[m]+a.g[i]*b.g[i];
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; r.q[mj]=a.c*b.q[mj]+b.c*a.q[mj]+a.g[i]*b.g[j]+a.g[j]*b.g[i]; }
    }
    __m256d vac=_mm256_set1_pd(a.c), vbc=_mm256_set1_pd(b.c);
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_add_pd(_mm256_mul_pd(vac,_mm256_load_pd(b.t+n)), _mm256_mul_pd(vbc,_mm256_load_pd(a.t+n))));
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; if(ag==0&&bg==0)continue; for(int m=0;m<21;++m){ int n=C_OF_KM[k][m]; r.t[n] += ag*b.q[m] + bg*a.q[m]; } }
    for(int p=0;p<128;p+=4) _mm256_store_pd(r.f+p, _mm256_add_pd(_mm256_mul_pd(vac,_mm256_load_pd(b.f+p)), _mm256_mul_pd(vbc,_mm256_load_pd(a.f+p))));
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; if(ag==0&&bg==0)continue; for(int n=0;n<56;++n){ int p=F_OF_KN[k][n]; r.f[p] += ag*b.t[n] + bg*a.t[n]; } }
    for(int m1=0;m1<21;++m1){ double aq=a.q[m1]; if(aq==0)continue; for(int m2=0;m2<21;++m2){ double bq=b.q[m2]; if(bq==0)continue; r.f[F_OF_MM[m1][m2]] += aq*bq; } }
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), at=a.cub_abs_up(), bt=b.cub_abs_up(), af=a.qrt_abs_up(), bf=b.qrt_abs_up();
    double an=add_up(add_up(fabs(a.c),al),add_up(aq,add_up(at,af))), bn=add_up(add_up(fabs(b.c),bl),add_up(bq,add_up(bt,bf)));
    double fpe=add_up(mul_up(GAMMA_16, mul_up(an,bn)), ETA_SUB);
    if (!(fpe < 1e100)) { TM4 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    double tail=add_up(add_up(add_up(mul_up(al,bf),mul_up(bl,af)),add_up(mul_up(aq,bt),mul_up(bq,at))),
                       add_up(add_up(add_up(mul_up(aq,bf),mul_up(bq,af)),mul_up(at,bt)), add_up(add_up(mul_up(at,bf),mul_up(bt,af)),mul_up(af,bf))));
    double tr=add_up(fpe,tail);
    Iv ap=Iv(a.c)+Iv(-add_up(al,at),add_up(al,at))+a.even_range(), bp=Iv(b.c)+Iv(-add_up(bl,bt),add_up(bl,bt))+b.even_range();
    r.rem=Iv(-tr,tr)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM4 mul_lin_gen(const TM4& a, const TM4& b) {
    TM4 r; r.c=a.c*b.c;
    for(int k=0;k<6;++k) r.g[k]=a.c*b.g[k]+b.c*a.g[k];
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; r.q[m]=a.c*b.q[m]+a.g[i]*b.g[i];
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; r.q[mj]=a.c*b.q[mj]+a.g[i]*b.g[j]+a.g[j]*b.g[i]; }
    }
    __m256d vac=_mm256_set1_pd(a.c);
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_mul_pd(vac,_mm256_load_pd(b.t+n)));
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int m=0;m<21;++m) r.t[C_OF_KM[k][m]] += ag*b.q[m]; }
    for(int p=0;p<128;p+=4) _mm256_store_pd(r.f+p, _mm256_mul_pd(vac,_mm256_load_pd(b.f+p)));
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int n=0;n<56;++n) r.f[F_OF_KN[k][n]] += ag*b.t[n]; }
    double al=a.lin_rad_up(), bf=b.qrt_abs_up();
    double an=add_up(fabs(a.c),al), bn=add_up(add_up(fabs(b.c),b.lin_rad_up()),add_up(b.quad_abs_up(),add_up(b.cub_abs_up(),bf)));
    double fpe=add_up(mul_up(GAMMA_16, mul_up(an,bn)), ETA_SUB);
    if (!(fpe < 1e100)) { TM4 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    double tr=add_up(fpe, mul_up(al,bf));
    r.rem=Iv(-tr,tr)+(Iv(a.c)+Iv(-al,al))*b.rem; return r;
}

// TM3 specialized multiplies for Jacobian!
inline TM3 mul3_tm2_c0(const TM2& a, const TM3& b) {
    TM3 r;
    for(int k=0;k<6;++k) r.g[k]=a.c*b.g[k];
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; r.q[m]=a.c*b.q[m]+a.g[i]*b.g[i];
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; r.q[mj]=a.c*b.q[mj]+a.g[i]*b.g[j]+a.g[j]*b.g[i]; }
    }
    __m256d vac=_mm256_set1_pd(a.c);
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_mul_pd(vac,_mm256_load_pd(b.t+n)));
    for(int k=0;k<6;++k){ double ag=a.g[k], bg=b.g[k]; for(int m=0;m<21;++m) r.t[C_OF_KM[k][m]] += ag*b.q[m] + bg*a.q[m]; }
    double al=a.lin_rad_up(), aq=a.quad_abs_up(), bl=b.lin_rad_up(), bq=b.quad_abs_up(), bt=b.cub_abs_up();
    double an=add_up(add_up(fabs(a.c),al),aq), bn=add_up(add_up(bl,bq),bt);
    double fpe=add_up(mul_up(GAMMA_16, mul_up(an,bn)), ETA_SUB);
    if (!(fpe < 1e100)) { TM3 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    double tail=add_up(add_up(mul_up(al,bt), mul_up(aq,bq)), mul_up(aq,bt));
    double tr=add_up(fpe,tail);
    Iv ap=Iv(a.c)+Iv(-al,al)+a.quad_range(), bp=Iv(-add_up(bl,bt),add_up(bl,bt))+b.quad_range();
    r.rem=Iv(-tr,tr)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM3 mul3_tm2_cg0(const TM2& a, const TM3& b) {
    TM3 r; __m256d vac=_mm256_set1_pd(a.c);
    for(int m=0;m<24;m+=4) _mm256_store_pd(r.q+m, _mm256_mul_pd(vac,_mm256_load_pd(b.q+m)));
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_mul_pd(vac,_mm256_load_pd(b.t+n)));
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int m=0;m<21;++m) r.t[C_OF_KM[k][m]] += ag*b.q[m]; }
    double al=a.lin_rad_up(), aq=a.quad_abs_up(), bq=b.quad_abs_up(), bt=b.cub_abs_up();
    double an=add_up(add_up(fabs(a.c),al),aq), bn=add_up(bq,bt);
    double fpe=add_up(mul_up(GAMMA_16, mul_up(an,bn)), ETA_SUB);
    if (!(fpe < 1e100)) { TM3 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    double tail=add_up(add_up(mul_up(al,bt),mul_up(aq,bq)), mul_up(aq,bt));
    double tr=add_up(fpe,tail);
    Iv ap=Iv(a.c)+Iv(-al,al)+a.quad_range(), bp=Iv(-bt,bt)+b.quad_range();
    r.rem=Iv(-tr,tr)+ap*b.rem+bp*a.rem+a.rem*b.rem; return r;
}
inline TM3 mul3_c0_tonly(double ac, const Iv& arem, const TM3& b) {
    TM3 r; __m256d vac=_mm256_set1_pd(ac), vs=_mm256_setzero_pd();
    for(int n=0;n<56;n+=4){ __m256d vr=_mm256_mul_pd(vac,_mm256_load_pd(b.t+n)); _mm256_store_pd(r.t+n,vr); vs=_mm256_add_pd(vs,vabs_pd(vr)); }
    double fpe=add_up(mul_up(U_DIR, vhsum_abs_up(vs)), ETA_SUB);
    if (!(fpe < 1e100)) { TM3 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    double bt=b.cub_abs_up();
    r.rem=Iv(-fpe,fpe)+Iv(ac)*b.rem+Iv(-bt,bt)*arem+arem*b.rem; return r;
}
inline TM3 mul3_lin_gen(const TM3& a, const TM3& b) {
    TM3 r; r.c=a.c*b.c;
    for(int k=0;k<6;++k) r.g[k]=a.c*b.g[k]+b.c*a.g[k];
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; r.q[m]=a.c*b.q[m]+a.g[i]*b.g[i];
        for(int j=i+1;j<6;++j){ int mj=QIDX[i][j]; r.q[mj]=a.c*b.q[mj]+a.g[i]*b.g[j]+a.g[j]*b.g[i]; }
    }
    __m256d vac=_mm256_set1_pd(a.c);
    for(int n=0;n<56;n+=4) _mm256_store_pd(r.t+n, _mm256_mul_pd(vac,_mm256_load_pd(b.t+n)));
    for(int k=0;k<6;++k){ double ag=a.g[k]; if(ag==0)continue; for(int m=0;m<21;++m) r.t[C_OF_KM[k][m]] += ag*b.q[m]; }
    double al=a.lin_rad_up(), bt=b.cub_abs_up();
    double an=add_up(fabs(a.c),al), bn=add_up(add_up(fabs(b.c),b.lin_rad_up()),add_up(b.quad_abs_up(),bt));
    double fpe=add_up(mul_up(GAMMA_16, mul_up(an,bn)), ETA_SUB);
    if (!(fpe < 1e100)) { TM3 z; z.rem = Iv(-HUGE_VAL, HUGE_VAL); return z; }
    double tr=add_up(fpe, mul_up(al,bt));
    r.rem=Iv(-tr,tr)+(Iv(a.c)+Iv(-al,al))*b.rem; return r;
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

static inline double avx_chypot_sum_up(const double* rp, const double* ip, int len) {
    __m256d acc = _mm256_setzero_pd();
    for (int i = 0; i < len; i += 4) {
        __m256d vr = _mm256_load_pd(rp + i), vi = _mm256_load_pd(ip + i);
        acc = vadd_up(acc, vsqrt_up(vadd_up(vmul_up(vr, vr), vmul_up(vi, vi))));
    }
    return vhsum_up(acc);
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
        s = add_up(s, avx_chypot_sum_up(re.q, im.q, 24));
        s = add_up(s, avx_chypot_sum_up(re.t, im.t, 56));
        s = add_up(s, avx_chypot_sum_up(re.f, im.f, 128));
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
        s = add_up(s, avx_chypot_sum_up(re.q, im.q, 24));
        s = add_up(s, avx_chypot_sum_up(re.t, im.t, 56));
        double rr=re.rem.abs_hi(), ri=im.rem.abs_hi();
        s=add_up(s, sqrt_up(add_up(mul_up(rr,rr),mul_up(ri,ri))));
        return min(n1, s);
    }
    inline CIv range() const { return {re.range(), im.range()}; }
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
        s = add_up(s, avx_chypot_sum_up(re.q, im.q, 24));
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

inline CTM3 cmul3_tm2_c0(const CTM2& a, const CTM3& b){return {mul3_tm2_c0(a.re,b.re)-mul3_tm2_c0(a.im,b.im), mul3_tm2_c0(a.re,b.im)+mul3_tm2_c0(a.im,b.re)};}
inline CTM3 cmul3_tm2_cg0(const CTM2& a, const CTM3& b){return {mul3_tm2_cg0(a.re,b.re)-mul3_tm2_cg0(a.im,b.im), mul3_tm2_cg0(a.re,b.im)+mul3_tm2_cg0(a.im,b.re)};}
inline CTM3 cmul3_c0_tonly(complex<double> ac, const CIv& ar, const CTM3& b){
    Iv ar_r = ar.re - Iv(ac.real()), ar_i = ar.im - Iv(ac.imag());
    return {mul3_c0_tonly(ac.real(),ar_r,b.re)-mul3_c0_tonly(ac.imag(),ar_i,b.im),
            mul3_c0_tonly(ac.real(),ar_r,b.im)+mul3_c0_tonly(ac.imag(),ar_i,b.re)};
}
inline CTM3 cmul3_lin_gen(const CTM3& a, const CTM3& b){return {mul3_lin_gen(a.re,b.re)-mul3_lin_gen(a.im,b.im), mul3_lin_gen(a.re,b.im)+mul3_lin_gen(a.im,b.re)};}

struct SysC1_4 {
    TM4 d, mu, e1, e2, c2m, op_e1, om_e1;
    TM4 F1[5][3], F2[3][5];
    Iv F1r[5][3], F2r[3][5];
};
SysC1_4 build_sys_c1_4(const Iv box[6]) {
    SysC1_4 S;
    S.d=iv_to_tm4(box[0],0); S.mu=iv_to_tm4(box[1],1); S.e1=iv_to_tm4(box[2],2);
    double am=box[3].mid(), ah=max(sub_up(box[3].hi,am),sub_up(am,box[3].lo));
    TM4 ca=cos_tm4(am,ah,3), sa=sin_tm4(am,ah,3);
    TM4 cI=iv_to_tm4(box[4],4);
    double bm=box[5].mid(), bh=max(sub_up(box[5].hi,bm),sub_up(bm,box[5].lo));
    TM4 cb=cos_tm4(bm,bh,5), sb=sin_tm4(bm,bh,5);
    TM4 hp=0.5*(TM4(1.0)+cI), hm=0.5*(TM4(1.0)-cI);
    TM4 Px=mul_lin_gen(hp,ca)+mul_lin_gen(hm,cb), Py=mul_lin_gen(hp,sa)+mul_lin_gen(hm,sb);
    TM4 Qx=mul_lin_gen(hm,sb)-mul_lin_gen(hp,sa), Qy=mul_lin_gen(hp,ca)-mul_lin_gen(hm,cb);
    TM4 d2=mul_lin_gen(S.d,S.d), mud2=mul_lin_gen(S.mu,d2);
    S.e2=TM4(1.0)-mud2; S.c2m=TM4(2.0)-mud2; S.op_e1=TM4(1.0)+S.e1; S.om_e1=TM4(1.0)-S.e1;
    TM4 op2=mul_lin_gen(S.op_e1,S.op_e1), om2=mul_lin_gen(S.om_e1,S.om_e1);
    TM4 q1PT[5]={op2*Py, (-2.0)*mul_lin_gen(S.op_e1,Px), TM4(0.0), (-2.0)*mul_lin_gen(S.om_e1,Px), -(om2*Py)};
    TM4 q1QT[5]={op2*Qy, (-2.0)*mul_lin_gen(S.op_e1,Qx), TM4(0.0), (-2.0)*mul_lin_gen(S.om_e1,Qx), -(om2*Qy)};
    TM4 two_e1_c2m=2.0*mul_lin_gen(S.e1,S.c2m), two_e1_mu=2.0*mul_lin_gen(S.e1,S.mu), two_d=2.0*S.d;
    for(int i=0;i<5;++i){ S.F1[i][0]=d2*q1PT[i]; S.F1[i][1]=mul_lin_gen(two_d,q1QT[i]); S.F1[i][2]=-q1PT[i]; }
    S.F1[1][0]=S.F1[1][0]-two_e1_c2m; S.F1[3][0]=S.F1[3][0]-two_e1_c2m;
    S.F1[1][2]=S.F1[1][2]-two_e1_mu;  S.F1[3][2]=S.F1[3][2]-two_e1_mu;
    TM4 c2m2=S.c2m*S.c2m, mu2=mul_lin_gen(S.mu,S.mu), d_c2m2=mul_lin_gen(S.d,c2m2), d_mu2=mul_lin_gen(S.d,mu2);
    TM4 two_c2m=2.0*S.c2m, two_mu=2.0*S.mu;
    TM4 U1P[3]={Px,2.0*Py,-Px}, U1Q[3]={Qx,2.0*Qy,-Qx};
    TM4 two_e2_op=2.0*mul_lin_gen(S.op_e1,S.e2), two_e2_om=2.0*mul_lin_gen(S.om_e1,S.e2);
    TM4 two_e2_d2_op=d2*two_e2_op, two_e2_d2_om=d2*two_e2_om;
    for(int i=0;i<3;++i){
        S.F2[i][0]=d_c2m2*U1Q[i]; S.F2[i][1]=-(two_c2m*U1P[i]); S.F2[i][2]=TM4(0.0);
        S.F2[i][3]=-(mul_lin_gen(two_mu,U1P[i])); S.F2[i][4]=-(d_mu2*U1Q[i]);
    }
    S.F2[0][1]=S.F2[0][1]-two_e2_d2_op; S.F2[2][1]=S.F2[2][1]-two_e2_d2_om;
    S.F2[0][3]=S.F2[0][3]-two_e2_op;    S.F2[2][3]=S.F2[2][3]-two_e2_om;
    for(int i=0;i<5;++i) for(int j=0;j<3;++j) S.F1r[i][j]=S.F1[i][j].range();
    for(int i=0;i<3;++i) for(int j=0;j<5;++j) S.F2r[i][j]=S.F2[i][j].range();
    return S;
}

static constexpr double BINOM5[5][5] = {{1,0,0,0,0},{1,1,0,0,0},{1,2,1,0,0},{1,3,3,1,0},{1,4,6,4,1}};
struct RootEval { bool ok; double score; double sens[6]; bool tm4_worthy = false; };

RootEval tm4_banach_turbo3(const SysC1_4& S, int& c1, int& c2, complex<double>& x0, complex<double>& y0, CTM4& Xout, CTM4& Yout) {
    RootEval ret{false, 1e9, {0,0,0,0,0,0}};
    {
        fesetround(FE_TONEAREST);
        double res_f = 1e9;
        for(int it=0;it<10;++it){
            complex<double> xp[5]{1.0}, yp[5]{1.0};
            for(int k=1;k<5;++k){ xp[k]=xp[k-1]*x0; yp[k]=yp[k-1]*y0; }
            complex<double> f1=0,f2=0,f1x=0,f1y=0,f2x=0,f2y=0;
            for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; double c=S.F1[ii][jj].c; f1+=c*xp[i]*yp[j]; if(i>0)f1x+=(double)i*c*xp[i-1]*yp[j]; if(j>0)f1y+=(double)j*c*xp[i]*yp[j-1]; }
            for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; double c=S.F2[ii][jj].c; f2+=c*xp[i]*yp[j]; if(i>0)f2x+=(double)i*c*xp[i-1]*yp[j]; if(j>0)f2y+=(double)j*c*xp[i]*yp[j-1]; }
            res_f = max(abs(f1), abs(f2));
            complex<double> det=f1x*f2y-f1y*f2x; if(abs(det)<1e-13){ fesetround(FE_UPWARD); return ret; }
            complex<double> dxn=-(f2y*f1-f1y*f2)/det, dyn=-(-f2x*f1+f1x*f2)/det;
            x0+=dxn; y0+=dyn; if(max(abs(dxn),abs(dyn))<1e-12 && res_f < 1e-8) break;
        }
        fesetround(FE_UPWARD);
        if (!isfinite(x0.real()) || !isfinite(x0.imag()) || !isfinite(y0.real()) || !isfinite(y0.imag()) || res_f > 1e-5) return ret;
    }
    if(abs(x0)>1.25){x0=1.0/x0;c1^=1;} if(abs(y0)>1.25){y0=1.0/y0;c2^=1;}
    if(abs(x0.imag())<1e-6 && abs(y0.imag())<1e-6) return ret;
    if(c2==1 && abs(y0)<0.05 && S.mu.range().contains_zero()) { ret.score=1e8; return ret; }
    {
        complex<double> q1_0 = (c1==0) ? (S.op_e1.c + S.om_e1.c*(x0*x0)) : (S.om_e1.c + S.op_e1.c*(x0*x0));
        complex<double> q2_0 = (c2==0) ? (S.c2m.c + S.mu.c*(y0*y0)) : (S.mu.c + S.c2m.c*(y0*y0));
        if (abs(q1_0) < 1e-3 || abs(q2_0) < 1e-3) return ret;
    }

    complex<double> xp0[5]{1.0}, yp0[5]{1.0};
    for(int k=1;k<5;++k){ xp0[k]=xp0[k-1]*x0; yp0[k]=yp0[k-1]*y0; }
    complex<double> j11=0, j12=0, j21=0, j22=0;
    for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; double c=S.F1[ii][jj].c; if(i>0)j11+=(double)i*c*xp0[i-1]*yp0[j]; if(j>0)j12+=(double)j*c*xp0[i]*yp0[j-1]; }
    for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; double c=S.F2[ii][jj].c; if(i>0)j21+=(double)i*c*xp0[i-1]*yp0[j]; if(j>0)j22+=(double)j*c*xp0[i]*yp0[j-1]; }
    complex<double> det=j11*j22-j12*j21; if(abs(det)<1e-13) return ret;
    complex<double> Y11=j22/det, Y12=-j12/det, Y21=-j21/det, Y22=j11/det;

    // 0.5 us linear-move pre-screen BEFORE building 110 us TM4 Taylor shift!
    {
        fesetround(FE_TONEAREST);
        double lmove_pre = 0.0;
        for(int k=0;k<6;++k){
            complex<double> g1=0, g2=0;
            for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; g1+=S.F1[ii][jj].g[k]*xp0[i]*yp0[j]; }
            for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; g2+=S.F2[ii][jj].g[k]*xp0[i]*yp0[j]; }
            double s = max(abs(Y11*g1+Y12*g2), abs(Y21*g1+Y22*g2));
            ret.sens[k] = s; lmove_pre += s;
        }
        fesetround(FE_UPWARD);
        if (lmove_pre > 1.05) { ret.score = lmove_pre; return ret; }
    }

    // Ultra-minimal degree shift (ZERO CTM4 multiplies downstream!):
    CTM4 G1_40, G2_40;
    CTM3 G1_1[2], G2_1[2];
    CTM2 G1_3[3], G2_3[3];
    CTM2 G1_2[4], G2_2[4];
    complex<double> G1_c[5][5]{}, G2_c[5][5]{};
    CIv G1r[5][5], G2r[5][5];

    for(int a=0;a<5;++a) for(int b=0;b<5;++b) {
        if (a>2 && b>2) continue;
        int d = a + b;
        if (d == 0) {
            for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; complex<double> w=xp0[i]*yp0[j]; cfmadd_tm4(G1_40,Y11*w,S.F1[ii][jj]); cfmadd_tm4(G2_40,Y21*w,S.F1[ii][jj]); }
            for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; complex<double> w=xp0[i]*yp0[j]; cfmadd_tm4(G1_40,Y12*w,S.F2[ii][jj]); cfmadd_tm4(G2_40,Y22*w,S.F2[ii][jj]); }
            G1_c[0][0]={G1_40.re.c,G1_40.im.c}; G2_c[0][0]={G2_40.re.c,G2_40.im.c};
            G1r[0][0]=G1_40.range(); G2r[0][0]=G2_40.range();
        } else if (d == 1) {
            int idx = (a==1)?0:1;
            if (b<3) for(int i=a;i<5;++i) for(int j=b;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; complex<double> w=(BINOM5[i][a]*BINOM5[j][b])*xp0[i-a]*yp0[j-b]; cfmadd_tm3(G1_1[idx],Y11*w,S.F1[ii][jj]); cfmadd_tm3(G2_1[idx],Y21*w,S.F1[ii][jj]); }
            if (a<3) for(int i=a;i<3;++i) for(int j=b;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; complex<double> w=(BINOM5[i][a]*BINOM5[j][b])*xp0[i-a]*yp0[j-b]; cfmadd_tm3(G1_1[idx],Y12*w,S.F2[ii][jj]); cfmadd_tm3(G2_1[idx],Y22*w,S.F2[ii][jj]); }
            G1_c[a][b]={G1_1[idx].re.c,G1_1[idx].im.c}; G2_c[a][b]={G2_1[idx].re.c,G2_1[idx].im.c};
            G1r[a][b]={G1_1[idx].re.range(),G1_1[idx].im.range()}; G2r[a][b]={G2_1[idx].re.range(),G2_1[idx].im.range()};
        } else if (d == 2) {
            int idx = (a==2)?0:((a==1)?1:2);
            if (b<3) for(int i=a;i<5;++i) for(int j=b;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; complex<double> w=(BINOM5[i][a]*BINOM5[j][b])*xp0[i-a]*yp0[j-b]; cfmadd_tm2(G1_3[idx],Y11*w,S.F1[ii][jj]); cfmadd_tm2(G2_3[idx],Y21*w,S.F1[ii][jj]); }
            if (a<3) for(int i=a;i<3;++i) for(int j=b;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; complex<double> w=(BINOM5[i][a]*BINOM5[j][b])*xp0[i-a]*yp0[j-b]; cfmadd_tm2(G1_3[idx],Y12*w,S.F2[ii][jj]); cfmadd_tm2(G2_3[idx],Y22*w,S.F2[ii][jj]); }
            G1_c[a][b]={G1_3[idx].re.c,G1_3[idx].im.c}; G2_c[a][b]={G2_3[idx].re.c,G2_3[idx].im.c};
            G1r[a][b]={G1_3[idx].re.range(),G1_3[idx].im.range()}; G2r[a][b]={G2_3[idx].re.range(),G2_3[idx].im.range()};
        } else if (d == 3) {
            int idx = 3 - a;
            if (b<3) for(int i=a;i<5;++i) for(int j=b;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; complex<double> w=(BINOM5[i][a]*BINOM5[j][b])*xp0[i-a]*yp0[j-b]; cfmadd_tm2(G1_2[idx],Y11*w,S.F1[ii][jj]); cfmadd_tm2(G2_2[idx],Y21*w,S.F1[ii][jj]); }
            if (a<3) for(int i=a;i<3;++i) for(int j=b;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; complex<double> w=(BINOM5[i][a]*BINOM5[j][b])*xp0[i-a]*yp0[j-b]; cfmadd_tm2(G1_2[idx],Y12*w,S.F2[ii][jj]); cfmadd_tm2(G2_2[idx],Y22*w,S.F2[ii][jj]); }
            G1_c[a][b]={G1_2[idx].re.c,G1_2[idx].im.c}; G2_c[a][b]={G2_2[idx].re.c,G2_2[idx].im.c};
            G1r[a][b]={G1_2[idx].re.range(),G1_2[idx].im.range()}; G2r[a][b]={G2_2[idx].re.range(),G2_2[idx].im.range()};
        } else {
            complex<double> c1s=0, c2s=0; CIv s1, s2;
            if (b<3) for(int i=a;i<5;++i) for(int j=b;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; complex<double> w=(BINOM5[i][a]*BINOM5[j][b])*xp0[i-a]*yp0[j-b]; c1s+=(Y11*w)*S.F1[ii][jj].c; c2s+=(Y21*w)*S.F1[ii][jj].c; s1=s1+scale_c(Y11*w,S.F1r[ii][jj]); s2=s2+scale_c(Y21*w,S.F1r[ii][jj]); }
            if (a<3) for(int i=a;i<3;++i) for(int j=b;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; complex<double> w=(BINOM5[i][a]*BINOM5[j][b])*xp0[i-a]*yp0[j-b]; c1s+=(Y12*w)*S.F2[ii][jj].c; c2s+=(Y22*w)*S.F2[ii][jj].c; s1=s1+scale_c(Y12*w,S.F2r[ii][jj]); s2=s2+scale_c(Y22*w,S.F2r[ii][jj]); }
            G1_c[a][b]=c1s; G2_c[a][b]=c2s; G1r[a][b]=s1; G2r[a][b]=s2;
        }
    }

    complex<double> dxg[6], dyg[6], dxq[21]{}, dyq[21]{}, dxt[56]{}, dyt[56]{}, dxf[126]{}, dyf[126]{};
    for(int k=0;k<6;++k){ dxg[k]={-G1_40.re.g[k],-G1_40.im.g[k]}; dyg[k]={-G2_40.re.g[k],-G2_40.im.g[k]}; ret.sens[k]=max(abs(dxg[k]),abs(dyg[k])); }
    double lmove=0; for(int k=0;k<6;++k) lmove+=ret.sens[k];
    if (lmove > 1.2) { ret.score=lmove; return ret; }

    auto G4q=[](const CTM4& z,int m){return complex<double>(z.re.q[m],z.im.q[m]);};
    auto G4t=[](const CTM4& z,int n){return complex<double>(z.re.t[n],z.im.t[n]);};
    auto G4f=[](const CTM4& z,int p){return complex<double>(z.re.f[p],z.im.f[p]);};
    auto G3g=[](const CTM3& z,int k){return complex<double>(z.re.g[k],z.im.g[k]);};
    auto G3q=[](const CTM3& z,int m){return complex<double>(z.re.q[m],z.im.q[m]);};
    auto G3t=[](const CTM3& z,int n){return complex<double>(z.re.t[n],z.im.t[n]);};
    auto G2g=[](const CTM2& z,int k){return complex<double>(z.re.g[k],z.im.g[k]);};
    auto G2q=[](const CTM2& z,int m){return complex<double>(z.re.q[m],z.im.q[m]);};

    complex<double> xx_q[21], xy_q[21], yy_q[21];
    for(int i=0;i<6;++i){
        int m=QIDX[i][i]; xx_q[m]=dxg[i]*dxg[i]; xy_q[m]=dxg[i]*dyg[i]; yy_q[m]=dyg[i]*dyg[i];
        dxq[m]=-(G4q(G1_40,m)+G3g(G1_1[0],i)*dxg[i]+G3g(G1_1[1],i)*dyg[i]+G1_c[2][0]*xx_q[m]+G1_c[1][1]*xy_q[m]+G1_c[0][2]*yy_q[m]);
        dyq[m]=-(G4q(G2_40,m)+G3g(G2_1[0],i)*dxg[i]+G3g(G2_1[1],i)*dyg[i]+G2_c[2][0]*xx_q[m]+G2_c[1][1]*xy_q[m]+G2_c[0][2]*yy_q[m]);
        for(int j=i+1;j<6;++j){
            int mj=QIDX[i][j]; xx_q[mj]=2.0*dxg[i]*dxg[j]; xy_q[mj]=dxg[i]*dyg[j]+dxg[j]*dyg[i]; yy_q[mj]=2.0*dyg[i]*dyg[j];
            dxq[mj]=-(G4q(G1_40,mj)+G3g(G1_1[0],i)*dxg[j]+G3g(G1_1[0],j)*dxg[i]+G3g(G1_1[1],i)*dyg[j]+G3g(G1_1[1],j)*dyg[i]+G1_c[2][0]*xx_q[mj]+G1_c[1][1]*xy_q[mj]+G1_c[0][2]*yy_q[mj]);
            dyq[mj]=-(G4q(G2_40,mj)+G3g(G2_1[0],i)*dxg[j]+G3g(G2_1[0],j)*dxg[i]+G3g(G2_1[1],i)*dyg[j]+G3g(G2_1[1],j)*dyg[i]+G2_c[2][0]*xx_q[mj]+G2_c[1][1]*xy_q[mj]+G2_c[0][2]*yy_q[mj]);
        }
    }
    complex<double> xx_t[56]{}, xy_t[56]{}, yy_t[56]{}, xxx_t[56]{}, xxy_t[56]{}, xyy_t[56]{}, yyy_t[56]{};
    for(int k=0;k<6;++k) for(int m=0;m<21;++m){
        int n=C_OF_KM[k][m]; xx_t[n]+=2.0*dxg[k]*dxq[m]; xy_t[n]+=dxg[k]*dyq[m]+dyg[k]*dxq[m]; yy_t[n]+=2.0*dyg[k]*dyq[m];
        xxx_t[n]+=dxg[k]*xx_q[m]; xxy_t[n]+=dyg[k]*xx_q[m]; xyy_t[n]+=dxg[k]*yy_q[m]; yyy_t[n]+=dyg[k]*yy_q[m];
    }
    for(int n=0;n<56;++n){
        dxt[n]=-(G4t(G1_40,n)+G1_c[2][0]*xx_t[n]+G1_c[1][1]*xy_t[n]+G1_c[0][2]*yy_t[n]+G1_c[3][0]*xxx_t[n]+G1_c[2][1]*xxy_t[n]+G1_c[1][2]*xyy_t[n]+G1_c[0][3]*yyy_t[n]);
        dyt[n]=-(G4t(G2_40,n)+G2_c[2][0]*xx_t[n]+G2_c[1][1]*xy_t[n]+G2_c[0][2]*yy_t[n]+G2_c[3][0]*xxx_t[n]+G2_c[2][1]*xxy_t[n]+G2_c[1][2]*xyy_t[n]+G2_c[0][3]*yyy_t[n]);
    }
    for(int k=0;k<6;++k) for(int m=0;m<21;++m){
        int n=C_OF_KM[k][m];
        dxt[n]-=G3g(G1_1[0],k)*dxq[m]+G3q(G1_1[0],m)*dxg[k]+G3g(G1_1[1],k)*dyq[m]+G3q(G1_1[1],m)*dyg[k]+G2g(G1_3[0],k)*xx_q[m]+G2g(G1_3[1],k)*xy_q[m]+G2g(G1_3[2],k)*yy_q[m];
        dyt[n]-=G3g(G2_1[0],k)*dxq[m]+G3q(G2_1[0],m)*dxg[k]+G3g(G2_1[1],k)*dyq[m]+G3q(G2_1[1],m)*dyg[k]+G2g(G2_3[0],k)*xx_q[m]+G2g(G2_3[1],k)*xy_q[m]+G2g(G2_3[2],k)*yy_q[m];
    }
    complex<double> xx_f[126]{}, xy_f[126]{}, yy_f[126]{}, xxx_f[126]{}, xxy_f[126]{}, xyy_f[126]{}, yyy_f[126]{};
    complex<double> x4_f[126]{}, x3y_f[126]{}, x2y2_f[126]{}, xy3_f[126]{}, y4_f[126]{};
    for(int k=0;k<6;++k) for(int n=0;n<56;++n){
        int p=F_OF_KN[k][n];
        xx_f[p]+=2.0*dxg[k]*dxt[n]; xy_f[p]+=dxg[k]*dyt[n]+dyg[k]*dxt[n]; yy_f[p]+=2.0*dyg[k]*dyt[n];
        xxx_f[p]+=dxg[k]*xx_t[n]; xxy_f[p]+=dyg[k]*xx_t[n]; xyy_f[p]+=dxg[k]*yy_t[n]; yyy_f[p]+=dyg[k]*yy_t[n];
        x4_f[p]+=dxg[k]*xxx_t[n]; x3y_f[p]+=dyg[k]*xxx_t[n]; x2y2_f[p]+=dxg[k]*xyy_t[n]; xy3_f[p]+=dxg[k]*yyy_t[n]; y4_f[p]+=dyg[k]*yyy_t[n];
    }
    for(int m1=0;m1<21;++m1) for(int m2=0;m2<21;++m2){
        int p=F_OF_MM[m1][m2];
        xx_f[p]+=dxq[m1]*dxq[m2]; xy_f[p]+=dxq[m1]*dyq[m2]; yy_f[p]+=dyq[m1]*dyq[m2];
        xxx_f[p]+=dxq[m1]*xx_q[m2]; xxy_f[p]+=dyq[m1]*xx_q[m2]; xyy_f[p]+=dxq[m1]*yy_q[m2]; yyy_f[p]+=dyq[m1]*yy_q[m2];
    }
    for(int p=0;p<126;++p){
        dxf[p]=-(G4f(G1_40,p)+G1_c[2][0]*xx_f[p]+G1_c[1][1]*xy_f[p]+G1_c[0][2]*yy_f[p]+G1_c[3][0]*xxx_f[p]+G1_c[2][1]*xxy_f[p]+G1_c[1][2]*xyy_f[p]+G1_c[0][3]*yyy_f[p]+G1_c[4][0]*x4_f[p]+G1_c[3][1]*x3y_f[p]+G1_c[2][2]*x2y2_f[p]+G1_c[1][3]*xy3_f[p]+G1_c[0][4]*y4_f[p]);
        dyf[p]=-(G4f(G2_40,p)+G2_c[2][0]*xx_f[p]+G2_c[1][1]*xy_f[p]+G2_c[0][2]*yy_f[p]+G2_c[3][0]*xxx_f[p]+G2_c[2][1]*xxy_f[p]+G2_c[1][2]*xyy_f[p]+G2_c[0][3]*yyy_f[p]+G2_c[4][0]*x4_f[p]+G2_c[3][1]*x3y_f[p]+G2_c[2][2]*x2y2_f[p]+G2_c[1][3]*xy3_f[p]+G2_c[0][4]*y4_f[p]);
    }
    for(int k=0;k<6;++k) for(int n=0;n<56;++n){
        int p=F_OF_KN[k][n];
        dxf[p]-=G3g(G1_1[0],k)*dxt[n]+G3t(G1_1[0],n)*dxg[k]+G3g(G1_1[1],k)*dyt[n]+G3t(G1_1[1],n)*dyg[k]+G2g(G1_3[0],k)*xx_t[n]+G2g(G1_3[1],k)*xy_t[n]+G2g(G1_3[2],k)*yy_t[n]+G2g(G1_2[0],k)*xxx_t[n]+G2g(G1_2[1],k)*xxy_t[n]+G2g(G1_2[2],k)*xyy_t[n]+G2g(G1_2[3],k)*yyy_t[n];
        dyf[p]-=G3g(G2_1[0],k)*dxt[n]+G3t(G2_1[0],n)*dxg[k]+G3g(G2_1[1],k)*dyt[n]+G3t(G2_1[1],n)*dyg[k]+G2g(G2_3[0],k)*xx_t[n]+G2g(G2_3[1],k)*xy_t[n]+G2g(G2_3[2],k)*yy_t[n]+G2g(G2_2[0],k)*xxx_t[n]+G2g(G2_2[1],k)*xxy_t[n]+G2g(G2_2[2],k)*xyy_t[n]+G2g(G2_2[3],k)*yyy_t[n];
    }
    for(int m1=0;m1<21;++m1) for(int m2=0;m2<21;++m2){
        int p=F_OF_MM[m1][m2];
        dxf[p]-=G3q(G1_1[0],m1)*dxq[m2]+G3q(G1_1[1],m1)*dyq[m2]+G2q(G1_3[0],m1)*xx_q[m2]+G2q(G1_3[1],m1)*xy_q[m2]+G2q(G1_3[2],m1)*yy_q[m2];
        dyf[p]-=G3q(G2_1[0],m1)*dxq[m2]+G3q(G2_1[1],m1)*dyq[m2]+G2q(G2_3[0],m1)*xx_q[m2]+G2q(G2_3[1],m1)*xy_q[m2]+G2q(G2_3[2],m1)*yy_q[m2];
    }
    for(int k=0;k<6;++k) ret.sens[k]=max(ret.sens[k], max(abs(dxq[QIDX[k][k]]), abs(dyq[QIDX[k][k]])));

    auto cnorm_up = [](const complex<double>& z) -> double {
        return sqrt_up(add_up(mul_up(z.real(), z.real()), mul_up(z.imag(), z.imag())));
    };
    double x1=0, x2=0, x3=0, x4=0, y1=0, y2=0, y3=0, y4=0;
    for(int k=0;k<6;++k)   { x1=add_up(x1, cnorm_up(dxg[k])); y1=add_up(y1, cnorm_up(dyg[k])); }
    for(int m=0;m<21;++m)  { x2=add_up(x2, cnorm_up(dxq[m])); y2=add_up(y2, cnorm_up(dyq[m])); }
    for(int n=0;n<56;++n)  { x3=add_up(x3, cnorm_up(dxt[n])); y3=add_up(y3, cnorm_up(dyt[n])); }
    for(int p=0;p<126;++p) { x4=add_up(x4, cnorm_up(dxf[p])); y4=add_up(y4, cnorm_up(dyf[p])); }
    double rdx = add_up(add_up(x1, x2), add_up(x3, x4));
    double rdy = add_up(add_up(y1, y2), add_up(y3, y4));
    if (!(isfinite(rdx) && isfinite(rdy) && rdx <= 1.5 && rdy <= 1.5)) {
        ret.score = (isfinite(rdx) && isfinite(rdy)) ? max(rdx, rdy) : 1e9;
        return ret;
    }
    double rxp[5]={1.0, rdx, mul_up(rdx,rdx), 0, 0}; rxp[3]=mul_up(rxp[2],rdx); rxp[4]=mul_up(rxp[2],rxp[2]);
    double ryp[5]={1.0, rdy, mul_up(rdy,rdy), 0, 0}; ryp[3]=mul_up(ryp[2],rdy); ryp[4]=mul_up(ryp[2],ryp[2]);

    auto pmul5 = [](const double A[6], const double B[6], double C[6]) {
        for(int d=0;d<6;++d) C[d]=0.0;
        for(int i=0;i<6;++i){ if(A[i]==0.0)continue; for(int j=0;j<6;++j){ if(B[j]==0.0)continue; int k=(i+j>=5)?5:(i+j); C[k]=add_up(C[k], mul_up(A[i],B[j])); } }
    };
    double Xn[6]={0,x1,x2,x3,x4,0}, Yn[6]={0,y1,y2,y3,y4,0};
    double XX[6], XY[6], YY[6], XXX[6], XXY[6], XYY[6], YYY[6], X4n[6], X3Yn[6], X2Y2n[6], XY3n[6], Y4n[6];
    pmul5(Xn,Xn,XX); pmul5(Xn,Yn,XY); pmul5(Yn,Yn,YY);
    pmul5(XX,Xn,XXX); pmul5(XX,Yn,XXY); pmul5(YY,Xn,XYY); pmul5(YY,Yn,YYY);
    pmul5(XX,XX,X4n); pmul5(XXX,Yn,X3Yn); pmul5(XX,YY,X2Y2n); pmul5(Xn,YYY,XY3n); pmul5(YY,YY,Y4n);

    auto eval_G0_alg = [&](int comp, const CTM4& G40, const CTM3 G1[2], const CTM2 G3[3], const CTM2 G2[4],
                           const complex<double> Gc[5][5], const CIv Gr[5][5]) -> double {
        auto rem_abs = [](const Iv& rr, const Iv& ri) {
            double a=rr.abs_hi(), b=ri.abs_hi();
            return sqrt_up(add_up(mul_up(a,a), mul_up(b,b)));
        };
        auto lin_norm = [](const double* gr, const double* gi) {
            double s=0; for(int k=0;k<6;++k) s=add_up(s, sqrt_up(add_up(mul_up(gr[k],gr[k]), mul_up(gi[k],gi[k])))); return s;
        };
        double c0_abs = cnorm_up(Gc[0][0]);
        double mx_re = (comp==0) ? max(fabs(sub_dn(Gc[1][0].real(),1.0)), fabs(sub_up(Gc[1][0].real(),1.0))) : fabs(Gc[1][0].real());
        double my_re = (comp==1) ? max(fabs(sub_dn(Gc[0][1].real(),1.0)), fabs(sub_up(Gc[0][1].real(),1.0))) : fabs(Gc[0][1].real());
        double mis_x_a = sqrt_up(add_up(mul_up(mx_re,mx_re), mul_up(Gc[1][0].imag(),Gc[1][0].imag())));
        double mis_y_a = sqrt_up(add_up(mul_up(my_re,my_re), mul_up(Gc[0][1].imag(),Gc[0][1].imag())));
        double lin_mis = add_up(mul_up(mis_x_a, rdx), mul_up(mis_y_a, rdy));

        double rem_sum = rem_abs(G40.re.rem, G40.im.rem);
        double tail_sum = 0.0;
        double s_234 = add_up(add_up(add_up(x2, x3), x4), add_up(add_up(y2, y3), y4));
        s_234 = add_up(s_234, add_up(avx_chypot_sum_up(G40.re.q, G40.im.q, 24),
                              add_up(avx_chypot_sum_up(G40.re.t, G40.im.t, 56),
                                     avx_chypot_sum_up(G40.re.f, G40.im.f, 128))));

        auto acc_poly = [&](const double Pn[6], const double Mn[6]) {
            double Pr[6]; pmul5(Pn, Mn, Pr);
            tail_sum = add_up(tail_sum, Pr[5]);
            s_234 = add_up(s_234, add_up(add_up(Pr[2], Pr[3]), Pr[4]));
        };
        {
            double P1x[6]={0, lin_norm(G1[0].re.g,G1[0].im.g), avx_chypot_sum_up(G1[0].re.q,G1[0].im.q,24), avx_chypot_sum_up(G1[0].re.t,G1[0].im.t,56), 0, 0};
            double P1y[6]={0, lin_norm(G1[1].re.g,G1[1].im.g), avx_chypot_sum_up(G1[1].re.q,G1[1].im.q,24), avx_chypot_sum_up(G1[1].re.t,G1[1].im.t,56), 0, 0};
            acc_poly(P1x, Xn); acc_poly(P1y, Yn);
            rem_sum = add_up(rem_sum, add_up(mul_up(rem_abs(G1[0].re.rem,G1[0].im.rem), rdx),
                                             mul_up(rem_abs(G1[1].re.rem,G1[1].im.rem), rdy)));
        }
        const double* M2[3] = {XX, XY, YY};
        double r2[3] = {rxp[2], mul_up(rdx, rdy), ryp[2]};
        for(int idx=0;idx<3;++idx){
            double P2[6]={cnorm_up({G3[idx].re.c,G3[idx].im.c}), lin_norm(G3[idx].re.g,G3[idx].im.g), avx_chypot_sum_up(G3[idx].re.q,G3[idx].im.q,24), 0, 0, 0};
            acc_poly(P2, M2[idx]);
            rem_sum = add_up(rem_sum, mul_up(rem_abs(G3[idx].re.rem,G3[idx].im.rem), r2[idx]));
        }
        const double* M3[4] = {XXX, XXY, XYY, YYY};
        double r3[4] = {rxp[3], mul_up(rxp[2],rdy), mul_up(rdx,ryp[2]), ryp[3]};
        for(int idx=0;idx<4;++idx){
            double P3[6]={cnorm_up({G2[idx].re.c,G2[idx].im.c}), lin_norm(G2[idx].re.g,G2[idx].im.g), avx_chypot_sum_up(G2[idx].re.q,G2[idx].im.q,24), 0, 0, 0};
            acc_poly(P3, M3[idx]);
            rem_sum = add_up(rem_sum, mul_up(rem_abs(G2[idx].re.rem,G2[idx].im.rem), r3[idx]));
        }
        const double* M4[5] = {X4n, X3Yn, X2Y2n, XY3n, Y4n};
        const int a4[5]={4,3,2,1,0}, b4[5]={0,1,2,3,4};
        for(int idx=0;idx<5;++idx){
            int a=a4[idx], b=b4[idx];
            double c4a = cnorm_up(Gc[a][b]);
            tail_sum = add_up(tail_sum, mul_up(c4a, M4[idx][5]));
            s_234 = add_up(s_234, mul_up(c4a, M4[idx][4]));
            CIv diff(Gr[a][b].re - Iv(Gc[a][b].real()), Gr[a][b].im - Iv(Gc[a][b].imag()));
            rem_sum = add_up(rem_sum, mul_up(diff.abs_hi(), mul_up(rxp[a], ryp[b])));
        }
        double rr = 0.0;
        for(int a=0;a<5;++a) for(int b=0;b<5;++b) if(!(a>2&&b>2) && a+b>=5)
            rr = add_up(rr, mul_up(Gr[a][b].abs_hi(), mul_up(rxp[a], ryp[b])));
        static constexpr double GAMMA_FPS = 1.0e-13;
        double fp_err = add_up(mul_up(GAMMA_FPS, s_234), 1.0e-290);
        double tot = add_up(add_up(c0_abs, lin_mis), add_up(add_up(rem_sum, tail_sum), add_up(rr, fp_err)));
        return (tot < 1e100) ? tot : 1e300;
    };

    double g1_abs = eval_G0_alg(0, G1_40, G1_1, G1_3, G1_2, G1_c, G1r);
    if (g1_abs > 0.70) { ret.score = mul_up(5.0, g1_abs); return ret; }
    double g2_abs = eval_G0_alg(1, G2_40, G2_1, G2_3, G2_2, G2_c, G2r);
    double g_hi = max(g1_abs, g2_abs);
    if (g_hi > 0.70) { ret.score = mul_up(5.0, g_hi); return ret; }

    // TM3 Jacobian built DIRECTLY from fps arrays (ZERO CTM4 multiplies!)
    CTM3 dx_3, dy_3;
    for(int k=0;k<6;++k)  { dx_3.re.g[k]=dxg[k].real(); dx_3.im.g[k]=dxg[k].imag(); dy_3.re.g[k]=dyg[k].real(); dy_3.im.g[k]=dyg[k].imag(); }
    for(int m=0;m<21;++m) { dx_3.re.q[m]=dxq[m].real(); dx_3.im.q[m]=dxq[m].imag(); dy_3.re.q[m]=dyq[m].real(); dy_3.im.q[m]=dyq[m].imag(); }
    for(int n=0;n<56;++n) { dx_3.re.t[n]=dxt[n].real(); dx_3.im.t[n]=dxt[n].imag(); dy_3.re.t[n]=dyt[n].real(); dy_3.im.t[n]=dyt[n].imag(); }
    dx_3.re.rem = Iv(-x4, x4); dx_3.im.rem = Iv(-x4, x4);
    dy_3.re.rem = Iv(-y4, y4); dy_3.im.rem = Iv(-y4, y4);

    auto make_deg23_ctm3 = [&](const complex<double> qarr[21], const complex<double> tarr[56], const double M[6]) -> CTM3 {
        CTM3 r;
        for(int m=0;m<21;++m){ r.re.q[m]=qarr[m].real(); r.im.q[m]=qarr[m].imag(); }
        for(int n=0;n<56;++n){ r.re.t[n]=tarr[n].real(); r.im.t[n]=tarr[n].imag(); }
        double err = add_up(add_up(M[4], M[5]), add_up(mul_up(1.0e-13, add_up(M[2], M[3])), 1.0e-290));
        if (!(err < 1e100)) err = HUGE_VAL;
        r.re.rem = Iv(-err, err); r.im.rem = Iv(-err, err); return r;
    };
    auto make_deg3_ctm3 = [&](const complex<double> tarr[56], const double M[6]) -> CTM3 {
        CTM3 r;
        for(int n=0;n<56;++n){ r.re.t[n]=tarr[n].real(); r.im.t[n]=tarr[n].imag(); }
        double err = add_up(add_up(M[4], M[5]), add_up(mul_up(1.0e-13, M[3]), 1.0e-290));
        if (!(err < 1e100)) err = HUGE_VAL;
        r.re.rem = Iv(-err, err); r.im.rem = Iv(-err, err); return r;
    };
    CTM3 dx2_3=make_deg23_ctm3(xx_q,xx_t,XX), dxdy_3=make_deg23_ctm3(xy_q,xy_t,XY), dy2_3=make_deg23_ctm3(yy_q,yy_t,YY);
    CTM3 dx3_3=make_deg3_ctm3(xxx_t,XXX), dx2y_3=make_deg3_ctm3(xxy_t,XXY), dxy2_3=make_deg3_ctm3(xyy_t,XYY), dy3_3=make_deg3_ctm3(yyy_t,YYY);

    auto eval_Gx_tm3 = [&](const CTM3 G1[2], const CTM2 G3[3], const CTM2 G2[4], const complex<double> Gc[5][5], const CIv Gr[5][5]) {
        CTM3 s = G1[0] + cmul3_tm2_c0(2.0*G3[0], dx_3) + cmul3_tm2_c0(G3[1], dy_3)
               + cmul3_tm2_cg0(3.0*G2[0], dx2_3) + cmul3_tm2_cg0(2.0*G2[1], dxdy_3) + cmul3_tm2_cg0(G2[2], dy2_3)
               + cmul3_c0_tonly(4.0*Gc[4][0], 4.0*Gr[4][0], dx3_3) + cmul3_c0_tonly(3.0*Gc[3][1], 3.0*Gr[3][1], dx2y_3)
               + cmul3_c0_tonly(2.0*Gc[2][2], 2.0*Gr[2][2], dxy2_3) + cmul3_c0_tonly(Gc[1][3], Gr[1][3], dy3_3);
        double rr = 0.0;
        for(int a=1;a<5;++a) for(int b=0;b<5;++b) if(!(a>2&&b>2) && a+b>=5)
            rr = add_up(rr, mul_up(mul_up((double)a, Gr[a][b].abs_hi()), mul_up(rxp[a-1], ryp[b])));
        s.re.rem=s.re.rem+Iv(-rr,rr); s.im.rem=s.im.rem+Iv(-rr,rr); return s;
    };
    auto eval_Gy_tm3 = [&](const CTM3 G1[2], const CTM2 G3[3], const CTM2 G2[4], const complex<double> Gc[5][5], const CIv Gr[5][5]) {
        CTM3 s = G1[1] + cmul3_tm2_c0(G3[1], dx_3) + cmul3_tm2_c0(2.0*G3[2], dy_3)
               + cmul3_tm2_cg0(G2[1], dx2_3) + cmul3_tm2_cg0(2.0*G2[2], dxdy_3) + cmul3_tm2_cg0(3.0*G2[3], dy2_3)
               + cmul3_c0_tonly(Gc[3][1], Gr[3][1], dx3_3) + cmul3_c0_tonly(2.0*Gc[2][2], 2.0*Gr[2][2], dx2y_3)
               + cmul3_c0_tonly(3.0*Gc[1][3], 3.0*Gr[1][3], dxy2_3) + cmul3_c0_tonly(4.0*Gc[0][4], 4.0*Gr[0][4], dy3_3);
        double rr = 0.0;
        for(int a=0;a<5;++a) for(int b=1;b<5;++b) if(!(a>2&&b>2) && a+b>=5)
            rr = add_up(rr, mul_up(mul_up((double)b, Gr[a][b].abs_hi()), mul_up(rxp[a], ryp[b-1])));
        s.re.rem=s.re.rem+Iv(-rr,rr); s.im.rem=s.im.rem+Iv(-rr,rr); return s;
    };
    CTM3 g1x=eval_Gx_tm3(G1_1,G1_3,G1_2,G1_c,G1r), g1y=eval_Gy_tm3(G1_1,G1_3,G1_2,G1_c,G1r);
    CTM3 g2x=eval_Gx_tm3(G2_1,G2_3,G2_2,G2_c,G2r), g2y=eval_Gy_tm3(G2_1,G2_3,G2_2,G2_c,G2r);
    for(int k=0;k<6;++k) {
        double jsn = max(hypot(g1x.re.g[k],g1x.im.g[k])+hypot(g1y.re.g[k],g1y.im.g[k]),
                         hypot(g2x.re.g[k],g2x.im.g[k])+hypot(g2y.re.g[k],g2y.im.g[k]));
        ret.sens[k] = max(ret.sens[k], 0.35 * jsn);
    }

    // TM2 B2
    CTM2 dx_2, dy_2;
    for(int k=0;k<6;++k)  { dx_2.re.g[k]=dxg[k].real(); dx_2.im.g[k]=dxg[k].imag(); dy_2.re.g[k]=dyg[k].real(); dy_2.im.g[k]=dyg[k].imag(); }
    for(int m=0;m<21;++m) { dx_2.re.q[m]=dxq[m].real(); dx_2.im.q[m]=dxq[m].imag(); dy_2.re.q[m]=dyq[m].real(); dy_2.im.q[m]=dyq[m].imag(); }
    double x34 = add_up(x3, x4), y34 = add_up(y3, y4);
    dx_2.re.rem = Iv(-x34, x34); dx_2.im.rem = Iv(-x34, x34);
    dy_2.re.rem = Iv(-y34, y34); dy_2.im.rem = Iv(-y34, y34);
    auto eval_B2_tm2 = [&](const CTM2 G3[3], const CTM2 G2[4], const CIv Gr[5][5], int da, int db) {
        CTM2 s; double rr=0.0;
        if (da==2 && db==0) {
            s = G3[0] + (3.0*G2[0])*dx_2 + G2[1]*dy_2;
            rr = add_up(add_up(mul_up(6.0,mul_up(Gr[4][0].abs_hi(),rxp[2])), mul_up(3.0,mul_up(Gr[3][1].abs_hi(),mul_up(rdx,rdy)))),
                        add_up(mul_up(Gr[2][2].abs_hi(),ryp[2]), add_up(mul_up(6.0,mul_up(Gr[4][1].abs_hi(),mul_up(rxp[2],rdy))),
                        add_up(mul_up(3.0,mul_up(Gr[3][2].abs_hi(),mul_up(rdx,ryp[2]))), mul_up(6.0,mul_up(Gr[4][2].abs_hi(),mul_up(rxp[2],ryp[2])))))));
        } else if (da==1 && db==1) {
            s = G3[1] + (2.0*G2[1])*dx_2 + (2.0*G2[2])*dy_2;
            rr = add_up(add_up(mul_up(3.0,mul_up(Gr[3][1].abs_hi(),rxp[2])), mul_up(4.0,mul_up(Gr[2][2].abs_hi(),mul_up(rdx,rdy)))),
                        add_up(mul_up(3.0,mul_up(Gr[1][3].abs_hi(),ryp[2])), add_up(mul_up(4.0,mul_up(Gr[4][1].abs_hi(),rxp[3])),
                        add_up(mul_up(6.0,mul_up(Gr[3][2].abs_hi(),mul_up(rxp[2],rdy))), add_up(mul_up(6.0,mul_up(Gr[2][3].abs_hi(),mul_up(rdx,ryp[2]))),
                        add_up(mul_up(4.0,mul_up(Gr[1][4].abs_hi(),ryp[3])), add_up(mul_up(8.0,mul_up(Gr[4][2].abs_hi(),mul_up(rxp[3],rdy))),
                               mul_up(8.0,mul_up(Gr[2][4].abs_hi(),mul_up(rdx,ryp[3]))))))))));
        } else {
            s = G3[2] + G2[2]*dx_2 + (3.0*G2[3])*dy_2;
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
            Xout = CTM4(x0.real(), x0.imag()); Yout = CTM4(y0.real(), y0.imag());
            for(int k=0;k<6;++k)   { Xout.re.g[k]=dxg[k].real(); Xout.im.g[k]=dxg[k].imag(); Yout.re.g[k]=dyg[k].real(); Yout.im.g[k]=dyg[k].imag(); }
            for(int m=0;m<21;++m)  { Xout.re.q[m]=dxq[m].real(); Xout.im.q[m]=dxq[m].imag(); Yout.re.q[m]=dyq[m].real(); Yout.im.q[m]=dyq[m].imag(); }
            for(int n=0;n<56;++n)  { Xout.re.t[n]=dxt[n].real(); Xout.im.t[n]=dxt[n].imag(); Yout.re.t[n]=dyt[n].real(); Yout.im.t[n]=dyt[n].imag(); }
            for(int p=0;p<126;++p) { Xout.re.f[p]=dxf[p].real(); Xout.im.f[p]=dxf[p].imag(); Yout.re.f[p]=dyf[p].real(); Yout.im.f[p]=dyf[p].imag(); }
            Xout.re.rem=Iv(-rx,rx); Xout.im.rem=Iv(-rx,rx);
            Yout.re.rem=Iv(-ry,ry); Yout.im.rem=Iv(-ry,ry);
            if(Xout.im.range().contains_zero() && Yout.im.range().contains_zero()) { saw_real = true; continue; }
            CTM2 X2_c=trunc_ctm2(Xout), Y2_c=trunc_ctm2(Yout);
            CTM2 q1_t=(c1==0)?(CTM2(trunc_tm2(S.op_e1))+CTM2(trunc_tm2(S.om_e1))*(X2_c*X2_c))
                             :(CTM2(trunc_tm2(S.om_e1))+CTM2(trunc_tm2(S.op_e1))*(X2_c*X2_c));
            CTM2 q2_t=(c2==0)?(CTM2(trunc_tm2(S.c2m))+CTM2(trunc_tm2(S.mu))*(Y2_c*Y2_c))
                             :(CTM2(trunc_tm2(S.mu))+CTM2(trunc_tm2(S.c2m))*(Y2_c*Y2_c));
            CIv q1v=q1_t.range(), q2v=q2_t.range();
            if((!q1v.re.contains_zero()||!q1v.im.contains_zero()) && (!q2v.re.contains_zero()||!q2v.im.contains_zero())) {
                ret.ok=true; ret.score=0.0; return true;
            } else {
                saw_bp = true; continue;
            }
        }
        if (saw_bp) { ret.score = 1e8; for(int k=0;k<6;++k) ret.sens[k]=0.0; }
        else if (saw_real) { ret.score = max(ret.score, 25.0); }
        return false;
    };

    // Tier 1: M = I (TM3!)
    {
        CTM2 MI[2][2]={{CTM2(1.0),CTM2(0.0)},{CTM2(0.0),CTM2(1.0)}};
        if (try_cert((CTM3(1.0)-g1x).abs_hi(), g1y.abs_hi(), g2x.abs_hi(), (CTM3(1.0)-g2y).abs_hi(), MI)) return ret;
    }
    // Tier 2: M = M1 (TM3 specialized cmul3_lin_gen!)
    CTM3 M1[2][2]={{CTM3(1.0),CTM3(0.0)},{CTM3(0.0),CTM3(1.0)}};
    for(int k=0;k<6;++k){
        M1[0][0].re.g[k]=-g1x.re.g[k]; M1[0][0].im.g[k]=-g1x.im.g[k]; M1[0][1].re.g[k]=-g1y.re.g[k]; M1[0][1].im.g[k]=-g1y.im.g[k];
        M1[1][0].re.g[k]=-g2x.re.g[k]; M1[1][0].im.g[k]=-g2x.im.g[k]; M1[1][1].re.g[k]=-g2y.re.g[k]; M1[1][1].im.g[k]=-g2y.im.g[k];
    }
    CTM3 E11=cmul3_lin_gen(M1[0][0],g1x)+cmul3_lin_gen(M1[0][1],g2x), E12=cmul3_lin_gen(M1[0][0],g1y)+cmul3_lin_gen(M1[0][1],g2y);
    CTM3 E21=cmul3_lin_gen(M1[1][0],g1x)+cmul3_lin_gen(M1[1][1],g2x), E22=cmul3_lin_gen(M1[1][0],g1y)+cmul3_lin_gen(M1[1][1],g2y);
    {
        CTM2 M1_2[2][2]={{trunc_ctm2_from_3(M1[0][0]),trunc_ctm2_from_3(M1[0][1])},{trunc_ctm2_from_3(M1[1][0]),trunc_ctm2_from_3(M1[1][1])}};
        if (try_cert((CTM3(1.0)-E11).abs_hi(), E12.abs_hi(), E21.abs_hi(), (CTM3(1.0)-E22).abs_hi(), M1_2)) return ret;
    }
    // Tier 3: M = M2 (TM3!)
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
        double sm = 0.0, mx = 0.0;
        for(int k=0;k<6;++k){ sm += ret.sens[k]; mx = max(mx, ret.sens[k]); }
        if (mx > 1e-12) ret.score *= (0.4 + 0.6 * (sm / mx));
    }
    return ret;
}

struct Hint { int c1, c2; complex<double> x0, y0; };
vector<Hint> find_c1_roots(double d, double mu, double e1, double alpha, double cI, double beta, double mu_lo) {
    double d_orig=d, mu_orig=mu, e1_orig=e1; d = max(0.02, d); mu = max(0.02, mu); e1 = min(0.995, max(0.02, e1)); alpha += 1e-5; beta += 1.3e-5; cI = min(0.999, max(5e-3, cI));
    double hp=0.5*(1.0+cI), hm=0.5*(1.0-cI);
    double Px=hp*cos(alpha)+hm*cos(beta), Py=hp*sin(alpha)+hm*sin(beta);
    double Qx=hm*sin(beta)-hp*sin(alpha), Qy=hp*cos(alpha)-hm*cos(beta);
    double d2=d*d, e2=max(0.02, 1.0-mu*d2), b1=sqrt(max(1e-14,1.0-e1*e1)), b2=sqrt(max(1e-14,1.0-e2*e2));
    double a2_rat = d2*(1.0-e1*e1)/max(1e-12, 1.0-e2*e2);
    auto eval_H=[&](complex<double> z){
        complex<double> zi=1.0/z, cu=0.5*(z+zi), su=complex<double>(0,-0.5)*(z-zi);
        complex<double> At=-Px*su+b1*Py*cu, Bt=b2*(-Qx*su+b1*Qy*cu), C=-a2_rat*e2*At-e1*su+e1*e1*su*cu;
        complex<double> Ds=(a2_rat*e2-e1*Px)+Px*cu+b1*Py*su, Dc=b2*(e1*Qx-Qx*cu-b1*Qy*su);
        double E0t=-e2*e2, a22=a2_rat*a2_rat; complex<double> KA=C*C-a22*At*At, KB=C*C-a22*Bt*Bt, z2=z*z, z4=z2*z2;
        return (z4*z4)*(E0t*E0t*KA*KB-2.0*E0t*C*(Bt*Dc*KB+At*Ds*KA)+(At*At+Bt*Bt)*(KB*Dc*Dc+KA*Ds*Ds+2.0*a22*At*Bt*Dc*Ds));
    };
    static const struct Dft32Tab {
        double c[32], s[32];
        Dft32Tab() { for(int k=0;k<32;++k){ double th=TWO_PI_D*k/32.0; c[k]=cos(th); s[k]=sin(th); } }
    } dft32;
    constexpr int N=32; complex<double> vals[N], cs[17];
    for(int k=0;k<N;++k) vals[k]=eval_H({dft32.c[k], dft32.s[k]});
    for(int j=0;j<=16;++j){complex<double> s=0; for(int k=0;k<N;++k){int idx=(j*k)&31; s+=vals[k]*complex<double>(dft32.c[idx], -dft32.s[idx]);} cs[j]=s*(1.0/32.0);}
    complex<double> c[17], rs[16]; for(int j=0;j<=16;++j) c[j]=cs[j]/cs[16];
    for(int k=0;k<16;++k){double a=TWO_PI_D*(k+0.137)/16.0, rr=0.7+0.35*(k%3); rs[k]={rr*cos(a),rr*sin(a)};}
    for(int it=0;it<90;++it){
        double md=0;
        for(int i=0;i<16;++i){
            complex<double> z=rs[i], pv=c[16], dpv=0; for(int m=15;m>=0;--m){dpv=dpv*z+pv; pv=pv*z+c[m];}
            if(abs(pv)<1e-14) continue; complex<double> sm=0; for(int j=0;j<16;++j) if(j!=i) sm+=1.0/(z-rs[j]);
            complex<double> dz=pv/(dpv-pv*sm); double rel=abs(dz)/max(1.0,abs(z)); if(rel>0.6) dz*=0.6/rel; rs[i]-=dz; md=max(md,rel);
        }
        if(md<1e-11) break;
    }
    vector<Hint> out; double k1=sqrt((1.0+e1)/(1.0-e1)), k2=sqrt((1.0+e2)/max(1e-14,1.0-e2));
    for(int k=0;k<16;++k){
        complex<double> z1=rs[k]; if(abs(z1)>1.006||abs(z1)<1e-6) continue;
        complex<double> z1i=1.0/z1, cu=0.5*(z1+z1i), su=complex<double>(0,-0.5)*(z1-z1i);
        complex<double> A=a2_rat*(-Px*su+b1*Py*cu), B=a2_rat*b2*(-Qx*su+b1*Qy*cu), C=-e2*A-e1*su+e1*e1*su*cu;
        complex<double> qa=A-complex<double>(0,1)*B, qb=2.0*C, qc=A+complex<double>(0,1)*B, disc=sqrt(qb*qb-4.0*qa*qc);
        complex<double> z2s[2]={(-qb+disc)/(2.0*qa), (-qb-disc)/(2.0*qa)};
        auto f2e=[&](complex<double> z2){
            complex<double> cv=0.5*(z2+1.0/z2), sv=complex<double>(0,-0.5)*(z2-1.0/z2);
            complex<double> Ds=(a2_rat*e2-e1*Px)+Px*cu+b1*Py*su, Dc=b2*(e1*Qx-Qx*cu-b1*Qy*su);
            return abs(-a2_rat*e2*e2*sv*cv+Ds*sv+Dc*cv)/(1.0+abs(z2)*abs(z2)+1.0/(abs(z2)*abs(z2)+1e-12));
        };
        complex<double> z2=(f2e(z2s[0])<f2e(z2s[1]))?z2s[0]:z2s[1];
        complex<double> t1=k1*complex<double>(0,-1)*(z1-1.0)/(z1+1.0), s2=d*k2*complex<double>(0,-1)*(z2-1.0)/(z2+1.0);
        if (!isfinite(t1.real())||!isfinite(t1.imag())||!isfinite(s2.real())||!isfinite(s2.imag())) continue;
        if (abs(t1.imag()) < 1e-4 && abs(s2.imag()) < 1e-4) continue;
        if (abs(s2) > 1e12) s2 = 1e12;
        int c1=(abs(t1)>1.0)?1:0, c2=(abs(s2)>1.0)?1:0;
        out.push_back({c1, c2, c1?(1.0/t1):t1, c2?(1.0/s2):s2});
    }
    if (d_orig < 0.15) {
        // Exact d=0 root (t1 = +i, s2 = 0)
        out.push_back({0, 0, {0.0, 1.0}, {0.0, 0.0}});
        // Exact factored d=0 quartic P4(t1) = -T_P(t1)*U1P(t1) + 2*e1*t1*(1+t1^2) = 0
        // (q1(t1) already factored out algebraically -> ZERO spurious base-point roots!)
        double al0 = alpha - 1e-5, be0 = beta - 1.3e-5;
        double hp0 = 0.5*(1.0 + cI), hm0 = 0.5*(1.0 - cI);
        double Px0 = hp0*cos(al0) + hm0*cos(be0), Py0 = hp0*sin(al0) + hm0*sin(be0);
        double op0 = 1.0 + e1_orig, om0 = 1.0 - e1_orig;
        double TP[3]  = {op0*Py0, -2.0*Px0, -om0*Py0};
        double U1P0[3]= {Px0, 2.0*Py0, -Px0};
        double P4[5]{};
        for(int i=0;i<3;++i) for(int j=0;j<3;++j) P4[i+j] -= TP[i]*U1P0[j];
        P4[1] += 2.0*e1_orig; P4[3] += 2.0*e1_orig;
        // Strip near-zero leading/trailing terms (e.g. Px0==0 gives t1=0 and t1=inf roots cleanly!)
        int hi = 4; while(hi > 0 && fabs(P4[hi]) < 1e-11) --hi;
        int lo = 0; while(lo < hi && fabs(P4[lo]) < 1e-11) ++lo;
        int deg = hi - lo;
        vector<complex<double>> t1s;
        if (lo > 0) t1s.push_back(0.0);
        if (deg >= 1) {
            complex<double> cp[5], r4[4];
            for(int i=0;i<=deg;++i) cp[i] = P4[lo+i] / P4[hi];
            for(int k=0;k<deg;++k){ double a=TWO_PI_D*(k+0.137)/deg; r4[k]={0.85*cos(a), 0.85*sin(a)}; }
            for(int it=0;it<50;++it){
                double md=0;
                for(int i=0;i<deg;++i){
                    complex<double> z=r4[i], pv=cp[deg], dpv=0;
                    for(int m=deg-1;m>=0;--m){ dpv=dpv*z+pv; pv=pv*z+cp[m]; }
                    if(abs(pv)<1e-14) continue;
                    complex<double> sm=0; for(int j=0;j<deg;++j) if(j!=i && abs(z-r4[j])>1e-14) sm+=1.0/(z-r4[j]);
                    complex<double> dz=pv/(dpv-pv*sm); r4[i]-=dz; md=max(md, abs(dz)/max(1.0,abs(z)));
                }
                if(md<1e-11) break;
            }
            for(int k=0;k<deg;++k) t1s.push_back(r4[k]);
        }
        // Also seed the exact d=0, y=1/s2=0 (c2=1) aphelion quartic Q4(t1) ONLY when mu_lo > 0 (otherwise q2=mu contains 0)!
        if (mu_lo > 0.0) {
            double Q4[5] = { -op0*op0*Py0, 2.0*(op0*Px0 - e1_orig*mu_orig), 0.0, 2.0*(om0*Px0 - e1_orig*mu_orig), om0*om0*Py0 };
            int qhi = 4; while(qhi > 0 && fabs(Q4[qhi]) < 1e-13) --qhi;
            int qlo = 0; while(qlo < qhi && fabs(Q4[qlo]) < 1e-13) ++qlo;
            int qdeg = qhi - qlo;
            if (qdeg >= 1) {
                complex<double> cp[5], r4[4];
                for(int i=0;i<=qdeg;++i) cp[i] = Q4[qlo+i] / Q4[qhi];
                for(int k=0;k<qdeg;++k){ double a=TWO_PI_D*(k+0.137)/qdeg; r4[k]={0.85*cos(a), 0.85*sin(a)}; }
                for(int it=0;it<60;++it){
                    double md=0;
                    for(int i=0;i<qdeg;++i){
                        complex<double> z=r4[i], pv=cp[qdeg], dpv=0;
                        for(int m=qdeg-1;m>=0;--m){ dpv=dpv*z+pv; pv=pv*z+cp[m]; }
                        if(abs(pv)<1e-14) continue;
                        complex<double> sm=0; for(int j=0;j<qdeg;++j) if(j!=i && abs(z-r4[j])>1e-14) sm+=1.0/(z-r4[j]);
                        complex<double> dz=pv/(dpv-pv*sm); r4[i]-=dz; md=max(md, abs(dz)/max(1.0,abs(z)));
                    }
                    if(md<1e-11) break;
                }
                for(int k=0;k<qdeg;++k){
                    complex<double> t1 = r4[k];
                    if (t1.imag() < 1e-4) continue;
                    int c1 = (abs(t1) > 1.0) ? 1 : 0;
                    complex<double> x = c1 ? (1.0/t1) : t1;
                    out.push_back({c1, 1, x, {0.0, 0.0}});
                }
            }
        }
        for(auto t1 : t1s){
            if (t1.imag() < -1e-4) continue;
            int c1 = (abs(t1) > 1.0) ? 1 : 0;
            complex<double> x = c1 ? (1.0/t1) : t1;
            complex<double> u1p = c1 ? (Px0*x*x + 2.0*Py0*x - Px0) : (Px0 + 2.0*Py0*x - Px0*x*x);
            complex<double> q1v = c1 ? (op0*x*x + om0) : (op0 + om0*x*x);
            if (abs(q1v) < 0.02) continue;
            complex<double> den = mu_orig*u1p + q1v;
            if (abs(den) < 1e-10) continue;
            complex<double> s2 = sqrt(-2.0*u1p / den);
            if (!isfinite(s2.real()) || !isfinite(s2.imag()) || abs(s2) > 30.0) continue;
            if (abs(x.imag()) < 1e-4 && abs(s2.imag()) < 1e-4) continue;
            int c2 = (abs(s2) > 1.0) ? 1 : 0;
            out.push_back({c1, c2, x, c2 ? (1.0/s2) : s2});
            if (abs(x.imag()) > 1e-4 && abs(s2.real()) > 1e-4) {
                complex<double> ms2 = -s2;
                out.push_back({c1, c2, x, c2 ? (1.0/ms2) : ms2});
            }
        }
    }
    return out;
}


// Exact 2D Rouche certificate at (t1 = +i, s2 = 0) for the (d -> 0, Pxy -> 0) corner!
// Step 1: On |t1 - i| = r1, |s2| <= r2, prove |F1 - F1_0| < |F1_0| where F1_0 = -2*e1*t1*(1+t1^2)*(c2m + mu*s2^2),
//         which has a unique simple root at t1 = +i in D(i, r1) (since r1 < 1). Thus t1 = phi(s2) in D(i, r1) uniquely!
// Step 2: On |s2| = r2, |t1 - i| <= r1, prove |F2 - (-2*e2*q1(t1)*s2^3)| < |-2*e2*q1(t1)*s2^3| AND q1(t1) != 0, q2(s2) != 0!
//         Then by Rouche, F2(phi(s2), s2) has EXACTLY 3 zeros (with multiplicity) in D(0, r2) with Im(t1) > 1 - r1 > 0!
//         Together with their 3 conjugates in Im(t1) < 0, that certifies >= 6 non-real roots => <= 10 real roots (BOTH 8A & 8B)!
bool certify_d0_perp_anti(const SysC1_4& S, const Iv box[6]) {
    if (box[0].hi > 0.12) return false;
    // Quick check that box is near Pxy = 0 (otherwise skip immediately!)
    Iv c2mr = S.c2m.range(), mur = S.mu.range(), e1r = S.e1.range(), e2r = S.e2.range();
    Iv opr = S.op_e1.range(), omr = S.om_e1.range();
    if (e1r.lo <= 0.0 || e2r.lo <= 0.0) return false;

    double r2_cands[6] = {0.35, 0.55, 0.85, 1.25, 1.75, 0.20};
    for (double r2 : r2_cands) {
        // Check q2(s2) = c2m + mu*s2^2 != 0 on |s2| <= r2
        double q2_lo = sub_dn(c2mr.lo, mul_up(mur.hi, mul_up(r2, r2)));
        if (q2_lo <= 0.0) continue;
        // Choose r1 so that q1(t1) = 2*e1 + (1-e1)*(t1^2+1) stays strictly away from 0 on |t1 - i| <= r1:
        // |t1^2 + 1| = |t1 - i|*|t1 + i| <= r1*(2 + r1). Need (1 - e1_lo)*r1*(2 + r1) < 1.5*e1_lo!
        double r1 = min(0.40, mul_dn(0.45, e1r.lo));
        if (r1 < 1e-4) continue;
        // Exact lower bound on |q1(t1)| for |t1 - i| <= r1:
        double q1_pert = mul_up(omr.hi, mul_up(r1, add_up(2.0, r1)));
        double q1_lo = sub_dn(mul_dn(2.0, e1r.lo), q1_pert);
        if (q1_lo <= 0.0) continue;

        // Step 1: Bound |F1_0| >= 2*e1_lo * (1 - r1) * r1 * (2 - r1) * q2_lo on |t1 - i| = r1, |s2| <= r2
        double f10_lo = mul_dn(mul_dn(2.0, e1r.lo), mul_dn(sub_dn(1.0, r1), mul_dn(r1, mul_dn(sub_dn(2.0, r1), q2_lo))));
        // Bound |F1 - F1_0| on |t1 - i| <= r1, |s2| <= r2!
        // Note: F1(t1, s2) - F1_0(t1, s2) = sum_{i=0..4, i!=2} (F1_rest[i][0] + F1[i][1]*s2 + F1_rest[i][2]*s2^2) * t1^i
        // where F1_rest is F1 with the -2*e1*c2m and -2*e1*mu terms removed!
        // Wait: even simpler! Evaluate F1(t1, s2) - F1_0(t1, s2) using exact Iv bounds on |t1| <= 1+r1 and |s2| <= r2!
        // Notice: F1_rest[i][0] = d^2*q1PT[i], F1_rest[i][1] = 2*d*q1QT[i], F1_rest[i][2] = -q1PT[i]!
        // Actually we can just reconstruct F1_rest from S.F1r by adding back 2*e1*c2m and 2*e1*mu on i=1,3 —
        // even better, use TM4 (S.F1[i][j] + ...) so cancellation of 2*e1*c2m is EXACT!
        double t1_hi = add_up(1.0, r1);
        double tp[5] = {1.0, t1_hi, mul_up(t1_hi,t1_hi), 0, 0}; tp[3]=mul_up(tp[2],t1_hi); tp[4]=mul_up(tp[2],tp[2]);
        double r2sq = mul_up(r2, r2);
        TM4 two_e1_c2m = 2.0*mul_lin_gen(S.e1, S.c2m), two_e1_mu = 2.0*mul_lin_gen(S.e1, S.mu);
        double f1p_hi = 0.0;
        for (int i=0; i<5; ++i) {
            if (i == 2) continue;
            Iv c0 = (i==1||i==3) ? (S.F1[i][0] + two_e1_c2m).range() : S.F1r[i][0];
            Iv c1 = S.F1r[i][1];
            Iv c2 = (i==1||i==3) ? (S.F1[i][2] + two_e1_mu).range()  : S.F1r[i][2];
            double row = add_up(c0.abs_hi(), add_up(mul_up(c1.abs_hi(), r2), mul_up(c2.abs_hi(), r2sq)));
            f1p_hi = add_up(f1p_hi, mul_up(row, tp[i]));
        }
        if (!(f1p_hi < f10_lo)) continue;

        // Step 2: On |s2| = r2, |t1 - i| <= r1:
        // Leading term of F2 is -2*e2*q1(t1)*s2^3: lower bound = 2 * e2_lo * q1_lo * r2^3
        double r2cb = mul_up(r2sq, r2), r2cb_dn = mul_dn(mul_dn(r2, r2), r2), r2q = mul_up(r2sq, r2sq);
        double f20_lo = mul_dn(mul_dn(2.0, e2r.lo), mul_dn(q1_lo, r2cb_dn));
        // Remainder of F2: j=0, 1, 4 directly from S.F2r, and for j=3 add back 2*e2*op (i=0) and 2*e2*om (i=2)!
        TM4 two_e2_op = 2.0*mul_lin_gen(S.op_e1, S.e2), two_e2_om = 2.0*mul_lin_gen(S.om_e1, S.e2);
        double f2p_hi = 0.0;
        for (int i=0; i<3; ++i) {
            Iv b0 = S.F2r[i][0], b1 = S.F2r[i][1], b4 = S.F2r[i][4];
            Iv b3 = (i==0) ? (S.F2[0][3] + two_e2_op).range() : ((i==2) ? (S.F2[2][3] + two_e2_om).range() : S.F2r[1][3]);
            double row = add_up(add_up(b0.abs_hi(), mul_up(b1.abs_hi(), r2)),
                                add_up(mul_up(b3.abs_hi(), r2cb), mul_up(b4.abs_hi(), r2q)));
            f2p_hi = add_up(f2p_hi, mul_up(row, tp[i]));
        }
        if (f2p_hi < f20_lo) return true;
    }
    return false;
}

// Exact polynomial (W, T) blow-up for small mu (a2 -> infinity, d -> 0):
//   z1 = eps * W,  eps = mu*(2 - mu*d^2)/(1 - e1^2),  tan((v - pi)/2) = b2 * T,  1/s2 = -mu * d * T.
// Certifies a strictly non-real, non-base-point complex conjugate pair (|z1| < 1, W != 0, 1 + b2^2*T^2 != 0)
// that is 100% disjoint from every already-certified Chart I root in `ok` (via |mu*d*T| < |1/s2_other|)!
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

#include "d0_crit7_cert.hpp"

bool certify_small_mu_blowup(const SysC1_4& S, const Iv box[6], const vector<tuple<int,int,CTM4,CTM4>>& ok, double wt_sens[6], double& wt_score, double r_s_excl = 0.0, double* inv_s2_hi_out = nullptr) {
    if (box[1].hi > 0.25 || box[2].hi > 0.9999 || box[2].lo < 0.02) return false;
    Iv d_iv = box[0], mu_iv = box[1], e1_iv = box[2];
    Iv e1sq_iv(mul_dn(e1_iv.lo, e1_iv.lo), mul_up(e1_iv.hi, e1_iv.hi));
    Iv om_e1sq_iv = Iv(1.0) - e1sq_iv;
    if (om_e1sq_iv.lo <= 0.0) return false;

    // Fast midpoint check FIRST (0.2 us) before building any TM4!
    double d_hi = d_iv.hi, mu_hi = mu_iv.hi;
    double eps_rough_hi = div_up(mul_up(mu_hi, 2.0), om_e1sq_iv.lo);
    fesetround(FE_TONEAREST);
    double dm = d_iv.mid(), mum = mu_iv.mid(), e1m = e1_iv.mid();
    double e2m = 1.0 - mum*dm*dm, c2mm = 2.0 - mum*dm*dm;
    double b1m = sqrt(max(1e-14, 1.0 - e1m*e1m));
    double epsm = mum * c2mm / max(1e-14, 1.0 - e1m*e1m);
    double b2sqm = mum * dm * dm * c2mm;
    double am = box[3].mid(), bm = box[5].mid(), cIm = box[4].mid();
    double hpm = 0.5*(1.0 + cIm), hmm = 0.5*(1.0 - cIm);
    double Pxm = hpm*cos(am) + hmm*cos(bm), Pym = hpm*sin(am) + hmm*sin(bm);
    double Qxm = hmm*sin(bm) - hpm*sin(am), Qym = hpm*cos(am) - hmm*cos(bm);
    complex<double> L(b1m*Pym, -Pxm);
    if (abs(L) < 1e-3) { fesetround(FE_UPWARD); return false; }
    complex<double> W0 = complex<double>(0.0, +e1m*e1m) / (4.0 * L);
    complex<double> T0 = (0.5*complex<double>(Qxm, b1m*Qym)) / (4.0*W0 + complex<double>(Pxm, b1m*Pym));
    auto eval_pt = [&](complex<double> W, complex<double> T, complex<double>& f1, complex<double>& f2,
                       complex<double>& f1w, complex<double>& f1t, complex<double>& f2w, complex<double>& f2t) {
        complex<double> ew_cu = 0.5*(epsm*epsm*W*W + 1.0);
        complex<double> ew_su = complex<double>(0.0, -0.5)*(epsm*epsm*W*W - 1.0);
        complex<double> dew_cu = epsm*epsm*W, dew_su = complex<double>(0.0, -1.0)*epsm*epsm*W;
        complex<double> ew_At = -Pxm*ew_su + b1m*Pym*ew_cu, dew_At = -Pxm*dew_su + b1m*Pym*dew_cu;
        complex<double> ew_Bt = -Qxm*ew_su + b1m*Qym*ew_cu, dew_Bt = -Qxm*dew_su + b1m*Qym*dew_cu;
        complex<double> ew2_C = -e2m*W*ew_At - e1m*epsm*W*ew_su + e1m*e1m*ew_su*ew_cu;
        complex<double> dew2_C = -e2m*(ew_At + W*dew_At) - e1m*epsm*(ew_su + W*dew_su) + e1m*e1m*(dew_su*ew_cu + ew_su*dew_cu);
        complex<double> T2 = T*T, p = 1.0 + b2sqm*T2, m = 1.0 - b2sqm*T2, mp = 1.0 - b2sqm*b2sqm*T2*T2;
        f1 = -W*ew_At*m - 2.0*b2sqm*T*W*ew_Bt + ew2_C*p;
        f1w = -(ew_At + W*dew_At)*m - 2.0*b2sqm*T*(ew_Bt + W*dew_Bt) + dew2_C*p;
        f1t = 2.0*b2sqm*T*W*ew_At - 2.0*b2sqm*W*ew_Bt + 2.0*b2sqm*T*ew2_C;
        complex<double> W_Ds = e2m*W - e1m*Pxm*epsm*W + Pxm*ew_cu + b1m*Pym*ew_su;
        complex<double> dW_Ds = e2m - e1m*Pxm*epsm + Pxm*dew_cu + b1m*Pym*dew_su;
        complex<double> W_Dc = e1m*Qxm*epsm*W - Qxm*ew_cu - b1m*Qym*ew_su;
        complex<double> dW_Dc = e1m*Qxm*epsm - Qxm*dew_cu - b1m*Qym*dew_su;
        f2 = -2.0*e2m*e2m*W*T*m - 2.0*T*W_Ds*p - W_Dc*mp;
        f2w = -2.0*e2m*e2m*T*m - 2.0*T*dW_Ds*p - dW_Dc*mp;
        f2t = -2.0*e2m*e2m*W*(1.0 - 3.0*b2sqm*T2) - 2.0*W_Ds*(1.0 + 3.0*b2sqm*T2) + 4.0*b2sqm*b2sqm*T2*T*W_Dc;
    };
    complex<double> j11, j12, j21, j22, f1m, f2m;
    for (int it=0; it<10; ++it) {
        eval_pt(W0, T0, f1m, f2m, j11, j12, j21, j22);
        complex<double> det = j11*j22 - j12*j21;
        if (!isfinite(det.real()) || !isfinite(det.imag()) || abs(det) < 1e-12) { fesetround(FE_UPWARD); return false; }
        complex<double> dW = -(j22*f1m - j12*f2m)/det, dT = -(-j21*f1m + j11*f2m)/det;
        W0 += dW; T0 += dT;
        if (max(abs(dW), abs(dT)) < 1e-13) break;
    }
    eval_pt(W0, T0, f1m, f2m, j11, j12, j21, j22);
    complex<double> det = j11*j22 - j12*j21;
    if (!isfinite(det.real()) || !isfinite(det.imag()) || abs(det) < 1e-12) { fesetround(FE_UPWARD); return false; }
    complex<double> Y11 = j22/det, Y12 = -j12/det, Y21 = -j21/det, Y22 = j11/det;
    fesetround(FE_UPWARD);

    bool wt_healthy = (abs(W0) < 2.5 && abs(T0) < 2.5);
    if (!wt_healthy) return false;
    if (mul_up(eps_rough_hi, abs(W0)) >= 1.15) {
        if (mu_iv.lo == 0.0) {
            wt_score = 0.85;
            for(int k=0;k<6;++k) wt_sens[k] = 0.0;
            wt_sens[1] = 1.0;
        }
        return false;
    }

    // Build fast exact TM2 for parameters: d, mu, e1, e2, c2m, Px, Py, Qx, Qy, b1, inv_om_e1sq, eps, b2sq!
    TM2 d_t = trunc_tm2(S.d), mu_t = trunc_tm2(S.mu), e1_t = trunc_tm2(S.e1);
    TM2 e2_t = trunc_tm2(S.e2), c2m_t = trunc_tm2(S.c2m);
    double ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
    double bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
    TM2 ca = trunc_tm2(cos_tm4(am, ah, 3)), sa = trunc_tm2(sin_tm4(am, ah, 3));
    TM2 cb = trunc_tm2(cos_tm4(bm, bh, 5)), sb = trunc_tm2(sin_tm4(bm, bh, 5));
    TM2 cI_t = trunc_tm2(iv_to_tm4(box[4], 4));
    TM2 hp = 0.5*(TM2(1.0) + cI_t), hm = 0.5*(TM2(1.0) - cI_t);
    TM2 Px_t = hp*ca + hm*cb, Py_t = hp*sa + hm*sb;
    TM2 Qx_t = hm*sb - hp*sa, Qy_t = hp*ca - hm*cb;

    // Exact 1D TM2 for inv_om_e1sq = 1/(1 - e1^2) and b1 = sqrt(1 - e1^2) in variable idx=2:
    double e0 = e1m, eh = max(sub_up(e1_iv.hi, e0), sub_up(e0, e1_iv.lo));
    Iv e0i(e0), ehi_i(eh), om0 = Iv(1.0) - Iv(mul_dn(e0,e0), mul_up(e0,e0));
    Iv inv_om0(-div_up(-1.0, om0.hi), div_up(1.0, om0.lo));
    Iv inv_om0_2 = inv_om0 * inv_om0, inv_om0_3 = inv_om0_2 * inv_om0;
    Iv f0_iv = inv_om0;
    Iv f1_iv = (Iv(2.0)*e0i*inv_om0_2) * ehi_i;
    Iv f2_iv = ((Iv(1.0) + Iv(3.0)*Iv(mul_dn(e0,e0),mul_up(e0,e0))) * inv_om0_3) * Iv(mul_dn(eh,eh), mul_up(eh,eh));
    double eh3 = mul_up(mul_up(eh,eh), eh);
    double inv_om_hi = div_up(1.0, om_e1sq_iv.lo);
    double inv_om_hi2 = mul_up(inv_om_hi, inv_om_hi), inv_om_hi4 = mul_up(inv_om_hi2, inv_om_hi2);
    double f_rem = mul_up(eh3, mul_up(mul_up(4.0, e1_iv.hi), mul_up(add_up(1.0, e1sq_iv.hi), inv_om_hi4)));
    TM2 inv_om_t;
    inv_om_t.c = f0_iv.mid(); inv_om_t.g[2] = f1_iv.mid(); inv_om_t.q[QIDX[2][2]] = f2_iv.mid();
    double f_ce = add_up(max(fabs(sub_dn(f0_iv.lo,inv_om_t.c)),fabs(sub_up(f0_iv.hi,inv_om_t.c))),
                  add_up(max(fabs(sub_dn(f1_iv.lo,inv_om_t.g[2])),fabs(sub_up(f1_iv.hi,inv_om_t.g[2]))),
                         max(fabs(sub_dn(f2_iv.lo,inv_om_t.q[QIDX[2][2]])),fabs(sub_up(f2_iv.hi,inv_om_t.q[QIDX[2][2]])))));
    inv_om_t.rem = Iv(-add_up(f_rem, f_ce), add_up(f_rem, f_ce));

    Iv b1_0(sqrt_dn_upmode(om0.lo), sqrt_up(om0.hi));
    Iv inv_b1_0(-div_up(-1.0, b1_0.hi), div_up(1.0, b1_0.lo));
    Iv g0_iv = b1_0;
    Iv g1_iv = (Iv(-1.0)*e0i*inv_b1_0) * ehi_i;
    Iv g2_iv = (Iv(-0.5)*inv_b1_0*inv_om0) * Iv(mul_dn(eh,eh), mul_up(eh,eh));
    double inv_b1_hi = div_up(1.0, sqrt_dn_upmode(om_e1sq_iv.lo));
    double g_rem = mul_up(eh3, mul_up(mul_up(0.5, e1_iv.hi), mul_up(inv_om_hi2, inv_b1_hi)));
    TM2 b1_t;
    b1_t.c = g0_iv.mid(); b1_t.g[2] = g1_iv.mid(); b1_t.q[QIDX[2][2]] = g2_iv.mid();
    double g_ce = add_up(max(fabs(sub_dn(g0_iv.lo,b1_t.c)),fabs(sub_up(g0_iv.hi,b1_t.c))),
                  add_up(max(fabs(sub_dn(g1_iv.lo,b1_t.g[2])),fabs(sub_up(g1_iv.hi,b1_t.g[2]))),
                         max(fabs(sub_dn(g2_iv.lo,b1_t.q[QIDX[2][2]])),fabs(sub_up(g2_iv.hi,b1_t.q[QIDX[2][2]])))));
    b1_t.rem = Iv(-add_up(g_rem, g_ce), add_up(g_rem, g_ce));

    TM2 eps_t = (mu_t * c2m_t) * inv_om_t;
    TM2 eps2_t = eps_t * eps_t;
    TM2 d2_t = d_t * d_t;
    TM2 b2sq_t = (mu_t * d2_t) * c2m_t;
    TM2 b2sq2_t = b2sq_t * b2sq_t;
    TM2 e1sq_t = e1_t * e1_t;
    TM2 e2sq_t = e2_t * e2_t;

    CTM2 cPx2(Px_t), cPy2(Py_t), cQx2(Qx_t), cQy2(Qy_t), cb1_2(b1_t), ce1_2(e1_t), ce2_2(e2_t);
    CTM2 ce1sq2(e1sq_t), ce2sq2(e2sq_t), ceps2(eps_t), ceps2_2(eps2_t), cb2sq2(b2sq_t), cb2sq2_2(b2sq2_t);
    CTM2 cY11_2(Y11.real(), Y11.imag()), cY12_2(Y12.real(), Y12.imag()), cY21_2(Y21.real(), Y21.imag()), cY22_2(Y22.real(), Y22.imag());
    CTM2 cb1Py2 = cb1_2*cPy2, cb1Qy2 = cb1_2*cQy2, ce1eps2 = ce1_2*ceps2;
    CTM2 ce1Pxeps2 = ce1eps2*cPx2, ce1Qxeps2 = ce1eps2*cQx2;

    auto eval_tm2 = [&](const CTM2& W, const CTM2& T, CTM2& f1, CTM2& f2) {
        CTM2 W2 = W*W, e2W2 = ceps2_2*W2;
        CTM2 ew_cu = 0.5*(e2W2 + CTM2(1.0));
        CTM2 ew_su = CTM2(0.0, -0.5)*(e2W2 - CTM2(1.0));
        CTM2 ew_At = (CTM2(0.0) - cPx2*ew_su) + cb1Py2*ew_cu;
        CTM2 ew_Bt = (CTM2(0.0) - cQx2*ew_su) + cb1Qy2*ew_cu;
        CTM2 ew2_C = (CTM2(0.0) - ce2_2*W*ew_At) - ce1eps2*W*ew_su + ce1sq2*ew_su*ew_cu;
        CTM2 T2 = T*T, b2T2 = cb2sq2*T2;
        CTM2 p = CTM2(1.0) + b2T2, m = CTM2(1.0) - b2T2, mp = CTM2(1.0) - cb2sq2_2*(T2*T2);
        f1 = (CTM2(0.0) - W*ew_At*m) - 2.0*cb2sq2*T*W*ew_Bt + ew2_C*p;
        CTM2 W_Ds = ce2_2*W - ce1Pxeps2*W + cPx2*ew_cu + cb1Py2*ew_su;
        CTM2 W_Dc = ce1Qxeps2*W - cQx2*ew_cu - cb1Qy2*ew_su;
        f2 = (CTM2(0.0) - 2.0*ce2sq2*W*T*m) - 2.0*T*W_Ds*p - W_Dc*mp;
    };

    // Fast 3-pass CTM2 Picard-Newton + O(h^3) Schulz M2 preconditioner!
    CTM2 W_p(W0.real(), W0.imag()), T_p(T0.real(), T0.imag()), F1_p, F2_p;
    eval_tm2(W_p, T_p, F1_p, F2_p);
    CTM2 V1_p = cY11_2*F1_p + cY12_2*F2_p, V2_p = cY21_2*F1_p + cY22_2*F2_p;
    for (int k=0; k<6; ++k) {
        W_p.re.g[k] = -V1_p.re.g[k]; W_p.im.g[k] = -V1_p.im.g[k];
        T_p.re.g[k] = -V2_p.re.g[k]; T_p.im.g[k] = -V2_p.im.g[k];
    }
    double sc_w = max(0.05, abs(W0)), sc_t = max(0.05, abs(T0));
    for (int k=0; k<6; ++k) {
        wt_sens[k] = max(hypot(W_p.re.g[k], W_p.im.g[k]) / sc_w, hypot(T_p.re.g[k], T_p.im.g[k]) / sc_t);
    }
    eval_tm2(W_p, T_p, F1_p, F2_p);
    V1_p = cY11_2*F1_p + cY12_2*F2_p; V2_p = cY21_2*F1_p + cY22_2*F2_p;
    for (int m=0; m<21; ++m) {
        W_p.re.q[m] = -V1_p.re.q[m]; W_p.im.q[m] = -V1_p.im.q[m];
        T_p.re.q[m] = -V2_p.re.q[m]; T_p.im.q[m] = -V2_p.im.q[m];
    }
    eval_tm2(W_p, T_p, F1_p, F2_p);
    CTM2 V1_r = cY11_2*F1_p + cY12_2*F2_p, V2_r = cY21_2*F1_p + cY22_2*F2_p;

    CTM2 J11_t, J12_t, J21_t, J22_t;
    {
        CTM2 W2 = W_p*W_p, e2W2 = ceps2_2*W2;
        CTM2 ew_cu = 0.5*(e2W2 + CTM2(1.0));
        CTM2 ew_su = CTM2(0.0, -0.5)*(e2W2 - CTM2(1.0));
        CTM2 dew_cu = ceps2_2*W_p, dew_su = CTM2(0.0, -1.0)*dew_cu;
        CTM2 ew_At = (CTM2(0.0) - cPx2*ew_su) + cb1Py2*ew_cu;
        CTM2 dew_At = (CTM2(0.0) - cPx2*dew_su) + cb1Py2*dew_cu;
        CTM2 ew_Bt = (CTM2(0.0) - cQx2*ew_su) + cb1Qy2*ew_cu;
        CTM2 dew_Bt = (CTM2(0.0) - cQx2*dew_su) + cb1Qy2*dew_cu;
        CTM2 ew2_C = (CTM2(0.0) - ce2_2*W_p*ew_At) - ce1eps2*W_p*ew_su + ce1sq2*ew_su*ew_cu;
        CTM2 dew2_C = (CTM2(0.0) - ce2_2*(ew_At + W_p*dew_At)) - ce1eps2*(ew_su + W_p*dew_su) + ce1sq2*(dew_su*ew_cu + ew_su*dew_cu);
        CTM2 T2 = T_p*T_p, b2T2 = cb2sq2*T2;
        CTM2 p = CTM2(1.0) + b2T2, m = CTM2(1.0) - b2T2, mp = CTM2(1.0) - cb2sq2_2*(T2*T2);
        J11_t = (CTM2(0.0) - (ew_At + W_p*dew_At)*m) - 2.0*cb2sq2*T_p*(ew_Bt + W_p*dew_Bt) + dew2_C*p;
        J12_t = 2.0*cb2sq2*T_p*W_p*ew_At - 2.0*cb2sq2*W_p*ew_Bt + 2.0*cb2sq2*T_p*ew2_C;
        CTM2 W_Ds = ce2_2*W_p - ce1Pxeps2*W_p + cPx2*ew_cu + cb1Py2*ew_su;
        CTM2 dW_Ds = ce2_2 - ce1Pxeps2 + cPx2*dew_cu + cb1Py2*dew_su;
        CTM2 W_Dc = ce1Qxeps2*W_p - cQx2*ew_cu - cb1Qy2*ew_su;
        CTM2 dW_Dc = ce1Qxeps2 - cQx2*dew_cu - cb1Qy2*dew_su;
        J21_t = (CTM2(0.0) - 2.0*ce2sq2*T_p*m) - 2.0*T_p*dW_Ds*p - dW_Dc*mp;
        J22_t = (CTM2(0.0) - 2.0*ce2sq2*W_p*(CTM2(1.0) - 3.0*b2T2))
              - 2.0*W_Ds*(CTM2(1.0) + 3.0*b2T2) + 4.0*cb2sq2_2*(T2*T_p)*W_Dc;
    }
    CTM2 G11 = cY11_2*J11_t + cY12_2*J21_t, G12 = cY11_2*J12_t + cY12_2*J22_t;
    CTM2 G21 = cY21_2*J11_t + cY22_2*J21_t, G22 = cY21_2*J12_t + cY22_2*J22_t;
    CTM2 M2_11(1.0), M2_12(0.0), M2_21(0.0), M2_22(1.0);
    for (int k=0; k<6; ++k) {
        M2_11.re.g[k] = -G11.re.g[k]; M2_11.im.g[k] = -G11.im.g[k];
        M2_12.re.g[k] = -G12.re.g[k]; M2_12.im.g[k] = -G12.im.g[k];
        M2_21.re.g[k] = -G21.re.g[k]; M2_21.im.g[k] = -G21.im.g[k];
        M2_22.re.g[k] = -G22.re.g[k]; M2_22.im.g[k] = -G22.im.g[k];
    }
    {
        CTM2 R11 = M2_11*G11 + M2_12*G21, R12 = M2_11*G12 + M2_12*G22;
        CTM2 R21 = M2_21*G11 + M2_22*G21, R22 = M2_21*G12 + M2_22*G22;
        for (int m=0; m<21; ++m) {
            M2_11.re.q[m] = -R11.re.q[m]; M2_11.im.q[m] = -R11.im.q[m];
            M2_12.re.q[m] = -R12.re.q[m]; M2_12.im.q[m] = -R12.im.q[m];
            M2_21.re.q[m] = -R21.re.q[m]; M2_21.im.q[m] = -R21.im.q[m];
            M2_22.re.q[m] = -R22.re.q[m]; M2_22.im.q[m] = -R22.im.q[m];
        }
    }
    M2_11.re.rem = M2_11.im.rem = M2_12.re.rem = M2_12.im.rem = Iv(0.0);
    M2_21.re.rem = M2_21.im.rem = M2_22.re.rem = M2_22.im.rem = Iv(0.0);

    CTM2 Vp1 = M2_11*V1_r + M2_12*V2_r, Vp2 = M2_21*V1_r + M2_22*V2_r;
    CIv v1 = Vp1.range(), v2 = Vp2.range();
    double eW = max(v1.re.abs_hi(), v1.im.abs_hi()), eT = max(v2.re.abs_hi(), v2.im.abs_hi());
    if (!isfinite(eW) || !isfinite(eT)) return false;
    CIv L0_11 = (CTM2(1.0) - (M2_11*G11 + M2_12*G21)).range();
    CIv L0_12 = (CTM2(0.0) - (M2_11*G12 + M2_12*G22)).range();
    CIv L0_21 = (CTM2(0.0) - (M2_21*G11 + M2_22*G21)).range();
    CIv L0_22 = (CTM2(1.0) - (M2_21*G12 + M2_22*G22)).range();
    CIv iM11 = (M2_11*cY11_2 + M2_12*cY21_2).range(), iM12 = (M2_11*cY12_2 + M2_12*cY22_2).range();
    CIv iM21 = (M2_21*cY11_2 + M2_22*cY21_2).range(), iM22 = (M2_21*cY12_2 + M2_22*cY22_2).range();

    for (int k=0; k<6; ++k) {
        wt_sens[k] = max(wt_sens[k], max(hypot(W_p.re.q[QIDX[k][k]], W_p.im.q[QIDX[k][k]]) / sc_w,
                                         hypot(T_p.re.q[QIDX[k][k]], T_p.im.q[QIDX[k][k]]) / sc_t));
    }
    CIv Wqr = W_p.range(), Tqr = T_p.range();
    Iv eps_r = eps_t.range(), b2sq_r = b2sq_t.range();
    double eps_w_est = (ceps2 * W_p).abs_hi();
    double best_kratio = 1e9;
    if (mu_iv.lo == 0.0 && eps_w_est >= 0.70) {
        wt_score = 0.85;
        for(int k=0;k<6;++k) wt_sens[k] = 0.0;
        wt_sens[1] = 1.0;
    }

    // Exact 2nd-derivative CIv bounds for J(p, W_p+dW, T_p+dT) - J(p, W_p, T_p):
    CIv iPx(Px_t.range()), iPy(Py_t.range()), iQx(Qx_t.range()), iQy(Qy_t.range());
    CIv ib1(b1_t.range()), ie1(e1_iv), ie2(e2_t.range()), ie1sq(e1sq_iv), ie2sq(e2sq_t.range());
    CIv ieps(eps_r), ieps2(eps2_t.range()), ib2sq(b2sq_r), ib2sq2(b2sq2_t.range());
    CIv cmIunit(Iv(0.0), Iv(-1.0));

    // Exact (I - |L0|)^{-1} optimal radius ratio (fixes rW >> rT cross-coupling!)
    double a11 = mul_up(1.42, L0_11.abs_hi()), a12 = mul_up(1.42, L0_12.abs_hi());
    double a21 = mul_up(1.42, L0_21.abs_hi()), a22 = mul_up(1.42, L0_22.abs_hi());
    double rW_base = eW, rT_base = eT;
    if (a11 < 0.9 && a22 < 0.9) {
        double deta = sub_dn(mul_dn(sub_dn(1.0, a11), sub_dn(1.0, a22)), mul_up(a12, a21));
        if (deta > 0.05) {
            rW_base = div_up(add_up(mul_up(sub_up(1.0, a22), eW), mul_up(a12, eT)), deta);
            rT_base = div_up(add_up(mul_up(a21, eW), mul_up(sub_up(1.0, a11), eT)), deta);
        }
    }

    auto eval_H_iv = [&](const CIv& W, const CIv& T,
                         CIv& f1ww, CIv& f1wt, CIv& f1tt,
                         CIv& f2ww, CIv& f2wt, CIv& f2tt) {
        CIv W2 = W*W, e2W2 = ieps2*W2;
        CIv ew_cu = CIv(Iv(0.5))*(e2W2 + CIv(Iv(1.0)));
        CIv ew_su = CIv(Iv(0.0), Iv(-0.5))*(e2W2 - CIv(Iv(1.0)));
        CIv dew_cu = ieps2*W, dew_su = cmIunit*dew_cu;
        CIv ddew_cu = ieps2, ddew_su = cmIunit*ieps2;
        CIv ew_At = (CIv(Iv(0.0)) - iPx*ew_su) + (ib1*iPy)*ew_cu;
        CIv dew_At = (CIv(Iv(0.0)) - iPx*dew_su) + (ib1*iPy)*dew_cu;
        CIv ddew_At = (CIv(Iv(0.0)) - iPx*ddew_su) + (ib1*iPy)*ddew_cu;
        CIv ew_Bt = (CIv(Iv(0.0)) - iQx*ew_su) + (ib1*iQy)*ew_cu;
        CIv dew_Bt = (CIv(Iv(0.0)) - iQx*dew_su) + (ib1*iQy)*dew_cu;
        CIv ddew_Bt = (CIv(Iv(0.0)) - iQx*ddew_su) + (ib1*iQy)*ddew_cu;
        CIv ew2_C = (CIv(Iv(0.0)) - ie2*W*ew_At) - (ie1*ieps)*W*ew_su + ie1sq*ew_su*ew_cu;
        CIv dew2_C = (CIv(Iv(0.0)) - ie2*(ew_At + W*dew_At)) - (ie1*ieps)*(ew_su + W*dew_su) + ie1sq*(dew_su*ew_cu + ew_su*dew_cu);
        CIv ddew2_C = (CIv(Iv(0.0)) - ie2*(CIv(Iv(2.0))*dew_At + W*ddew_At))
                    - (ie1*ieps)*(CIv(Iv(2.0))*dew_su + W*ddew_su)
                    + ie1sq*(ddew_su*ew_cu + CIv(Iv(2.0))*dew_su*dew_cu + ew_su*ddew_cu);
        CIv T2 = T*T, b2T2 = ib2sq*T2;
        CIv p = CIv(Iv(1.0)) + b2T2, m = CIv(Iv(1.0)) - b2T2, mp = CIv(Iv(1.0)) - ib2sq2*(T2*T2);
        f1ww = (CIv(Iv(0.0)) - (CIv(Iv(2.0))*dew_At + W*ddew_At)*m)
             - CIv(Iv(2.0))*ib2sq*T*(CIv(Iv(2.0))*dew_Bt + W*ddew_Bt) + ddew2_C*p;
        f1wt = CIv(Iv(2.0))*ib2sq*T*(ew_At + W*dew_At) - CIv(Iv(2.0))*ib2sq*(ew_Bt + W*dew_Bt) + CIv(Iv(2.0))*ib2sq*T*dew2_C;
        f1tt = CIv(Iv(2.0))*ib2sq*W*ew_At + CIv(Iv(2.0))*ib2sq*ew2_C;

        CIv W_Ds = ie2*W - (ie1*iPx*ieps)*W + iPx*ew_cu + (ib1*iPy)*ew_su;
        CIv dW_Ds = ie2 - (ie1*iPx*ieps) + iPx*dew_cu + (ib1*iPy)*dew_su;
        CIv ddW_Ds = iPx*ddew_cu + (ib1*iPy)*ddew_su;
        CIv W_Dc = (ie1*iQx*ieps)*W - iQx*ew_cu - (ib1*iQy)*ew_su;
        CIv dW_Dc = (ie1*iQx*ieps) - iQx*dew_cu - (ib1*iQy)*dew_su;
        CIv ddW_Dc = (CIv(Iv(0.0)) - iQx*ddew_cu) - (ib1*iQy)*ddew_su;
        f2ww = (CIv(Iv(0.0)) - CIv(Iv(2.0))*T*ddW_Ds*p) - ddW_Dc*mp;
        f2wt = (CIv(Iv(0.0)) - CIv(Iv(2.0))*ie2sq*(CIv(Iv(1.0)) - CIv(Iv(3.0))*b2T2))
             - CIv(Iv(2.0))*dW_Ds*(CIv(Iv(1.0)) + CIv(Iv(3.0))*b2T2) + CIv(Iv(4.0))*ib2sq2*(T2*T)*dW_Dc;
        f2tt = CIv(Iv(12.0))*ie2sq*ib2sq*W*T - CIv(Iv(12.0))*ib2sq*T*W_Ds + CIv(Iv(12.0))*ib2sq2*T2*W_Dc;
    };

    double mults[3] = {1.35, 2.2, 4.0};
    for (double mult : mults) {
        double rW = max(1e-7, mul_up(mult, rW_base));
        double rT = max(1e-7, mul_up(mult, rT_base));
        CIv WB(Iv(sub_dn(Wqr.re.lo, rW), add_up(Wqr.re.hi, rW)), Iv(sub_dn(Wqr.im.lo, rW), add_up(Wqr.im.hi, rW)));
        CIv TB(Iv(sub_dn(Tqr.re.lo, rT), add_up(Tqr.re.hi, rT)), Iv(sub_dn(Tqr.im.lo, rT), add_up(Tqr.im.hi, rT)));
        if (WB.re.contains_zero() && WB.im.contains_zero()) continue;
        if (!(add_up(eps_w_est, mul_up(eps_r.hi, mul_up(1.4142135623730954, rW))) < 1.0)) continue;
        double Tabs = TB.abs_hi();
        if (!(mul_up(b2sq_r.hi, mul_up(Tabs, Tabs)) < 1.0)) continue;
        double inv_s2_hi = mul_up(mul_up(mu_iv.hi, d_iv.hi), Tabs);
        bool disj = (r_s_excl <= 0.0) || (mul_up(inv_s2_hi, r_s_excl) < 1.0);
        for (auto& [gc1, gc2, gX, gY] : ok) {
            CIv gYr = gY.range();
            if (gc2 == 0) {
                if (!(mul_up(inv_s2_hi, gYr.abs_hi()) < 1.0)) { disj = false; break; }
            } else {
                if (!(inv_s2_hi < civ_abs_lo(gYr))) { disj = false; break; }
            }
        }
        if (!disj) continue;

        CIv f1ww, f1wt, f1tt, f2ww, f2wt, f2tt;
        eval_H_iv(WB, TB, f1ww, f1wt, f1tt, f2ww, f2wt, f2tt);
        CIv dW(Iv(-rW, rW), Iv(-rW, rW)), dT(Iv(-rT, rT), Iv(-rT, rT));
        CIv dJ11 = f1ww*dW + f1wt*dT, dJ12 = f1wt*dW + f1tt*dT;
        CIv dJ21 = f2ww*dW + f2wt*dT, dJ22 = f2wt*dW + f2tt*dT;
        CIv K11 = L0_11 - (iM11*dJ11 + iM12*dJ21), K12 = L0_12 - (iM11*dJ12 + iM12*dJ22);
        CIv K21 = L0_21 - (iM21*dJ11 + iM22*dJ21), K22 = L0_22 - (iM21*dJ12 + iM22*dJ22);
        CIv img1 = (CIv(Iv(0.0)) - v1) + K11*dW + K12*dT;
        CIv img2 = (CIv(Iv(0.0)) - v2) + K21*dW + K22*dT;
        double kr = max(div_up(max(img1.re.abs_hi(), img1.im.abs_hi()), rW),
                        div_up(max(img2.re.abs_hi(), img2.im.abs_hi()), rT));
        if (kr < best_kratio) best_kratio = kr;
        if (max(img1.re.abs_hi(), img1.im.abs_hi()) < rW &&
            max(img2.re.abs_hi(), img2.im.abs_hi()) < rT) {
            if (inv_s2_hi_out) *inv_s2_hi_out = inv_s2_hi;
            return true;
        }
    }
    if (best_kratio < 1e8 && wt_healthy) {
        wt_score = min(wt_score, best_kratio);
    }
    return false;
}

// Exact parameter-tracked 2D Rouche degree-2 certificate for colliding non-real double roots in Chart I!
bool certify_double_nonreal_root(const SysC1_4& S, int c1, int c2, complex<double> xm, complex<double> ym) {
    if (!isfinite(xm.real()) || !isfinite(xm.imag()) || !isfinite(ym.real()) || !isfinite(ym.imag())) return false;
    if (fabs(xm.imag()) < 1e-4 && fabs(ym.imag()) < 1e-4) return false;

    complex<double> P00, P01, P10, P11, Q00, Q01, Q10, Q11;
    {
        fesetround(FE_TONEAREST);
        complex<double> xp[5]{1.0}, yp[5]{1.0};
        for(int k=1;k<5;++k){ xp[k]=xp[k-1]*xm; yp[k]=yp[k-1]*ym; }
        complex<double> j11=0, j12=0, j21=0, j22=0;
        for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; double c=S.F1[ii][jj].c; if(i>0)j11+=(double)i*c*xp[i-1]*yp[j]; if(j>0)j12+=(double)j*c*xp[i]*yp[j-1]; }
        for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; double c=S.F2[ii][jj].c; if(i>0)j21+=(double)i*c*xp[i-1]*yp[j]; if(j>0)j22+=(double)j*c*xp[i]*yp[j-1]; }
        double n1 = hypot(abs(j11), abs(j12)), n2 = hypot(abs(j21), abs(j22));
        if (max(n1, n2) < 1e-10) { fesetround(FE_UPWARD); return false; }
        bool swap_r = (n2 > n1);
        complex<double> a = swap_r ? j21 : j11, b = swap_r ? j22 : j12;
        double s = hypot(abs(a), abs(b));
        P00 = conj(a)/s; P10 = conj(b)/s; P01 = -b/s; P11 = a/s;
        complex<double> m11 = j11*P00 + j12*P10, m21 = j21*P00 + j22*P10;
        if (!swap_r) {
            if (abs(m11) < 1e-10) { fesetround(FE_UPWARD); return false; }
            Q00 = 1.0/m11; Q01 = 0.0; Q10 = -m21/m11; Q11 = 1.0;
        } else {
            if (abs(m21) < 1e-10) { fesetround(FE_UPWARD); return false; }
            Q00 = 0.0; Q01 = 1.0/m21; Q10 = 1.0; Q11 = -m11/m21;
        }
        fesetround(FE_UPWARD);
    }

    CIv xm_iv(Iv(xm.real()), Iv(xm.imag())), ym_iv(Iv(ym.real()), Iv(ym.imag()));
    CIv xp_iv[5], yp_iv[5]; xp_iv[0]=CIv(Iv(1.0)); yp_iv[0]=CIv(Iv(1.0));
    for(int k=1;k<5;++k){ xp_iv[k]=xp_iv[k-1]*xm_iv; yp_iv[k]=yp_iv[k-1]*ym_iv; }

    CTM4 A1_4[3][3], A2_4[3][3];
    CIv A1_r[5][5], A2_r[5][5];
    for(int a=0;a<5;++a) for(int b=0;b<5;++b) {
        if (a>2 && b>2) continue;
        bool lo = (a+b <= 2);
        if (b < 3) for(int i=a;i<5;++i) for(int j=b;j<3;++j) {
            int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2) continue;
            CIv wiv = CIv(Iv(BINOM5[i][a]*BINOM5[j][b])) * xp_iv[i-a] * yp_iv[j-b];
            if (lo) {
                complex<double> wm(wiv.re.mid(), wiv.im.mid());
                cfmadd_tm4(A1_4[a][b], wm, S.F1[ii][jj]);
                double er = max(fabs(sub_dn(wiv.re.lo,wm.real())), fabs(sub_up(wiv.re.hi,wm.real())));
                double ei = max(fabs(sub_dn(wiv.im.lo,wm.imag())), fabs(sub_up(wiv.im.hi,wm.imag())));
                double fh = S.F1r[ii][jj].abs_hi();
                double dr = mul_up(er, fh), di = mul_up(ei, fh);
                A1_4[a][b].re.rem = A1_4[a][b].re.rem + Iv(-dr, dr);
                A1_4[a][b].im.rem = A1_4[a][b].im.rem + Iv(-di, di);
            } else {
                A1_r[a][b] = A1_r[a][b] + wiv * CIv(S.F1r[ii][jj]);
            }
        }
        if (a < 3) for(int i=a;i<3;++i) for(int j=b;j<5;++j) {
            int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2) continue;
            CIv wiv = CIv(Iv(BINOM5[i][a]*BINOM5[j][b])) * xp_iv[i-a] * yp_iv[j-b];
            if (lo) {
                complex<double> wm(wiv.re.mid(), wiv.im.mid());
                cfmadd_tm4(A2_4[a][b], wm, S.F2[ii][jj]);
                double er = max(fabs(sub_dn(wiv.re.lo,wm.real())), fabs(sub_up(wiv.re.hi,wm.real())));
                double ei = max(fabs(sub_dn(wiv.im.lo,wm.imag())), fabs(sub_up(wiv.im.hi,wm.imag())));
                double fh = S.F2r[ii][jj].abs_hi();
                double dr = mul_up(er, fh), di = mul_up(ei, fh);
                A2_4[a][b].re.rem = A2_4[a][b].re.rem + Iv(-dr, dr);
                A2_4[a][b].im.rem = A2_4[a][b].im.rem + Iv(-di, di);
            } else {
                A2_r[a][b] = A2_r[a][b] + wiv * CIv(S.F2r[ii][jj]);
            }
        }
    }

    CTM2 cQ00(Q00.real(),Q00.imag()), cQ01(Q01.real(),Q01.imag()), cQ10(Q10.real(),Q10.imag()), cQ11(Q11.real(),Q11.imag());
    CTM2 cP00(P00.real(),P00.imag()), cP01(P01.real(),P01.imag()), cP10(P10.real(),P10.imag()), cP11(P11.real(),P11.imag());
    CTM2 H1_2[3][3], H2_2[3][3];
    for(int a=0;a<3;++a) for(int b=0;b<3-a;++b) {
        CTM2 a1 = trunc_ctm2(A1_4[a][b]), a2 = trunc_ctm2(A2_4[a][b]);
        H1_2[a][b] = cQ00*a1 + cQ01*a2;
        H2_2[a][b] = cQ10*a1 + cQ11*a2;
    }
    CTM2 K1[3][3], K2[3][3];
    K1[0][0] = H1_2[0][0]; K2[0][0] = H2_2[0][0];
    K1[1][0] = H1_2[1][0]*cP00 + H1_2[0][1]*cP10; K1[0][1] = H1_2[1][0]*cP01 + H1_2[0][1]*cP11;
    K2[1][0] = H2_2[1][0]*cP00 + H2_2[0][1]*cP10; K2[0][1] = H2_2[1][0]*cP01 + H2_2[0][1]*cP11;
    CTM2 P00_2=cP00*cP00, P01_2=cP01*cP01, P10_2=cP10*cP10, P11_2=cP11*cP11;
    CTM2 P0010=cP00*cP10, P0111=cP01*cP11, P0001=2.0*(cP00*cP01), P1011=2.0*(cP10*cP11), Pmix=cP00*cP11+cP01*cP10;
    K1[2][0] = H1_2[2][0]*P00_2 + H1_2[1][1]*P0010 + H1_2[0][2]*P10_2;
    K1[1][1] = H1_2[2][0]*P0001 + H1_2[1][1]*Pmix  + H1_2[0][2]*P1011;
    K1[0][2] = H1_2[2][0]*P01_2 + H1_2[1][1]*P0111 + H1_2[0][2]*P11_2;
    K2[2][0] = H2_2[2][0]*P00_2 + H2_2[1][1]*P0010 + H2_2[0][2]*P10_2;
    K2[1][1] = H2_2[2][0]*P0001 + H2_2[1][1]*Pmix  + H2_2[0][2]*P1011;
    K2[0][2] = H2_2[2][0]*P01_2 + H2_2[1][1]*P0111 + H2_2[0][2]*P11_2;

    CIv C2_02_r = K2[0][2].range();
    double c2_02_lo = civ_abs_lo(C2_02_r);
    if (c2_02_lo <= 1e-10) return false;

    CTM2 Uc(0.0, 0.0), Vc(0.0, 0.0);
    {
        fesetround(FE_TONEAREST);
        complex<double> c2_02m(K2[0][2].re.c, K2[0][2].im.c), c2_11m(K2[1][1].re.c, K2[1][1].im.c);
        for(int k=0;k<6;++k) {
            complex<double> uk(-K1[0][0].re.g[k], -K1[0][0].im.g[k]);
            complex<double> vk = -(complex<double>(K2[0][1].re.g[k], K2[0][1].im.g[k]) + c2_11m * uk) / (2.0 * c2_02m);
            Uc.re.g[k]=uk.real(); Uc.im.g[k]=uk.imag();
            Vc.re.g[k]=vk.real(); Vc.im.g[k]=vk.imag();
        }
        fesetround(FE_UPWARD);
    }
    double ruc = Uc.abs_hi(), rvc = Vc.abs_hi();
    if (ruc > 0.35 || rvc > 0.35) { Uc = CTM2(0.0, 0.0); Vc = CTM2(0.0, 0.0); ruc = 0.0; rvc = 0.0; }

    CTM2 Uc2 = Uc*Uc, UcVc = Uc*Vc, Vc2 = Vc*Vc;
    CIv C1[7][7], C2[7][7];
    C1[0][0] = (K1[0][0] + K1[1][0]*Uc + K1[0][1]*Vc + K1[2][0]*Uc2 + K1[1][1]*UcVc + K1[0][2]*Vc2).range();
    C1[1][0] = (K1[1][0] + 2.0*(K1[2][0]*Uc) + K1[1][1]*Vc).range();
    C1[0][1] = (K1[0][1] + K1[1][1]*Uc + 2.0*(K1[0][2]*Vc)).range();
    C1[2][0] = K1[2][0].range(); C1[1][1] = K1[1][1].range(); C1[0][2] = K1[0][2].range();
    C2[0][0] = (K2[0][0] + K2[1][0]*Uc + K2[0][1]*Vc + K2[2][0]*Uc2 + K2[1][1]*UcVc + K2[0][2]*Vc2).range();
    C2[1][0] = (K2[1][0] + 2.0*(K2[2][0]*Uc) + K2[1][1]*Vc).range();
    C2[0][1] = (K2[0][1] + K2[1][1]*Uc + 2.0*(K2[0][2]*Vc)).range();
    C2[2][0] = K2[2][0].range(); C2[1][1] = K2[1][1].range(); C2[0][2] = C2_02_r;

    CIv iQ00(Iv(Q00.real()),Iv(Q00.imag())), iQ01(Iv(Q01.real()),Iv(Q01.imag()));
    CIv iQ10(Iv(Q10.real()),Iv(Q10.imag())), iQ11(Iv(Q11.real()),Iv(Q11.imag()));
    CIv iP00(Iv(P00.real()),Iv(P00.imag())), iP01(Iv(P01.real()),Iv(P01.imag()));
    CIv iP10(Iv(P10.real()),Iv(P10.imag())), iP11(Iv(P11.real()),Iv(P11.imag()));
    CIv p00[5], p01[5], p10[5], p11[5];
    p00[0]=p01[0]=p10[0]=p11[0]=CIv(Iv(1.0));
    for(int k=1;k<5;++k){ p00[k]=p00[k-1]*iP00; p01[k]=p01[k-1]*iP01; p10[k]=p10[k-1]*iP10; p11[k]=p11[k-1]*iP11; }
    for(int a=0;a<5;++a) for(int b=0;b<5;++b) {
        if ((a>2 && b>2) || a+b < 3) continue;
        CIv h1 = iQ00*A1_r[a][b] + iQ01*A2_r[a][b];
        CIv h2 = iQ10*A1_r[a][b] + iQ11*A2_r[a][b];
        for(int i=0;i<=a;++i) for(int j=0;j<=b;++j) {
            CIv w = CIv(Iv(BINOM5[a][i]*BINOM5[b][j])) * (p00[i]*p01[a-i]) * (p10[j]*p11[b-j]);
            C1[i+j][a+b-i-j] = C1[i+j][a+b-i-j] + h1 * w;
            C2[i+j][a+b-i-j] = C2[i+j][a+b-i-j] + h2 * w;
        }
    }

    double m1[7][7]{}, m2[7][7]{};
    for(int p=0;p<=6;++p) for(int q=0;q<=6-p;++q) {
        m1[p][q] = (p==1 && q==0) ? (C1[1][0] - CIv(Iv(1.0))).abs_hi() : C1[p][q].abs_hi();
        m2[p][q] = (p==0 && q==2) ? 0.0 : C2[p][q].abs_hi();
    }
    CIv Xc_r = (CTM2(xm.real(),xm.imag()) + cP00*Uc + cP01*Vc).range();
    CIv Yc_r = (CTM2(ym.real(),ym.imag()) + cP10*Uc + cP11*Vc).range();
    double p00a = iP00.abs_hi(), p01a = iP01.abs_hi(), p10a = iP10.abs_hi(), p11a = iP11.abs_hi();
    Iv opr = S.op_e1.range(), omr = S.om_e1.range(), c2mr = S.c2m.range(), mur = S.mu.range();
    double rvs[7] = {0.015, 0.03, 0.06, 0.10, 0.16, 0.24, 0.35};
    double kmults[3] = {add_up(mul_up(1.8, m1[0][2]), 0.35), add_up(mul_up(3.5, m1[0][2]), 1.0), 0.0};
    for (double rv : rvs) {
        kmults[2] = div_up(0.35, rv);
        for (int ki=0; ki<3; ++ki) {
            double ru = min(0.35, mul_up(kmults[ki], mul_up(rv, rv)));
            if (ru < 1e-7) continue;
            double Ru = add_up(ruc, ru), Rv = add_up(rvc, rv);
            double rup[7]{1.0}, rvp[7]{1.0}, Rup[7]{1.0}, Rvp[7]{1.0};
            for(int k=1;k<=6;++k){
                rup[k]=mul_up(rup[k-1],ru); rvp[k]=mul_up(rvp[k-1],rv);
                Rup[k]=mul_up(Rup[k-1],Ru); Rvp[k]=mul_up(Rvp[k-1],Rv);
            }
            double s1 = 0.0, s2 = 0.0;
            for(int p=0;p<=6;++p) for(int q=0;q<=6-p;++q) {
                double mon = (p+q <= 2) ? mul_up(rup[p], rvp[q]) : mul_up(Rup[p], Rvp[q]);
                s1 = add_up(s1, mul_up(m1[p][q], mon));
                s2 = add_up(s2, mul_up(m2[p][q], mon));
            }
            if (!(s1 < ru && s2 < mul_dn(c2_02_lo, mul_dn(rv, rv)))) continue;
            double dxr = add_up(mul_up(p00a, ru), mul_up(p01a, rv));
            double dyr = add_up(mul_up(p10a, ru), mul_up(p11a, rv));
            CIv XB(Iv(sub_dn(Xc_r.re.lo, dxr), add_up(Xc_r.re.hi, dxr)), Iv(sub_dn(Xc_r.im.lo, dxr), add_up(Xc_r.im.hi, dxr)));
            CIv YB(Iv(sub_dn(Yc_r.re.lo, dyr), add_up(Yc_r.re.hi, dyr)), Iv(sub_dn(Yc_r.im.lo, dyr), add_up(Yc_r.im.hi, dyr)));
            if (XB.im.contains_zero() && YB.im.contains_zero()) continue;
            CIv q1v = (c1==0) ? (CIv(opr) + CIv(omr)*(XB*XB)) : (CIv(omr) + CIv(opr)*(XB*XB));
            CIv q2v = (c2==0) ? (CIv(c2mr) + CIv(mur)*(YB*YB)) : (CIv(mur) + CIv(c2mr)*(YB*YB));
            if ((q1v.re.contains_zero() && q1v.im.contains_zero()) || (q2v.re.contains_zero() && q2v.im.contains_zero())) continue;
            return true;
        }
    }
    return false;
}

// ============================================================================
// Ultra-fast 72-byte TM1 (degree-1 Taylor Model) Fast-Path (100% strict FE_UPWARD!)
// Runs BEFORE 210-monomial TM4 whenever nd.nhint >= 2 -> 20x-50x speedup!
// ============================================================================
struct TM1 {
    double c;
    double g[6];
    Iv rem;
    constexpr TM1(): c(0.0), g{0,0,0,0,0,0}, rem(0.0,0.0) {}
    constexpr TM1(double v): c(v), g{0,0,0,0,0,0}, rem(0.0,0.0) {}
    inline double lin_rad_up() const {
        double s = 0.0;
        for (int k=0;k<6;++k) s = add_up(s, fabs(g[k]));
        return s;
    }
    inline Iv range() const {
        double s = lin_rad_up();
        return Iv(sub_dn(c, s), add_up(c, s)) + rem;
    }
};
inline TM1 operator-(const TM1& a) {
    TM1 r; r.c = -a.c; for(int k=0;k<6;++k) r.g[k] = -a.g[k]; r.rem = -a.rem; return r;
}
inline TM1 operator+(const TM1& a, const TM1& b) {
    TM1 r; double cl=add_dn(a.c,b.c), ch=add_up(a.c,b.c); r.c=ch; double elo=sub_dn(cl,ch), ehi=0.0;
    for(int k=0;k<6;++k){ double l=add_dn(a.g[k],b.g[k]), h=add_up(a.g[k],b.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    r.rem = Iv(elo,ehi) + a.rem + b.rem; return r;
}
inline TM1 operator-(const TM1& a, const TM1& b) {
    TM1 r; double cl=sub_dn(a.c,b.c), ch=sub_up(a.c,b.c); r.c=ch; double elo=sub_dn(cl,ch), ehi=0.0;
    for(int k=0;k<6;++k){ double l=sub_dn(a.g[k],b.g[k]), h=sub_up(a.g[k],b.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    r.rem = Iv(elo,ehi) + a.rem - b.rem; return r;
}
inline TM1 operator*(double s, const TM1& a) {
    TM1 r; double cl=mul_dn(s,a.c), ch=mul_up(s,a.c); r.c=ch; double elo=sub_dn(cl,ch), ehi=0.0;
    for(int k=0;k<6;++k){ double l=mul_dn(s,a.g[k]), h=mul_up(s,a.g[k]); r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e); }
    r.rem = Iv(elo,ehi) + Iv(s)*a.rem; return r;
}
inline TM1 operator*(const TM1& a, const TM1& b) {
    TM1 r; double cl=mul_dn(a.c,b.c), ch=mul_up(a.c,b.c); r.c=ch; double elo=sub_dn(cl,ch), ehi=0.0;
    for(int k=0;k<6;++k){
        double l=add_dn(mul_dn(a.c,b.g[k]), mul_dn(b.c,a.g[k]));
        double h=add_up(mul_up(a.c,b.g[k]), mul_up(b.c,a.g[k]));
        r.g[k]=h; double e=sub_up(h,l); elo=sub_dn(elo,e); ehi=add_up(ehi,e);
    }
    double al=a.lin_rad_up(), bl=b.lin_rad_up(), quad=mul_up(al,bl);
    Iv ap=Iv(a.c)+Iv(-al,al), bp=Iv(b.c)+Iv(-bl,bl);
    r.rem = Iv(elo,ehi) + Iv(-quad,quad) + ap*b.rem + bp*a.rem + a.rem*b.rem;
    return r;
}
inline TM1 iv_to_tm1(const Iv& iv, int idx) {
    double m=iv.mid(), h=max(sub_up(iv.hi,m), sub_up(m,iv.lo));
    TM1 r(m); r.g[idx]=h; return r;
}
inline TM1 cos_tm1(double x0, double h, int idx) {
    Iv c0=cos_iv(Iv(x0)), s0=sin_iv(Iv(x0)); double c=c0.mid(); Iv cerr=c0-Iv(c);
    Iv giv=(-h)*s0; double g=giv.mid(), ge=max(fabs(sub_dn(giv.lo,g)), fabs(sub_up(giv.hi,g)));
    Iv cB=cos_iv(Iv(x0)+Iv(-h,h)); double h2=mul_up(0.5, mul_up(h,h));
    TM1 r(c); r.g[idx]=g; r.rem = cerr + Iv(-ge,ge) + Iv(-h2,h2)*cB; return r;
}
inline TM1 sin_tm1(double x0, double h, int idx) {
    Iv s0=sin_iv(Iv(x0)), c0=cos_iv(Iv(x0)); double c=s0.mid(); Iv cerr=s0-Iv(c);
    Iv giv=Iv(h)*c0; double g=giv.mid(), ge=max(fabs(sub_dn(giv.lo,g)), fabs(sub_up(giv.hi,g)));
    Iv sB=sin_iv(Iv(x0)+Iv(-h,h)); double h2=mul_up(0.5, mul_up(h,h));
    TM1 r(c); r.g[idx]=g; r.rem = cerr + Iv(-ge,ge) + Iv(-h2,h2)*sB; return r;
}
struct CTM1 {
    TM1 re, im;
    constexpr CTM1():re(),im(){}
    constexpr CTM1(double r, double i=0):re(r),im(i){}
    constexpr CTM1(TM1 r, TM1 i=TM1(0.0)):re(r),im(i){}
    inline CIv range() const { return {re.range(), im.range()}; }
    inline bool nonzero() const { return !re.range().contains_zero() || !im.range().contains_zero(); }
};
inline CTM1 operator+(const CTM1& a, const CTM1& b){return {a.re+b.re,a.im+b.im};}
inline CTM1 operator-(const CTM1& a, const CTM1& b){return {a.re-b.re,a.im-b.im};}
inline CTM1 operator*(const CTM1& a, const CTM1& b){return {a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re};}
inline CTM1 ctm1_mul_real(const CTM1& a, const TM1& b){return {a.re*b, a.im*b};}

struct SysC1_1 {
    TM1 d, mu, e1, e2, c2m, op_e1, om_e1;
    TM1 F1[5][3], F2[3][5];
    Iv F1r[5][3], F2r[3][5];
};
SysC1_1 build_sys_c1_1(const Iv box[6]) {
    SysC1_1 S;
    S.d=iv_to_tm1(box[0],0); S.mu=iv_to_tm1(box[1],1); S.e1=iv_to_tm1(box[2],2);
    double am=box[3].mid(), ah=max(sub_up(box[3].hi,am),sub_up(am,box[3].lo));
    TM1 ca=cos_tm1(am,ah,3), sa=sin_tm1(am,ah,3);
    TM1 cI=iv_to_tm1(box[4],4);
    double bm=box[5].mid(), bh=max(sub_up(box[5].hi,bm),sub_up(bm,box[5].lo));
    TM1 cb=cos_tm1(bm,bh,5), sb=sin_tm1(bm,bh,5);
    TM1 hp=0.5*(TM1(1.0)+cI), hm=0.5*(TM1(1.0)-cI);
    TM1 Px=hp*ca+hm*cb, Py=hp*sa+hm*sb;
    TM1 Qx=hm*sb-hp*sa, Qy=hp*ca-hm*cb;
    TM1 d2=S.d*S.d, mud2=S.mu*d2;
    S.e2=TM1(1.0)-mud2; S.c2m=TM1(2.0)-mud2; S.op_e1=TM1(1.0)+S.e1; S.om_e1=TM1(1.0)-S.e1;
    TM1 op2=S.op_e1*S.op_e1, om2=S.om_e1*S.om_e1;
    TM1 q1PT[5]={op2*Py, (-2.0)*(S.op_e1*Px), TM1(0.0), (-2.0)*(S.om_e1*Px), -(om2*Py)};
    TM1 q1QT[5]={op2*Qy, (-2.0)*(S.op_e1*Qx), TM1(0.0), (-2.0)*(S.om_e1*Qx), -(om2*Qy)};
    TM1 two_e1_c2m=2.0*(S.e1*S.c2m), two_e1_mu=2.0*(S.e1*S.mu), two_d=2.0*S.d;
    for(int i=0;i<5;++i) if(i!=2){ S.F1[i][0]=d2*q1PT[i]; S.F1[i][1]=two_d*q1QT[i]; S.F1[i][2]=-q1PT[i]; }
    S.F1[1][0]=S.F1[1][0]-two_e1_c2m; S.F1[3][0]=S.F1[3][0]-two_e1_c2m;
    S.F1[1][2]=S.F1[1][2]-two_e1_mu;  S.F1[3][2]=S.F1[3][2]-two_e1_mu;
    TM1 c2m2=S.c2m*S.c2m, mu2=S.mu*S.mu, d_c2m2=S.d*c2m2, d_mu2=S.d*mu2;
    TM1 two_c2m=2.0*S.c2m, two_mu=2.0*S.mu;
    TM1 U1P[3]={Px,2.0*Py,-Px}, U1Q[3]={Qx,2.0*Qy,-Qx};
    TM1 two_e2_op=2.0*(S.op_e1*S.e2), two_e2_om=2.0*(S.om_e1*S.e2);
    TM1 two_e2_d2_op=d2*two_e2_op, two_e2_d2_om=d2*two_e2_om;
    for(int i=0;i<3;++i){
        S.F2[i][0]=d_c2m2*U1Q[i]; S.F2[i][1]=-(two_c2m*U1P[i]); S.F2[i][2]=TM1(0.0);
        S.F2[i][3]=-(two_mu*U1P[i]); S.F2[i][4]=-(d_mu2*U1Q[i]);
    }
    S.F2[0][1]=S.F2[0][1]-two_e2_d2_op; S.F2[2][1]=S.F2[2][1]-two_e2_d2_om;
    S.F2[0][3]=S.F2[0][3]-two_e2_op;    S.F2[2][3]=S.F2[2][3]-two_e2_om;
    for(int i=0;i<5;++i) for(int j=0;j<3;++j) S.F1r[i][j]=S.F1[i][j].range();
    for(int i=0;i<3;++i) for(int j=0;j<5;++j) S.F2r[i][j]=S.F2[i][j].range();
    return S;
}

RootEval tm1_banach_fast(const SysC1_1& S, int& c1, int& c2, complex<double>& x0, complex<double>& y0, CTM1& Xout, CTM1& Yout) {
    RootEval ret{false, 1e9, {0,0,0,0,0,0}};
    complex<double> Y11, Y12, Y21, Y22;
    {
        fesetround(FE_TONEAREST);
        for(int it=0;it<4;++it){
            complex<double> xp[5]{1.0}, yp[5]{1.0};
            for(int k=1;k<5;++k){ xp[k]=xp[k-1]*x0; yp[k]=yp[k-1]*y0; }
            complex<double> f1=0,f2=0,f1x=0,f1y=0,f2x=0,f2y=0;
            for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; double c=S.F1[ii][jj].c; f1+=c*xp[i]*yp[j]; if(i>0)f1x+=(double)i*c*xp[i-1]*yp[j]; if(j>0)f1y+=(double)j*c*xp[i]*yp[j-1]; }
            for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; double c=S.F2[ii][jj].c; f2+=c*xp[i]*yp[j]; if(i>0)f2x+=(double)i*c*xp[i-1]*yp[j]; if(j>0)f2y+=(double)j*c*xp[i]*yp[j-1]; }
            complex<double> det=f1x*f2y-f1y*f2x;
            if(abs(det)<1e-13){ fesetround(FE_UPWARD); return ret; }
            complex<double> dxn=-(f2y*f1-f1y*f2)/det, dyn=-(-f2x*f1+f1x*f2)/det;
            x0+=dxn; y0+=dyn; if(max(abs(dxn),abs(dyn))<1e-12) break;
        }
        if(abs(x0)>1.25){x0=1.0/x0;c1^=1;} if(abs(y0)>1.25){y0=1.0/y0;c2^=1;}
        if(abs(x0.imag())<1e-6 && abs(y0.imag())<1e-6){ fesetround(FE_UPWARD); return ret; }
        complex<double> xp[5]{1.0}, yp[5]{1.0};
        for(int k=1;k<5;++k){ xp[k]=xp[k-1]*x0; yp[k]=yp[k-1]*y0; }
        complex<double> j11=0,j12=0,j21=0,j22=0;
        for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; double c=S.F1[ii][jj].c; if(i>0)j11+=(double)i*c*xp[i-1]*yp[j]; if(j>0)j12+=(double)j*c*xp[i]*yp[j-1]; }
        for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; double c=S.F2[ii][jj].c; if(i>0)j21+=(double)i*c*xp[i-1]*yp[j]; if(j>0)j22+=(double)j*c*xp[i]*yp[j-1]; }
        complex<double> det=j11*j22-j12*j21;
        if(abs(det)<1e-13){ fesetround(FE_UPWARD); return ret; }
        Y11=j22/det; Y12=-j12/det; Y21=-j21/det; Y22=j11/det;
        fesetround(FE_UPWARD);
    }
    CTM1 X_lin(x0.real(), x0.imag()), Y_lin(y0.real(), y0.imag());
    {
        fesetround(FE_TONEAREST);
        complex<double> xp[5]{1.0}, yp[5]{1.0};
        for(int k=1;k<5;++k){ xp[k]=xp[k-1]*x0; yp[k]=yp[k-1]*y0; }
        for(int k=0;k<6;++k){
            complex<double> g1=0, g2=0;
            for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; g1+=S.F1[ii][jj].g[k]*xp[i]*yp[j]; }
            for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; g2+=S.F2[ii][jj].g[k]*xp[i]*yp[j]; }
            complex<double> gx=-(Y11*g1+Y12*g2), gy=-(Y21*g1+Y22*g2);
            X_lin.re.g[k]=gx.real(); X_lin.im.g[k]=gx.imag();
            Y_lin.re.g[k]=gy.real(); Y_lin.im.g[k]=gy.imag();
            ret.sens[k] = max(abs(gx), abs(gy));
        }
        fesetround(FE_UPWARD);
    }
    CTM1 Xp[5], Yp[5]; Xp[0]=CTM1(1.0); Yp[0]=CTM1(1.0);
    for(int k=1;k<5;++k){ Xp[k]=Xp[k-1]*X_lin; Yp[k]=Yp[k-1]*Y_lin; }
    CTM1 F1v(0.0), F2v(0.0);
    for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; F1v = F1v + ctm1_mul_real(Xp[i]*Yp[j], S.F1[ii][jj]); }
    for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; F2v = F2v + ctm1_mul_real(Xp[i]*Yp[j], S.F2[ii][jj]); }
    CTM1 cY11(Y11.real(),Y11.imag()), cY12(Y12.real(),Y12.imag()), cY21(Y21.real(),Y21.imag()), cY22(Y22.real(),Y22.imag());
    CIv v1 = (cY11*F1v + cY12*F2v).range(), v2 = (cY21*F1v + cY22*F2v).range();
    double eX = max(v1.re.abs_hi(), v1.im.abs_hi()), eY = max(v2.re.abs_hi(), v2.im.abs_hi());
    if (!isfinite(eX) || !isfinite(eY)) return ret;
    ret.score = max(eX, eY) * 10.0 + 1.0;
    if (max(eX, eY) > 0.25) return ret;
    CIv Xlr = X_lin.range(), Ylr = Y_lin.range();
    CIv iY11(Iv(Y11.real()),Iv(Y11.imag())), iY12(Iv(Y12.real()),Iv(Y12.imag()));
    CIv iY21(Iv(Y21.real()),Iv(Y21.imag())), iY22(Iv(Y22.real()),Iv(Y22.imag()));
    bool saw_bp = false;
    for (double mult : {1.6, 3.2}) {
        double rX = max(1e-9, mul_up(mult, eX)), rY = max(1e-9, mul_up(mult, eY));
        CIv XB(Iv(sub_dn(Xlr.re.lo,rX),add_up(Xlr.re.hi,rX)), Iv(sub_dn(Xlr.im.lo,rX),add_up(Xlr.im.hi,rX)));
        CIv YB(Iv(sub_dn(Ylr.re.lo,rY),add_up(Ylr.re.hi,rY)), Iv(sub_dn(Ylr.im.lo,rY),add_up(Ylr.im.hi,rY)));
        if (XB.im.contains_zero() && YB.im.contains_zero()) continue;
        CIv xbp[5], ybp[5]; xbp[0]=CIv(Iv(1.0)); ybp[0]=CIv(Iv(1.0));
        for(int k=1;k<5;++k){ xbp[k]=xbp[k-1]*XB; ybp[k]=ybp[k-1]*YB; }
        CIv J11, J12, J21, J22;
        for(int i=0;i<5;++i) for(int j=0;j<3;++j){ int ii=c1?(4-i):i, jj=c2?(2-j):j; if(ii==2)continue; CIv cf(S.F1r[ii][jj]); if(i>0) J11=J11+(CIv(Iv((double)i))*cf)*xbp[i-1]*ybp[j]; if(j>0) J12=J12+(CIv(Iv((double)j))*cf)*xbp[i]*ybp[j-1]; }
        for(int i=0;i<3;++i) for(int j=0;j<5;++j){ int ii=c1?(2-i):i, jj=c2?(4-j):j; if(jj==2)continue; CIv cf(S.F2r[ii][jj]); if(i>0) J21=J21+(CIv(Iv((double)i))*cf)*xbp[i-1]*ybp[j]; if(j>0) J22=J22+(CIv(Iv((double)j))*cf)*xbp[i]*ybp[j-1]; }
        CIv K11 = CIv(Iv(1.0)) - (iY11*J11 + iY12*J21), K12 = CIv(Iv(0.0)) - (iY11*J12 + iY12*J22);
        CIv K21 = CIv(Iv(0.0)) - (iY21*J11 + iY22*J21), K22 = CIv(Iv(1.0)) - (iY21*J12 + iY22*J22);
        CIv dX(Iv(-rX,rX),Iv(-rX,rX)), dY(Iv(-rY,rY),Iv(-rY,rY));
        CIv img1 = (CIv(Iv(0.0)) - v1) + K11*dX + K12*dY;
        CIv img2 = (CIv(Iv(0.0)) - v2) + K21*dX + K22*dY;
        double kr = max(div_up(max(img1.re.abs_hi(),img1.im.abs_hi()), rX), div_up(max(img2.re.abs_hi(),img2.im.abs_hi()), rY));
        ret.score = min(ret.score, kr);
        if (max(img1.re.abs_hi(),img1.im.abs_hi()) < rX && max(img2.re.abs_hi(),img2.im.abs_hi()) < rY) {
            Xout = X_lin; Yout = Y_lin;
            Xout.re.rem = Xout.re.rem + Iv(-rX,rX); Xout.im.rem = Xout.im.rem + Iv(-rX,rX);
            Yout.re.rem = Yout.re.rem + Iv(-rY,rY); Yout.im.rem = Yout.im.rem + Iv(-rY,rY);
            if (Xout.im.range().contains_zero() && Yout.im.range().contains_zero()) continue;
            CTM1 q1_t = (c1==0) ? (CTM1(S.op_e1) + CTM1(S.om_e1)*(Xout*Xout)) : (CTM1(S.om_e1) + CTM1(S.op_e1)*(Xout*Xout));
            CTM1 q2_t = (c2==0) ? (CTM1(S.c2m) + CTM1(S.mu)*(Yout*Yout)) : (CTM1(S.mu) + CTM1(S.c2m)*(Yout*Yout));
            if (q1_t.nonzero() && q2_t.nonzero()) { ret.ok = true; ret.score = 0.0; return ret; }
            saw_bp = true;
        }
    }
    if (saw_bp) { ret.score = 1e8; for(int k=0;k<6;++k) ret.sens[k] = 0.0; }
    return ret;
}

struct Node { Iv box[6]; int depth; int nhint; Hint hints[6]; bool prefer_wind = false; };

void self_test_rounding() {
    fesetround(FE_UPWARD);
    double a = 1.0, eps = 1e-17;
    double up = add_up(a, eps), dn = add_dn(a, eps);
    if (!(up > 1.0 && dn == 1.0)) { cerr << "FATAL: scalar FE_UPWARD failed!\n"; exit(99); }
    alignas(32) double va[4]={1.0,1.0,1.0,1.0}, vb[4]={1e-17,1e-17,1e-17,1e-17}, vu[4], vd[4];
    _mm256_store_pd(vu, vadd_up(_mm256_load_pd(va), _mm256_load_pd(vb)));
    _mm256_store_pd(vd, vadd_dn(_mm256_load_pd(va), _mm256_load_pd(vb)));
    for(int i=0;i<4;++i) if (!(vu[i] > 1.0 && vd[i] == 1.0)) { cerr << "FATAL: AVX2 FE_UPWARD failed!\n"; exit(99); }
    alignas(32) double vt[4]={2.0, 2.0, 2.0, 2.0}, vs[4];
    _mm256_store_pd(vs, vsqrt_up(_mm256_load_pd(vt)));
    for(int i=0;i<4;++i) if (!(mul_dn(vs[i], vs[i]) >= 2.0)) { cerr << "FATAL: AVX2 vsqrt_up failed!\n"; exit(99); }
    fesetround(FE_TONEAREST);
}

struct ExclCfg {
    double e_circ;     // exclude boxes strictly inside e1 <= e_circ OR e2 <= e_circ (0 = off)
    double eta_B;      // exclude boxes strictly inside Locus B: e1<=eta_B && e2<=eta_B && cI>=cos(eta_B) (0 = off)
    double coinc_eps;  // exclude boxes strictly inside Coincidence B3 tube (0 = off)
};

// Strict outward-verified exclusion check (returns true ONLY if EVERY point p in box is strictly covered by B2/B3/B4!)
inline bool box_excluded(const Iv box[6], const ExclCfg& ex) {
    // box: [0]=d, [1]=mu, [2]=e1, [3]=alpha, [4]=cI, [5]=beta
    // Exact Iv for e2 = 1 - mu * d^2:
    Iv d2(mul_dn(box[0].lo, box[0].lo), mul_up(box[0].hi, box[0].hi));
    Iv e2 = Iv(1.0) - box[1]*d2;
    if (ex.e_circ > 0.0) {
        if (box[2].hi <= ex.e_circ || e2.hi <= ex.e_circ) return true;
    }
    if (ex.eta_B > 0.0) {
        double cos_eta_up = cos_iv(Iv(ex.eta_B)).hi;
        if (box[2].hi <= ex.eta_B && e2.hi <= ex.eta_B && box[4].lo >= cos_eta_up) return true;
    }
    if (ex.coinc_eps > 0.0 && box[2].lo >= 0.045) {
        // Theorem B3 (#484): e1 >= 0.045, 1-d <= eps_c, |mu-(1-e1)| <= eps_c,
        // max(|Bx|,|By|) <= sqrt(2(1-cI)) <= eps_c, |sin(alpha)| <= eps_c, cos(alpha) > 0
        Iv diff_mu = box[1] - (Iv(1.0) - box[2]);
        double bxy_hi = sqrt_up(max(0.0, mul_up(2.0, sub_up(1.0, box[4].lo))));
        Iv sa = sin_iv(box[3]), ca = cos_iv(box[3]);
        if (sub_up(1.0, box[0].lo) <= ex.coinc_eps && diff_mu.abs_hi() <= ex.coinc_eps &&
            bxy_hi <= ex.coinc_eps && sa.abs_hi() <= ex.coinc_eps && ca.lo > 0.0) return true;
    }
    return false;
}

#include "winding_cert.hpp"
#include "tm2_banach_fast.hpp"

int main(int argc, char** argv) {
    if (argc < 8) {
        cerr << "Usage: " << argv[0] << " d_lo d_hi mu_lo mu_hi e1_lo e1_hi max_depth [todo_bin=-] [e_circ=0] [eta_B=0] [coinc_eps=0] [al_lo=0] [al_hi=PI_HI] [cI_lo=0] [cI_hi=1] [be_lo=0] [be_hi=TWO_PI_HI]\n";
        return 2;
    }
    init_tables();
    self_test_rounding();
    init_wind_tables();

    constexpr double TWO_PI_HI_V = 6.28318530717958712017434663721360266;
    Iv root[6] = {
        {atof(argv[1]), atof(argv[2])},
        {atof(argv[3]), atof(argv[4])},
        {atof(argv[5]), atof(argv[6])},
        {0.0, PI_HI}, {0.0, 1.0}, {0.0, TWO_PI_HI_V}
    };
    int max_depth = atoi(argv[7]);
    string todo_path = (argc > 8) ? argv[8] : "-";
    ExclCfg ex{
        (argc > 9)  ? atof(argv[9])  : 0.0,
        (argc > 10) ? atof(argv[10]) : 0.0,
        (argc > 11) ? atof(argv[11]) : 0.0
    };
    if (argc > 13) root[3] = {atof(argv[12]), atof(argv[13])};
    if (argc > 15) root[4] = {atof(argv[14]), atof(argv[15])};
    if (argc > 17) root[5] = {atof(argv[16]), atof(argv[17])};

    // Initial seed grid: split angles so each initial cell has moderate angular width (~0.4-0.5 rad)
    int n_al = max(1, (int)ceil((root[3].hi - root[3].lo) / 0.45));
    int n_cI = max(1, (int)ceil((root[4].hi - root[4].lo) / 0.25));
    int n_be = max(1, (int)ceil((root[5].hi - root[5].lo) / 0.55));
    int n_d  = max(1, (int)ceil((root[0].hi - root[0].lo) / 0.20));
    int n_mu = max(1, (int)ceil((root[1].hi - root[1].lo) / 0.20));
    int n_e1 = max(1, (int)ceil((root[2].hi - root[2].lo) / 0.20));

    auto grid_pts = [](double lo, double hi, int n) {
        vector<double> v(n+1); v[0]=lo; v[n]=hi;
        for(int i=1;i<n;++i) v[i]=lo + (hi-lo)*((double)i/n);
        return v;
    };
    auto gd=grid_pts(root[0].lo,root[0].hi,n_d), gmu=grid_pts(root[1].lo,root[1].hi,n_mu), ge1=grid_pts(root[2].lo,root[2].hi,n_e1);
    auto gal=grid_pts(root[3].lo,root[3].hi,n_al), gcI=grid_pts(root[4].lo,root[4].hi,n_cI), gbe=grid_pts(root[5].lo,root[5].hi,n_be);

    vector<Node> init_nodes;
    for(int i0=0;i0<n_d;++i0) for(int i1=0;i1<n_mu;++i1) for(int i2=0;i2<n_e1;++i2)
    for(int i3=0;i3<n_al;++i3) for(int i4=0;i4<n_cI;++i4) for(int i5=0;i5<n_be;++i5) {
        Node nd; nd.depth=0; nd.nhint=0;
        nd.box[0]={gd[i0],gd[i0+1]}; nd.box[1]={gmu[i1],gmu[i1+1]}; nd.box[2]={ge1[i2],ge1[i2+1]};
        nd.box[3]={gal[i3],gal[i3+1]}; nd.box[4]={gcI[i4],gcI[i4+1]}; nd.box[5]={gbe[i5],gbe[i5+1]};
        init_nodes.push_back(nd);
    }

    while (init_nodes.size() < 128) {
        vector<Node> nxt; nxt.reserve(init_nodes.size()*2);
        for (auto& nd : init_nodes) {
            int dm = 0; double mw = -1.0;
            for (int k=0; k<6; ++k) { double w = nd.box[k].hi - nd.box[k].lo; if (w > mw) { mw = w; dm = k; } }
            double md = 0.5*(nd.box[dm].lo + nd.box[dm].hi);
            Node L = nd, R = nd; L.box[dm] = Iv(nd.box[dm].lo, md); R.box[dm] = Iv(md, nd.box[dm].hi);
            nxt.push_back(L); nxt.push_back(R);
        }
        init_nodes.swap(nxt);
    }
    atomic<long long> cert_8a{0}, cert_8b_free{0}, excl_cnt{0}, visit_cnt{0}, fail_cnt{0}, c7_calls{0}, c7_ok{0}, init_done{0}, wind_ok{0};
    atomic<int> max_d{0};
    double tot_vol = 1.0; for(int k=0;k<6;++k) tot_vol *= (root[k].hi - root[k].lo);
    double todo_vol_sum = 0.0;
    vector<array<double,12>> todo_boxes;
    bool save_todo = (todo_path != "-" && !todo_path.empty());

    omp_lock_t q_lock; omp_init_lock(&q_lock);
    vector<Node> global_q(init_nodes.rbegin(), init_nodes.rend());
    int working_cnt = 0;
    atomic<int> working_a{0};
    auto t0 = chrono::steady_clock::now();

    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        const int nthreads = omp_get_num_threads();
        vector<Node> stk;
        vector<array<double,12>> local_todo;
        double local_todo_vol = 0.0;
        bool have_work = false;

        while (true) {
            if (fail_cnt.load(memory_order_relaxed) >= 5) break;
            if (stk.empty()) {
                omp_set_lock(&q_lock);
                if (have_work) {
                    --working_cnt;
                    working_a.store(working_cnt, memory_order_relaxed);
                    have_work = false;
                }
                if (!global_q.empty()) {
                    stk.push_back(global_q.back());
                    global_q.pop_back();
                    ++working_cnt;
                    working_a.store(working_cnt, memory_order_relaxed);
                    have_work = true;
                    omp_unset_lock(&q_lock);
                } else {
                    bool all_done = (working_cnt == 0);
                    omp_unset_lock(&q_lock);
                    if (all_done) break;
                    _mm_pause();
                    continue;
                }
            } else if (stk.size() >= 2 && working_a.load(memory_order_relaxed) < nthreads) {
                omp_set_lock(&q_lock);
                if (global_q.empty() && stk.size() >= 2) {
                    global_q.push_back(stk.front());
                    stk.erase(stk.begin());
                }
                omp_unset_lock(&q_lock);
            }
            Node nd = stk.back(); stk.pop_back();
            long long vc = visit_cnt.fetch_add(1, memory_order_relaxed) + 1;
            if ((vc & 0xFFFF) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
                #pragma omp critical
                cerr << "  [prog] q=" << global_q.size() << " act=" << working_a.load()
                     << " vis=" << vc << " cert=" << cert_8a.load() << " wind=" << wind_ok.load()
                     << " maxd=" << max_d.load()
                     << " c7=" << c7_ok.load() << "/" << c7_calls.load() << " t=" << setprecision(1) << fixed << el << "s\n" << flush;
            }

                if (box_excluded(nd.box, ex)) {
                    excl_cnt.fetch_add(1, memory_order_relaxed);
                    continue;
                }
                WindFailInfo wf;

                // Turbo-V3 Dispatch (#531 Item 5):
                //   depth <= 12: direct ultra-fast TM4 (zero shallow TM2 box bloat!)
                //   depth >= 13: fast 28-coeff SysC1_2 + tm2_banach_turbo -> ~15 us WIND -> lazy TM4!
                bool wind_near = false;
                vector<tuple<int,int,CTM2,CTM2>> ok2;
                vector<pair<double, array<double,6>>> evals, fail_evals;
                vector<bool> eval_tm4;
                vector<Hint> updated_hints;
                SysC1_4 S;
                bool has_S = false;
                auto ensure_S = [&]() { if (!has_S) { S = build_sys_c1_4(nd.box); has_S = true; } };

                auto add_ok2 = [&](int hc1, int hc2, const CTM2& X, const CTM2& Y, int stop_at) -> bool {
                    for (auto& [gc1,gc2,gX,gY] : ok2) {
                        CTM2 Xc(X.re,-X.im), Yc(Y.re,-Y.im);
                        auto eq2=[](int ca,const CTM2& A,int cb,const CTM2& B){ return (ca==cb)?!ctm2_nonzero(A-B):!ctm2_nonzero(A*B-CTM2(1.0)); };
                        if ((eq2(hc1,X,gc1,gX)&&eq2(hc2,Y,gc2,gY)) || (eq2(hc1,Xc,gc1,gX)&&eq2(hc2,Yc,gc2,gY))) return false;
                    }
                    ok2.push_back({hc1,hc2,X,Y});
                    return ((int)ok2.size() >= stop_at);
                };

                bool done8a = false;
                if (nd.depth <= 12) {
                    ensure_S();
                    auto try_list_4 = [&](const Hint* arr, int n, int stop_at) {
                        for (int r=0; r<n; ++r) {
                            Hint h = arr[r];
                            bool pre_dup = false;
                            for (auto& u : updated_hints) {
                                complex<double> ux = (u.c1==h.c1)?u.x0:(abs(u.x0)>1e-8?1.0/u.x0:1e9);
                                complex<double> uy = (u.c2==h.c2)?u.y0:(abs(u.y0)>1e-8?1.0/u.y0:1e9);
                                if ((abs(ux-h.x0)<2e-2 && abs(uy-h.y0)<2e-2) || (abs(conj(ux)-h.x0)<2e-2 && abs(conj(uy)-h.y0)<2e-2)) { pre_dup=true; break; }
                            }
                            if (pre_dup) continue;
                            CTM4 X4, Y4;
                            RootEval ev = tm4_banach_turbo3(S, h.c1, h.c2, h.x0, h.y0, X4, Y4);
                            bool mdup = false;
                            for (auto& u : updated_hints) {
                                complex<double> ux = (u.c1==h.c1)?u.x0:(abs(u.x0)>1e-8?1.0/u.x0:1e9);
                                complex<double> uy = (u.c2==h.c2)?u.y0:(abs(u.y0)>1e-8?1.0/u.y0:1e9);
                                if ((abs(ux-h.x0)<1e-3 && abs(uy-h.y0)<1e-3) || (abs(conj(ux)-h.x0)<1e-3 && abs(conj(uy)-h.y0)<1e-3)) { mdup=true; break; }
                            }
                            if (mdup) continue;
                            array<double,6> sa; for(int k=0;k<6;++k) sa[k]=ev.sens[k];
                            evals.push_back({ev.score, sa}); updated_hints.push_back(h);
                            if (!ev.ok) { fail_evals.push_back({ev.score, sa}); continue; }
                            if (add_ok2(h.c1, h.c2, trunc_ctm2(X4), trunc_ctm2(Y4), stop_at)) return true;
                        }
                        return false;
                    };
                    if (nd.nhint >= 2) {
                        done8a = try_list_4(nd.hints, min(nd.nhint, 4), 2);
                    }
                    if (!done8a && (nd.nhint < 2 || nd.depth % 5 == 4 || nd.depth == max_depth || fail_evals.empty())) {
                        fesetround(FE_TONEAREST);
                        auto cands = find_c1_roots(nd.box[0].mid(), nd.box[1].mid(), nd.box[2].mid(), nd.box[3].mid(), nd.box[4].mid(), nd.box[5].mid(), nd.box[1].lo);
                        fesetround(FE_UPWARD);
                        if (!cands.empty()) {
                            done8a = try_list_4(cands.data(), (int)cands.size(), 2);
                        }
                    }
                } else {
                    SysC1_2 S2 = build_sys_c1_2(nd.box);
                    auto try_list_2 = [&](const Hint* arr, int n, int stop_at) {
                        for (int r=0; r<n; ++r) {
                            Hint h = arr[r];
                            bool pre_dup = false;
                            for (auto& u : updated_hints) {
                                complex<double> ux = (u.c1==h.c1)?u.x0:(abs(u.x0)>1e-8?1.0/u.x0:1e9);
                                complex<double> uy = (u.c2==h.c2)?u.y0:(abs(u.y0)>1e-8?1.0/u.y0:1e9);
                                if ((abs(ux-h.x0)<2e-2 && abs(uy-h.y0)<2e-2) || (abs(conj(ux)-h.x0)<2e-2 && abs(conj(uy)-h.y0)<2e-2)) { pre_dup=true; break; }
                            }
                            if (pre_dup) continue;
                            CTM2 X2, Y2;
                            RootEval ev = tm2_banach_turbo(S2, h.c1, h.c2, h.x0, h.y0, X2, Y2, true);
                            bool mdup = false;
                            for (auto& u : updated_hints) {
                                complex<double> ux = (u.c1==h.c1)?u.x0:(abs(u.x0)>1e-8?1.0/u.x0:1e9);
                                complex<double> uy = (u.c2==h.c2)?u.y0:(abs(u.y0)>1e-8?1.0/u.y0:1e9);
                                if ((abs(ux-h.x0)<1e-3 && abs(uy-h.y0)<1e-3) || (abs(conj(ux)-h.x0)<1e-3 && abs(conj(uy)-h.y0)<1e-3)) { mdup=true; break; }
                            }
                            if (mdup) continue;
                            array<double,6> sa; for(int k=0;k<6;++k) sa[k]=ev.sens[k];
                            evals.push_back({ev.score, sa}); eval_tm4.push_back(ev.tm4_worthy); updated_hints.push_back(h);
                            if (!ev.ok) { fail_evals.push_back({ev.score, sa}); continue; }
                            if (add_ok2(h.c1, h.c2, X2, Y2, stop_at)) return true;
                        }
                        return false;
                    };
                    if (nd.nhint >= 2) {
                        done8a = try_list_2(nd.hints, min(nd.nhint, 4), 2);
                    }
                    if (!done8a && (nd.nhint < 2 || nd.depth % 5 == 4 || nd.depth == max_depth || fail_evals.empty())) {
                        fesetround(FE_TONEAREST);
                        auto cands = find_c1_roots(nd.box[0].mid(), nd.box[1].mid(), nd.box[2].mid(), nd.box[3].mid(), nd.box[4].mid(), nd.box[5].mid(), nd.box[1].lo);
                        fesetround(FE_UPWARD);
                        if (!cands.empty()) {
                            done8a = try_list_2(cands.data(), (int)cands.size(), 2);
                        }
                    }
                }

                // Stage 2: ~15 us pre-screened 1D Winding BEFORE lazy TM4 for depth >= 14 (or fine boxes)!
                bool try_wind = (nd.depth >= 14) ||
                                (nd.box[2].lo < 0.26 && nd.depth >= 12) ||
                                ((nd.box[0].hi - nd.box[0].lo) < 0.025 && (nd.box[1].hi - nd.box[1].lo) < 0.025 &&
                                 (nd.box[2].hi - nd.box[2].lo) < 0.015 && (nd.box[4].hi - nd.box[4].lo) < 0.02);
                if (!done8a && try_wind) {
                    if (try_certify_winding_c1(nd.box, &wf)) {
                        done8a = true;
                        wind_ok.fetch_add(1, memory_order_relaxed);
                    } else if ((nd.depth >= 20 || (nd.box[2].lo < 0.26 && nd.depth >= 15)) && wf.ratio < 2.4) {
                        wind_near = true;
                    }
                }

                if (!done8a && nd.box[0].hi <= 0.12) {
                    ensure_S();
                    if (certify_d0_perp_anti(S, nd.box)) done8a = true;
                }

                // Stage 3: LAZY SysC1_4 for depth >= 13 on ALL hints that passed lmove <= 1.05 in TM2 (or deep fallback)!
                if (!done8a && nd.depth >= 13 && !updated_hints.empty()) {
                    vector<int> close_idx;
                    for (size_t i=0; i<evals.size(); ++i) {
                        if (evals[i].first <= 0.0) continue;
                        double lm = 0.0; for (int k=0; k<6; ++k) lm += evals[i].second[k];
                        if ((evals[i].first < 1e7 && (evals[i].first < 2.8 || lm < 0.60)) ||
                            (i < eval_tm4.size() && eval_tm4[i] && (lm < 0.60 || nd.depth >= 24)) ||
                            nd.depth >= 48) close_idx.push_back((int)i);
                    }
                    if (!close_idx.empty()) {
                        sort(close_idx.begin(), close_idx.end(), [&](int a, int b){ return evals[a].first < evals[b].first; });
                        ensure_S();
                        int max_try = (nd.depth >= 32) ? (int)close_idx.size() : min(4, (int)close_idx.size());
                        for (int ti = 0; ti < max_try; ++ti) {
                            int idx = close_idx[ti];
                            Hint h = updated_hints[idx];
                            CTM4 X4, Y4;
                            RootEval ev = tm4_banach_turbo3(S, h.c1, h.c2, h.x0, h.y0, X4, Y4);
                            if (ev.ok) {
                                evals[idx].first = 0.0;
                                if (add_ok2(h.c1, h.c2, trunc_ctm2(X4), trunc_ctm2(Y4), 2)) { done8a = true; break; }
                            } else if (ev.score < evals[idx].first) {
                                array<double,6> sa; for(int k=0;k<6;++k) sa[k]=ev.sens[k];
                                evals[idx] = {ev.score, sa};
                                fail_evals.push_back({ev.score, sa});
                            }
                        }
                    }
                }

                if (!done8a && nd.depth >= 18 && !updated_hints.empty()) {
                    for (size_t i=0; i<updated_hints.size() && !done8a; ++i) {
                        for (size_t j=i+1; j<updated_hints.size() && !done8a; ++j) {
                            if (updated_hints[i].c1 != updated_hints[j].c1 || updated_hints[i].c2 != updated_hints[j].c2) continue;
                            if (max(abs(updated_hints[i].x0 - updated_hints[j].x0), abs(updated_hints[i].y0 - updated_hints[j].y0)) < 0.16) {
                                ensure_S();
                                complex<double> xm = 0.5*(updated_hints[i].x0 + updated_hints[j].x0);
                                complex<double> ym = 0.5*(updated_hints[i].y0 + updated_hints[j].y0);
                                if (certify_double_nonreal_root(S, updated_hints[i].c1, updated_hints[i].c2, xm, ym)) done8a = true;
                            }
                        }
                    }
                    if (!done8a && nd.depth >= 28) {
                        for (size_t i=0; i<updated_hints.size() && !done8a; ++i) {
                            if (evals[i].first > 0.0 && evals[i].first < 15.0) {
                                ensure_S();
                                if (certify_double_nonreal_root(S, updated_hints[i].c1, updated_hints[i].c2, updated_hints[i].x0, updated_hints[i].y0)) done8a = true;
                            }
                        }
                    }
                }
                bool wt_ok = false;
                double wt_inv_s2_hi = 1e9;
                if (!done8a && nd.box[1].hi <= 0.25 && nd.box[2].hi <= 0.9999) {
                    ensure_S();
                    vector<tuple<int,int,CTM4,CTM4>> ok4;
                    ok4.reserve(ok2.size());
                    for (auto& [gc1, gc2, gX, gY] : ok2) {
                        CTM4 X4, Y4;
                        X4.re.c = gX.re.c; X4.im.c = gX.im.c; Y4.re.c = gY.re.c; Y4.im.c = gY.im.c;
                        for(int k=0;k<6;++k){ X4.re.g[k]=gX.re.g[k]; X4.im.g[k]=gX.im.g[k]; Y4.re.g[k]=gY.re.g[k]; Y4.im.g[k]=gY.im.g[k]; }
                        for(int m=0;m<21;++m){ X4.re.q[m]=gX.re.q[m]; X4.im.q[m]=gX.im.q[m]; Y4.re.q[m]=gY.re.q[m]; Y4.im.q[m]=gY.im.q[m]; }
                        X4.re.rem = gX.re.rem; X4.im.rem = gX.im.rem; Y4.re.rem = gY.re.rem; Y4.im.rem = gY.im.rem;
                        ok4.push_back({gc1, gc2, X4, Y4});
                    }
                    double wt_sens[6]{}; double wt_score = 1e9;
                    if (certify_small_mu_blowup(S, nd.box, ok4, wt_sens, wt_score, 0.0, &wt_inv_s2_hi)) {
                        wt_ok = true;
                        if ((int)ok2.size() >= 1) done8a = true;
                    } else if (wt_score < 1e8) {
                        array<double,6> wsa; for(int k=0;k<6;++k) wsa[k]=wt_sens[k];
                        fail_evals.push_back({wt_score, wsa});
                    }
                }
                if (!done8a && ((int)ok2.size() >= 1 || wt_ok) && nd.box[0].hi <= 0.006) {
                    Iv ca = cos_iv(nd.box[3]), sa = sin_iv(nd.box[3]), cb = cos_iv(nd.box[5]), sb = sin_iv(nd.box[5]);
                    Iv hp = Iv(0.5)*(Iv(1.0) + nd.box[4]), hm = Iv(0.5)*(Iv(1.0) - nd.box[4]);
                    Iv Px_r = hp*ca + hm*cb, Py_r = hp*sa + hm*sb;
                    Iv Del_r = (Iv(1.0) + nd.box[2])*(Py_r*Py_r) - nd.box[2];
                    if (Px_r.abs_hi() <= 0.025 && Del_r.abs_hi() <= 0.06) {
                        c7_calls.fetch_add(1, memory_order_relaxed);
                        double r_s_c7 = 0.0;
                        if (d0_crit7::certify_d0_crit7_box(nd.box, r_s_c7)) {
                            c7_ok.fetch_add(1, memory_order_relaxed);
                            for (auto& [gc1, gc2, gX, gY] : ok2) {
                                CIv gYr = gY.range();
                                if ((gc2 == 0 && r_s_c7 < civ_abs_lo(gYr)) || (gc2 == 1 && mul_up(r_s_c7, gYr.abs_hi()) < 1.0)) {
                                    done8a = true; break;
                                }
                            }
                            if (!done8a && wt_ok && mul_up(wt_inv_s2_hi, r_s_c7) < 1.0) {
                                done8a = true;
                            }
                        }
                    }
                }
                if (done8a) {
                    cert_8a.fetch_add(1, memory_order_relaxed);
                    int cur=max_d.load(); while(nd.depth>cur && !max_d.compare_exchange_weak(cur, nd.depth)) {}
                    if ((int)ok2.size() >= 3) {
                        cert_8b_free.fetch_add(1, memory_order_relaxed);
                    } else {
                        double bv = 1.0; for(int k=0;k<6;++k) bv *= (nd.box[k].hi - nd.box[k].lo);
                        local_todo_vol += bv;
                        if (save_todo) {
                            array<double,12> rec;
                            for(int k=0;k<6;++k){ rec[2*k]=nd.box[k].lo; rec[2*k+1]=nd.box[k].hi; }
                            local_todo.push_back(rec);
                        }
                    }
                    continue;
                }
                if (nd.depth >= max_depth) {
                    if (fail_cnt.fetch_add(1, memory_order_relaxed) < 5) {
                        #pragma omp critical
                        {
                            cerr << "[FAIL d=" << nd.depth << "] box:";
                            for(int k=0;k<6;++k) cerr << " [" << setprecision(8) << nd.box[k].lo << "," << nd.box[k].hi << "]";
                            cerr << "\n";
                        }
                    }
                    continue;
                }

                vector<int> ord(evals.size()); for(int r=0;r<(int)ord.size();++r) ord[r]=r;
                sort(ord.begin(), ord.end(), [&](int a, int b){ return evals[a].first < evals[b].first; });
                sort(fail_evals.begin(), fail_evals.end(), [](auto& a, auto& b){ return a.first < b.first; });
                double sens_pick[6]{};
                if (wind_near) {
                    double max_s = 0.0; for (int k=0;k<6;++k) max_s = max(max_s, wf.sens[k]);
                    if (max_s > 0.0) for (int k=0;k<6;++k) sens_pick[k] = wf.sens[k] / max_s;
                } else {
                    int n_cert = (int)ok2.size() + (wt_ok ? 1 : 0);
                    int need_idx = max(0, (2 - n_cert) - 1);
                    if ((int)fail_evals.size() > need_idx) for(int k=0;k<6;++k) sens_pick[k]=fail_evals[need_idx].second[k];
                    else if (!fail_evals.empty()) for(int k=0;k<6;++k) sens_pick[k]=fail_evals[0].second[k];
                }
                static constexpr double AX_SC[6] = {0.15, 0.15, 0.15, 0.20, 0.15, 0.20};
                int dim=0, k_wide=0; double best_s=-1.0, max_wn=-1.0;
                double wn[6];
                double be_wt = max(0.05, sqrt_up(max(0.0, 0.5 * sub_up(1.0, nd.box[4].lo)))); // hm*h_be^2 scales with sqrt(hm)*h_be!
                for(int k=0;k<6;++k) {
                    wn[k] = (k == 5 ? be_wt * nd.box[k].width_up() : nd.box[k].width_up()) / AX_SC[k];
                    if (wn[k] > max_wn) { max_wn = wn[k]; k_wide = k; }
                    double s = sens_pick[k] > 1e-9 ? sens_pick[k] : wn[k];
                    if (s > best_s) { best_s = s; dim = k; }
                }
                if (max_wn > 4.0 * wn[dim]) dim = k_wide;
                double mid = nd.box[dim].mid();
                Node cL=nd, cR=nd;
                cL.box[dim]=Iv(nd.box[dim].lo, mid); cL.depth=nd.depth+1; cL.prefer_wind=false;
                cR.box[dim]=Iv(mid, nd.box[dim].hi); cR.depth=nd.depth+1; cR.prefer_wind=false;
                int nh=min((int)ord.size(), 6); cL.nhint=cR.nhint=nh;
                for(int r=0;r<nh;++r) cL.hints[r]=cR.hints[r]=updated_hints[ord[r]];
                stk.push_back(cR); stk.push_back(cL);
        }
        fesetround(FE_TONEAREST);
        #pragma omp critical
        {
            todo_vol_sum += local_todo_vol;
            if (save_todo && !local_todo.empty()) todo_boxes.insert(todo_boxes.end(), local_todo.begin(), local_todo.end());
        }
    }
    omp_destroy_lock(&q_lock);

    if (save_todo && !todo_boxes.empty()) {
        ofstream ofs(todo_path, ios::binary);
        uint64_t n = todo_boxes.size();
        ofs.write((const char*)&n, sizeof(n));
        ofs.write((const char*)todo_boxes.data(), n * sizeof(array<double,12>));
    }

    double secs = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    long long c8a = cert_8a.load(), c8b = cert_8b_free.load(), ntodo = c8a - c8b;
    cout << "[CHART1] d=[" << root[0].lo << "," << root[0].hi << "] mu=[" << root[1].lo << "," << root[1].hi
         << "] e1=[" << root[2].lo << "," << root[2].hi << "] "
         << "CERT_8A=" << c8a << " WIND=" << wind_ok.load() << " EXCL=" << excl_cnt.load()
         << " "
         << "VISIT=" << visit_cnt.load() << " FAIL=" << fail_cnt.load() << " MAXD=" << max_d.load()
         << " TIME=" << setprecision(2) << secs << "s (" << setprecision(0) << (visit_cnt.load()/max(1e-6,secs)) << " box/s)\n" << flush;
    return (fail_cnt.load() == 0) ? 0 : 1;
}
