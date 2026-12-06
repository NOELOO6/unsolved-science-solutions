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
    TM4 nu, s2, e1, e2, c2m, op_e1, om_e1, mu; // mu = TM4(1.0) so q2 = c2m + 1*tau2^2!
    TM4 F1[5][3], F2[3][5];
    Iv F1r[5][3], F2r[3][5];
};
SysC1_4 build_sys_c1_4(const Iv box[6]) {
    SysC1_4 S;
    S.nu=iv_to_tm4(box[0],0); S.s2=iv_to_tm4(box[1],1); S.e1=iv_to_tm4(box[2],2);
    double am=box[3].mid(), ah=max(sub_up(box[3].hi,am),sub_up(am,box[3].lo));
    TM4 ca=cos_tm4(am,ah,3), sa=sin_tm4(am,ah,3);
    TM4 cI=iv_to_tm4(box[4],4);
    double bm=box[5].mid(), bh=max(sub_up(box[5].hi,bm),sub_up(bm,box[5].lo));
    TM4 cb=cos_tm4(bm,bh,5), sb=sin_tm4(bm,bh,5);
    TM4 hp=0.5*(TM4(1.0)+cI), hm=0.5*(TM4(1.0)-cI);
    TM4 Px=mul_lin_gen(hp,ca)+mul_lin_gen(hm,cb), Py=mul_lin_gen(hp,sa)+mul_lin_gen(hm,sb);
    TM4 Qx=mul_lin_gen(hm,sb)-mul_lin_gen(hp,sa), Qy=mul_lin_gen(hp,ca)-mul_lin_gen(hm,cb);

    TM4 s2sq=mul_lin_gen(S.s2,S.s2);
    S.e2=TM4(1.0)-s2sq; S.c2m=TM4(2.0)-s2sq; S.op_e1=TM4(1.0)+S.e1; S.om_e1=TM4(1.0)-S.e1; S.mu=TM4(1.0);
    TM4 op2=mul_lin_gen(S.op_e1,S.op_e1), om2=mul_lin_gen(S.om_e1,S.om_e1);
    TM4 q1PT[5]={op2*Py, (-2.0)*mul_lin_gen(S.op_e1,Px), TM4(0.0), (-2.0)*mul_lin_gen(S.om_e1,Px), -(om2*Py)};
    TM4 q1QT[5]={op2*Qy, (-2.0)*mul_lin_gen(S.op_e1,Qx), TM4(0.0), (-2.0)*mul_lin_gen(S.om_e1,Qx), -(om2*Qy)};
    TM4 nus2sq=mul_lin_gen(S.nu,s2sq), two_nus2=2.0*mul_lin_gen(S.nu,S.s2), neg_nu=-S.nu;
    TM4 two_e1_c2m=2.0*mul_lin_gen(S.e1,S.c2m), two_e1=2.0*S.e1;
    for(int i=0;i<5;++i) if(i!=2){ S.F1[i][0]=nus2sq*q1PT[i]; S.F1[i][1]=two_nus2*q1QT[i]; S.F1[i][2]=neg_nu*q1PT[i]; }
    S.F1[1][0]=S.F1[1][0]-two_e1_c2m; S.F1[3][0]=S.F1[3][0]-two_e1_c2m;
    S.F1[1][2]=S.F1[1][2]-two_e1;     S.F1[3][2]=S.F1[3][2]-two_e1;

    TM4 c2m2=S.c2m*S.c2m, s2_c2m2=mul_lin_gen(S.s2,c2m2), two_c2m=2.0*S.c2m;
    TM4 U1P[3]={Px,2.0*Py,-Px}, U1Q[3]={Qx,2.0*Qy,-Qx};
    TM4 two_e2nu=2.0*(S.e2*S.nu), two_e2nu_op=two_e2nu*S.op_e1, two_e2nu_om=two_e2nu*S.om_e1;
    TM4 two_e2nus2_op=two_e2nu_op*s2sq, two_e2nus2_om=two_e2nu_om*s2sq;
    for(int i=0;i<3;++i){
        S.F2[i][0]=s2_c2m2*U1Q[i]; S.F2[i][1]=-(two_c2m*U1P[i]); S.F2[i][2]=TM4(0.0);
        S.F2[i][3]=(-2.0)*U1P[i];  S.F2[i][4]=-(mul_lin_gen(S.s2,U1Q[i]));
    }
    S.F2[0][1]=S.F2[0][1]-two_e2nus2_op; S.F2[2][1]=S.F2[2][1]-two_e2nus2_om;
    S.F2[0][3]=S.F2[0][3]-two_e2nu_op;   S.F2[2][3]=S.F2[2][3]-two_e2nu_om;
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
    //   a+b == 0 (1 entry):  CTM4 (G1_40, G2_40)
    //   a+b == 1 (2 entries): CTM3 (G1_1[2], G2_1[2])
    //   a+b == 2 (3 entries): CTM2 (G1_3[3], G2_3[3])
    //   a+b == 3 (4 entries): CTM2 (G1_2[4], G2_2[4])
    //   a+b >= 4: scalar center + CIv range!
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

    // Exact FE_UPWARD algebraic degree-by-degree L1 norms of dx, dy (ZERO CTM4 multiplies!)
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

    // Exact algebraic FE_UPWARD bound on |G_r(dx, dy)| (all deg 1..4 cancel identically up to center mismatch + Higham FP error!)
    auto eval_G0_alg = [&](int comp, const CTM4& G40, const CTM3 G1[2], const CTM2 G3[3], const CTM2 G2[4],
                           const complex<double> Gc[5][5], const CIv Gr[5][5]) -> double {
        auto rem_abs = [](const Iv& rr, const Iv& ri) {
            double a=rr.abs_hi(), b=ri.abs_hi();
            return sqrt_up(add_up(mul_up(a,a), mul_up(b,b)));
        };
        auto lin_norm = [](const double* gr, const double* gi) {
            double s=0; for(int k=0;k<6;++k) s=add_up(s, sqrt_up(add_up(mul_up(gr[k],gr[k]), mul_up(gi[k],gi[k])))); return s;
        };
        // 1. Center residual |G_c[0][0]| + linear center mismatch |G_c[1][0]-d_{r,1}|*rdx + |G_c[0][1]-d_{r,2}|*rdy
        double c0_abs = cnorm_up(Gc[0][0]);
        complex<double> mis_x = (comp==0) ? (Gc[1][0] - complex<double>(1.0, 0.0)) : Gc[1][0];
        complex<double> mis_y = (comp==1) ? (Gc[0][1] - complex<double>(1.0, 0.0)) : Gc[0][1];
        // Note: compute mis_x, mis_y magnitude rigorously via Iv subtraction!
        double mx_re = (comp==0) ? max(fabs(sub_dn(Gc[1][0].real(),1.0)), fabs(sub_up(Gc[1][0].real(),1.0))) : fabs(Gc[1][0].real());
        double my_re = (comp==1) ? max(fabs(sub_dn(Gc[0][1].real(),1.0)), fabs(sub_up(Gc[0][1].real(),1.0))) : fabs(Gc[0][1].real());
        double mis_x_a = sqrt_up(add_up(mul_up(mx_re,mx_re), mul_up(Gc[1][0].imag(),Gc[1][0].imag())));
        double mis_y_a = sqrt_up(add_up(mul_up(my_re,my_re), mul_up(Gc[0][1].imag(),Gc[0][1].imag())));
        (void)mis_x; (void)mis_y;
        double lin_mis = add_up(mul_up(mis_x_a, rdx), mul_up(mis_y_a, rdy));

        double rem_sum = rem_abs(G40.re.rem, G40.im.rem);
        double tail_sum = 0.0;
        double s_234 = add_up(add_up(add_up(x2, x3), x4), add_up(add_up(y2, y3), y4));
        // G40 deg 2..4 norms into s_234
        s_234 = add_up(s_234, add_up(avx_chypot_sum_up(G40.re.q, G40.im.q, 24),
                              add_up(avx_chypot_sum_up(G40.re.t, G40.im.t, 56),
                                     avx_chypot_sum_up(G40.re.f, G40.im.f, 128))));

        auto acc_poly = [&](const double Pn[6], const double Mn[6]) {
            double Pr[6]; pmul5(Pn, Mn, Pr);
            tail_sum = add_up(tail_sum, Pr[5]);
            s_234 = add_up(s_234, add_up(add_up(Pr[2], Pr[3]), Pr[4]));
        };
        // a+b == 1 (G1[0]*dx, G1[1]*dy): deg 1..3 polynomial part + rem
        {
            double P1x[6]={0, lin_norm(G1[0].re.g,G1[0].im.g), avx_chypot_sum_up(G1[0].re.q,G1[0].im.q,24), avx_chypot_sum_up(G1[0].re.t,G1[0].im.t,56), 0, 0};
            double P1y[6]={0, lin_norm(G1[1].re.g,G1[1].im.g), avx_chypot_sum_up(G1[1].re.q,G1[1].im.q,24), avx_chypot_sum_up(G1[1].re.t,G1[1].im.t,56), 0, 0};
            acc_poly(P1x, Xn); acc_poly(P1y, Yn);
            rem_sum = add_up(rem_sum, add_up(mul_up(rem_abs(G1[0].re.rem,G1[0].im.rem), rdx),
                                             mul_up(rem_abs(G1[1].re.rem,G1[1].im.rem), rdy)));
        }
        // a+b == 2 (G3[0]*dx^2, G3[1]*dx*dy, G3[2]*dy^2): deg 0..2 polynomial part + rem
        const double* M2[3] = {XX, XY, YY};
        double r2[3] = {rxp[2], mul_up(rdx, rdy), ryp[2]};
        for(int idx=0;idx<3;++idx){
            double P2[6]={cnorm_up({G3[idx].re.c,G3[idx].im.c}), lin_norm(G3[idx].re.g,G3[idx].im.g), avx_chypot_sum_up(G3[idx].re.q,G3[idx].im.q,24), 0, 0, 0};
            acc_poly(P2, M2[idx]);
            rem_sum = add_up(rem_sum, mul_up(rem_abs(G3[idx].re.rem,G3[idx].im.rem), r2[idx]));
        }
        // a+b == 3 (G2[0..3] * dx^{3-k} dy^k): deg 0..2 polynomial part (deg 2 goes into tail!) + rem
        const double* M3[4] = {XXX, XXY, XYY, YYY};
        double r3[4] = {rxp[3], mul_up(rxp[2],rdy), mul_up(rdx,ryp[2]), ryp[3]};
        for(int idx=0;idx<4;++idx){
            double P3[6]={cnorm_up({G2[idx].re.c,G2[idx].im.c}), lin_norm(G2[idx].re.g,G2[idx].im.g), avx_chypot_sum_up(G2[idx].re.q,G2[idx].im.q,24), 0, 0, 0};
            acc_poly(P3, M3[idx]);
            rem_sum = add_up(rem_sum, mul_up(rem_abs(G2[idx].re.rem,G2[idx].im.rem), r3[idx]));
        }
        // a+b == 4: deg 0 center + (Gr - Gc) remainder!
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
        // a+b >= 5: direct interval bound
        double rr = 0.0;
        for(int a=0;a<5;++a) for(int b=0;b<5;++b) if(!(a>2&&b>2) && a+b>=5)
            rr = add_up(rr, mul_up(Gr[a][b].abs_hi(), mul_up(rxp[a], ryp[b])));
        // Higham FP rounding error of fps (max chain depth <= 118 u_dir < 2.7e-14 < 1e-13!)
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
vector<Hint> find_c1_roots(double nu, double s2, double e1, double alpha, double cI, double beta) {
    double nu_orig=nu, s2_orig=s2, e1_orig=e1; nu = max(0.015, nu); s2 = min(0.985, max(0.02, s2)); e1 = min(0.9995, max(0.02, e1)); alpha += 1e-5; beta += 1.3e-5; cI = min(0.999, max(5e-3, cI));
    double hp=0.5*(1.0+cI), hm=0.5*(1.0-cI);
    double Px=hp*cos(alpha)+hm*cos(beta), Py=hp*sin(alpha)+hm*sin(beta);
    double Qx=hm*sin(beta)-hp*sin(alpha), Qy=hp*cos(alpha)-hm*cos(beta);
    double s2sq=s2*s2, e2=1.0-s2sq, b1=sqrt(max(1e-14,1.0-e1*e1)), b2=sqrt(max(1e-14,1.0-e2*e2));
    double a2_rat = nu*(1.0-e1*e1)/max(1e-12, 2.0-s2sq);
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
    vector<Hint> out; double k1=sqrt((1.0+e1)/(1.0-e1)), k2tau=sqrt(2.0-s2sq);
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
        complex<double> t1=k1*complex<double>(0,-1)*(z1-1.0)/(z1+1.0), tau2=k2tau*complex<double>(0,-1)*(z2-1.0)/(z2+1.0);
        if (!isfinite(t1.real())||!isfinite(t1.imag())||!isfinite(tau2.real())||!isfinite(tau2.imag())) continue;
        if (abs(t1.imag()) < 1e-4 && abs(tau2.imag()) < 1e-4) continue;
        if (abs(tau2) > 1e12) tau2 = 1e12; if (abs(t1) > 1e12) t1 = 1e12;
        int c1=(abs(t1)>1.0)?1:0, c2=(abs(tau2)>1.0)?1:0;
        out.push_back({c1, c2, c1?(1.0/t1):t1, c2?(1.0/tau2):tau2});
    }
    if (e1_orig > 0.985) {
        // Exact e1=1 parabola 5x5 Sylvester in (t1, tau2) — zero 1-e1 singularity all the way to e1=1.0!
        double s2u = max(0.01, s2_orig), nuu = max(0.01, nu_orig);
        double s2sq_u = s2u*s2u, e2u = 1.0 - s2sq_u, c2mu = 2.0 - s2sq_u;
        double al0 = alpha, be0 = beta, hp0 = 0.5*(1.0 + cI), hm0 = 0.5*(1.0 - cI);
        double Px0 = hp0*cos(al0) + hm0*cos(be0), Py0 = hp0*sin(al0) + hm0*sin(be0);
        double Qx0 = hm0*sin(be0) - hp0*sin(al0), Qy0 = hp0*cos(al0) - hm0*cos(be0);
        auto get_ab = [&](complex<double> y, complex<double> a[4], complex<double> b[3]) {
            complex<double> y2 = y*y, y3 = y2*y, y4 = y2*y2;
            complex<double> pfac = nuu*(s2sq_u - y2), qfac = 2.0*nuu*s2u*y;
            a[0] = 4.0*Py0*pfac + 4.0*Qy0*qfac;
            a[1] = -4.0*Px0*pfac - 4.0*Qx0*qfac - 2.0*(c2mu + y2);
            a[2] = 0.0;
            a[3] = -2.0*(c2mu + y2);
            double c2m2u = c2mu*c2mu;
            b[0] = s2u*c2m2u*Qx0 - (2.0*c2mu*Px0 + 4.0*e2u*nuu*s2sq_u)*y - (2.0*Px0 + 4.0*e2u*nuu)*y3 - s2u*Qx0*y4;
            b[1] = 2.0*s2u*c2m2u*Qy0 - 4.0*c2mu*Py0*y - 4.0*Py0*y3 - 2.0*s2u*Qy0*y4;
            b[2] = -s2u*c2m2u*Qx0 + 2.0*c2mu*Px0*y + 2.0*Px0*y3 + s2u*Qx0*y4;
        };
        auto sylv5 = [&](complex<double> y) {
            complex<double> a[4], b[3], M[5][5]{};
            get_ab(y, a, b);
            for(int r=0;r<2;++r) for(int c=0;c<4;++c) M[r][r+c] = a[3-c];
            for(int r=0;r<3;++r) for(int c=0;c<3;++c) M[2+r][r+c] = b[2-c];
            complex<double> det = 1.0;
            for(int i=0;i<5;++i){
                int piv=i; double mv=abs(M[i][i]);
                for(int r=i+1;r<5;++r) if(abs(M[r][i])>mv){mv=abs(M[r][i]);piv=r;}
                if(mv<1e-30) return complex<double>(0.0);
                if(piv!=i){ for(int c=i;c<5;++c) swap(M[i][c],M[piv][c]); det=-det; }
                det *= M[i][i];
                for(int r=i+1;r<5;++r){ complex<double> f=M[r][i]/M[i][i]; for(int c=i+1;c<5;++c) M[r][c]-=f*M[i][c]; }
            }
            return det;
        };
        constexpr int NS = 32; complex<double> sv[NS], scs[17];
        for(int k=0;k<NS;++k) sv[k]=sylv5({dft32.c[k], dft32.s[k]});
        double mc = 0.0;
        for(int j=0;j<=16;++j){
            complex<double> s=0; for(int k=0;k<NS;++k){ int idx=(j*k)&31; s+=sv[k]*complex<double>(dft32.c[idx], -dft32.s[idx]); }
            scs[j]=s*(1.0/32.0); mc=max(mc, abs(scs[j]));
        }
        if (mc > 1e-20) {
            int hi=16, lo=0;
            while(hi>0 && abs(scs[hi])<1e-11*mc) --hi;
            while(lo<hi && abs(scs[lo])<1e-11*mc) ++lo;
            int deg = hi - lo;
            if (deg >= 2) {
                vector<complex<double>> poly(deg+1), yrs(deg);
                for(int j=0;j<=deg;++j) poly[j]=scs[lo+j]/scs[hi];
                for(int k=0;k<deg;++k){ double a=TWO_PI_D*(k+0.137)/deg, rr=0.75+0.3*(k%3); yrs[k]={rr*cos(a),rr*sin(a)}; }
                for(int it=0;it<90;++it){
                    double md=0;
                    for(int i=0;i<deg;++i){
                        complex<double> z=yrs[i], pv=poly[deg], dpv=0;
                        for(int m=deg-1;m>=0;--m){ dpv=dpv*z+pv; pv=pv*z+poly[m]; }
                        if(abs(pv)<1e-14) continue;
                        complex<double> sm=0; for(int j=0;j<deg;++j) if(j!=i && abs(z-yrs[j])>1e-13) sm+=1.0/(z-yrs[j]);
                        complex<double> dz=pv/(dpv-pv*sm); double rel=abs(dz)/max(1.0,abs(z)); if(rel>0.6) dz*=0.6/rel;
                        yrs[i]-=dz; md=max(md,rel);
                    }
                    if(md<1e-11) break;
                }
                for(int k=0;k<deg;++k){
                    complex<double> y = yrs[k];
                    if(!isfinite(y.real())||!isfinite(y.imag())||abs(c2mu+y*y)<1e-3) continue;
                    complex<double> a[4], b[3]; get_ab(y, a, b);
                    complex<double> t1s[2]; int nt=0;
                    if(abs(b[2])>1e-10){ complex<double> d=sqrt(b[1]*b[1]-4.0*b[2]*b[0]); t1s[0]=(-b[1]+d)/(2.0*b[2]); t1s[1]=(-b[1]-d)/(2.0*b[2]); nt=2; }
                    else if(abs(b[1])>1e-10){ t1s[0]=-b[0]/b[1]; nt=1; }
                    if(nt==0) continue;
                    auto e1p = [&](complex<double> t){ return abs(a[0]+t*(a[1]+t*(a[2]+t*a[3])))/(1.0+pow(abs(t),3)); };
                    complex<double> t1 = (nt==2 && e1p(t1s[1])<e1p(t1s[0])) ? t1s[1] : t1s[0];
                    if(!isfinite(t1.real())||!isfinite(t1.imag())) continue;
                    if(fabs(t1.imag())<1e-4 && fabs(y.imag())<1e-4) continue;
                    int c1=(abs(t1)>1.0)?1:0, c2=(abs(y)>1.0)?1:0;
                    out.push_back({c1, c2, c1?(1.0/t1):t1, c2?(1.0/y):y});
                }
            }
        }
    }
    if (nu_orig < 0.20 || s2_orig < 0.20) {
        // Exact nu=0 / s2=0 seeds at t1=+i and at tau2=inf (w2=0: F1[i][2]*t1^i = 0):
        double al0 = alpha - 1e-5, be0 = beta - 1.3e-5;
        double hp0 = 0.5*(1.0 + cI), hm0 = 0.5*(1.0 - cI);
        double Px0 = hp0*cos(al0) + hm0*cos(be0), Py0 = hp0*sin(al0) + hm0*sin(be0);
        double Qx0 = hm0*sin(be0) - hp0*sin(al0), Qy0 = hp0*cos(al0) - hm0*cos(be0);
        complex<double> U1Pi(2.0*Px0, 2.0*Py0), U1Qi(2.0*Qx0, 2.0*Qy0);
        double c2m0 = 2.0 - s2_orig*s2_orig;
        complex<double> qa = s2_orig * U1Qi, qb = 2.0 * U1Pi, qc = -s2_orig * c2m0 * U1Qi;
        if (abs(qa) > 1e-8) {
            complex<double> disc = sqrt(qb*qb - 4.0*qa*qc);
            complex<double> rts[2] = { (-qb + disc)/(2.0*qa), (-qb - disc)/(2.0*qa) };
            for (auto tau2 : rts) {
                if (!isfinite(tau2.real()) || !isfinite(tau2.imag())) continue;
                int c2 = (abs(tau2) > 1.0) ? 1 : 0;
                out.push_back({0, c2, {0.0, 1.0}, c2 ? (1.0/tau2) : tau2});
            }
        }
        out.push_back({0, 0, {0.0, 1.0}, {0.0, 0.0}});
        out.push_back({0, 1, {0.0, 1.0}, {0.0, 0.0}});
        // Exact s2=0, tau2=inf roots of F1_2(t1) = -nu*q1PT(t1) - 2*e1*(t1 + t1^3) = 0!
        if (s2_orig < 0.20) {
            double op0 = 1.0 + e1_orig, om0 = 1.0 - e1_orig;
            double fc[5] = {
                -nu_orig * op0*op0 * Py0,
                 2.0 * nu_orig * op0 * Px0 - 2.0 * e1_orig,
                 0.0,
                 2.0 * nu_orig * om0 * Px0 - 2.0 * e1_orig,
                 nu_orig * om0*om0 * Py0
            };
            int deg4 = (fabs(fc[4]) > 1e-10) ? 4 : 3;
            complex<double> r4[4];
            for (int k=0; k<deg4; ++k) { double th = TWO_PI_D*(k+0.19)/deg4; r4[k] = {1.1*cos(th), 1.1*sin(th)}; }
            for (int it=0; it<40; ++it) {
                for (int i=0; i<deg4; ++i) {
                    complex<double> z = r4[i], pv = fc[deg4], dpv = 0.0;
                    for (int m=deg4-1; m>=0; --m) { dpv = dpv*z + pv; pv = pv*z + fc[m]; }
                    if (abs(pv) < 1e-13) continue;
                    complex<double> sm = 0.0; for (int j=0; j<deg4; ++j) if (j!=i && abs(z-r4[j])>1e-12) sm += 1.0/(z-r4[j]);
                    complex<double> dz = pv / (dpv - pv*sm);
                    if (abs(dz) > 0.6*max(1.0, abs(z))) dz *= 0.6*max(1.0, abs(z))/abs(dz);
                    r4[i] -= dz;
                }
            }
            for (int k=0; k<deg4; ++k) {
                if (!isfinite(r4[k].real()) || !isfinite(r4[k].imag()) || fabs(r4[k].imag()) < 1e-4) continue;
                int c1 = (abs(r4[k]) > 1.0) ? 1 : 0;
                out.push_back({c1, 1, c1 ? (1.0/r4[k]) : r4[k], {0.0, 0.0}});
            }
        }
        double sc2m = sqrt(max(1.0, c2m0));
        out.push_back({0, 1, {0.0, 1.0}, {1.0/sc2m, 0.0}});
        out.push_back({0, 1, {0.0, 1.0}, {-1.0/sc2m, 0.0}});
    }
    return out;
}
static inline double sqrt_dn_upmode(double x) {
    if (x <= 0.0) return 0.0;
    double sh = sqrt_up(x);
    return (sh > 0.0) ? (-div_up(-x, sh)) : 0.0;
}

static inline double civ_abs_lo(const CIv& z) {
    double rl = z.re.contains_zero() ? 0.0 : min(fabs(z.re.lo), fabs(z.re.hi));
    double il = z.im.contains_zero() ? 0.0 : min(fabs(z.im.lo), fabs(z.im.hi));
    return sqrt_dn_upmode(add_dn(mul_dn(rl, rl), mul_dn(il, il)));
}

// Exact 2D Rouche certificate at (t1 = +i, |tau2| <= r2) for Chart II's (nu > 0, s2 -> 0, Pxy -> 0) corner!
// Returns: 2 if Mode A (tau2^3 dominant: >= 3 roots in Im(t1)>0 => <= 10 real roots -> instant 8A!),
//          1 if Mode B (tau2^1 dominant: >= 1 root in |tau2| <= r2_out, disjoint from ok[0] -> completes 8A!),
//          0 otherwise.
int certify_nu0_perp_anti(const SysC1_4& S, const Iv box[6], double& r1_out, double& r2_out) {
    if (box[1].hi > 0.20) return 0;
    Iv c2mr = S.c2m.range(), nur = S.nu.range(), e1r = S.e1.range(), e2r = S.e2.range();
    Iv opr = S.op_e1.range(), omr = S.om_e1.range();
    if (e1r.lo <= 0.0 || e2r.lo <= 0.0) return 0;

    // Exact correlated Taylor-in-t1 evaluation around t1 = +i: P(i+d) = (a0-a2) + i*a1 + (a1+2i*a2)*d + a2*d^2!
    auto eval_quad_i = [](const TM4& a0, const TM4& a1, const TM4& a2, double r1) -> CIv {
        CIv c0((a0 - a2).range(), a1.range());
        CIv c1(a1.range(), (2.0*a2).range());
        CIv c2(a2.range(), Iv(0.0));
        CIv d(Iv(-r1, r1), Iv(-r1, r1));
        return c0 + c1*d + c2*(d*d);
    };
    double r1_cands[5] = {0.015, 0.05, 0.095, 0.14, 0.28};
    double r2_cands[10] = {1.385, 1.34, 1.25, 1.13, 1.05, 0.80, 0.55, 0.35, 0.20, 0.10};
    double w2_cands[7] = {0.68, 0.55, 0.40, 0.25, 0.15, 0.08, 0.04};
    double best_r1_mode1 = 0.0, best_r2_mode1 = 0.0;
    double best_r1_out = 0.0, best_w2_out = 0.0;
    for (double r1_cap : r1_cands) {
        double r1 = min(r1_cap, mul_dn(0.45, e1r.lo));
        if (r1 < 1e-4) continue;
        double q1_pert = mul_up(omr.hi, mul_up(r1, add_up(2.0, r1)));
        double q1_lo = sub_dn(mul_dn(2.0, e1r.lo), q1_pert);
        if (q1_lo <= 0.0) continue;

        CIv T1(Iv(-r1, r1), Iv(sub_dn(1.0, r1), add_up(1.0, r1)));
        CIv T1_2 = T1*T1, T1_3 = T1_2*T1, T1_4 = T1_2*T1_2;
        CIv Tp[5] = {CIv(Iv(1.0)), T1, T1_2, T1_3, T1_4};

        // Precompute F1_pert coefficients in tau2^0, tau2^1, tau2^2 over T1 with EXACT TM4 cancellation at t1 = +i!
        // P(i+d) = (a0+a4) + i*(a1-a3) + ((a1-3*a3) - 4i*a4)*d + (-6*a4 - 3i*a3)*d^2 + (a3 + 4i*a4)*d^3 + a4*d^4!
        auto eval_quartic_i = [](const TM4& a0, const TM4& a1, const TM4& a3, const TM4& a4, double r1) -> CIv {
            CIv c0((a0 + a4).range(), (a1 - a3).range());
            CIv c1((a1 - 3.0*a3).range(), ((-4.0)*a4).range());
            CIv c2(((-6.0)*a4).range(), (3.0*a3).range());
            CIv c3(a3.range(), (4.0*a4).range());
            CIv c4(a4.range(), Iv(0.0));
            CIv d(Iv(-r1, r1), Iv(-r1, r1)), d2 = d*d, d3 = d2*d, d4 = d2*d2;
            return c0 + c1*d + c2*d2 + c3*d3 + c4*d4;
        };
        TM4 two_e1_c2m = 2.0*mul_lin_gen(S.e1, S.c2m), two_e1 = 2.0*S.e1;
        CIv f1p0 = eval_quartic_i(S.F1[0][0], S.F1[1][0] + two_e1_c2m, S.F1[3][0] + two_e1_c2m, S.F1[4][0], r1);
        CIv f1p1 = eval_quartic_i(S.F1[0][1], S.F1[1][1], S.F1[3][1], S.F1[4][1], r1);
        CIv f1p2 = eval_quartic_i(S.F1[0][2], S.F1[1][2] + two_e1, S.F1[3][2] + two_e1, S.F1[4][2], r1);
        double a1p0 = f1p0.abs_hi(), a1p1 = f1p1.abs_hi(), a1p2 = f1p2.abs_hi();

        // Precompute F2(T1, tau2) = B0 + B1*tau2 + B3*tau2^3 + B4*tau2^4 with exact TM4 correlation at t1 = +i!
        CIv B0 = eval_quad_i(S.F2[0][0], S.F2[1][0], S.F2[2][0], r1);
        CIv B1 = eval_quad_i(S.F2[0][1], S.F2[1][1], S.F2[2][1], r1);
        CIv B3 = eval_quad_i(S.F2[0][3], S.F2[1][3], S.F2[2][3], r1);
        CIv B4 = eval_quad_i(S.F2[0][4], S.F2[1][4], S.F2[2][4], r1);
        double b0_hi = B0.abs_hi(), b1_hi = B1.abs_hi(), b3_hi = B3.abs_hi(), b4_hi = B4.abs_hi();
        double b1_lo = civ_abs_lo(B1), b3_lo = civ_abs_lo(B3);

        // Homotopy B3_hom = -2*e2*nu*q1(T1) + [0,1]*(-2*U1P(T1)) for Mode C (r2 > sqrt(c2m)):
        TM4 two_e2nu = 2.0*(S.e2*S.nu), b3_m0 = -(two_e2nu*S.op_e1), b3_m2 = -(two_e2nu*S.om_e1);
        CIv B3_main = eval_quad_i(b3_m0, TM4(0.0), b3_m2, r1);
        CIv B3_pert = eval_quad_i(S.F2[0][3] - b3_m0, S.F2[1][3], S.F2[2][3] - b3_m2, r1);
        CIv B3_hom(B3_main.re + Iv(0.0, 1.0)*B3_pert.re, B3_main.im + Iv(0.0, 1.0)*B3_pert.im);
        double b3_hom_lo = civ_abs_lo(B3_hom);
        // Bracket for Mode C near |c2m + tau2^2| <= dq: |s2*U1Q*(c2m - tau2^2) - 2*(lam*U1P + e2*nu*q1)*tau2|
        // Note: |s2*U1Q| = |B4| and |2*(lam*U1P + e2*nu*q1)| = |B3_hom|!
        double b3_hom_hi = B3_hom.abs_hi();

        for (double r2 : r2_cands) {
            double q2_lo = sub_dn(c2mr.lo, mul_up(r2, r2));
            if (q2_lo <= 0.0) continue;
            double r2sq = mul_up(r2, r2), r2cb = mul_up(r2sq, r2), r2q = mul_up(r2sq, r2sq);
            double f10_lo = mul_dn(mul_dn(2.0, e1r.lo), mul_dn(sub_dn(1.0, r1), mul_dn(r1, mul_dn(sub_dn(2.0, r1), q2_lo))));
            double f1p_hi = add_up(a1p0, add_up(mul_up(a1p1, r2), mul_up(a1p2, r2sq)));
            if (!(f1p_hi < f10_lo)) continue;

            // Mode A: B3(T1)*tau2^3 dominates on |tau2| = r2 -> 3 non-real roots in Im(t1) > 0 => <= 10 real!
            double r2cb_dn = mul_dn(mul_dn(r2, r2), r2);
            if (b3_lo > 0.0) {
                double m3_lo = mul_dn(b3_lo, r2cb_dn);
                double p3_hi = add_up(b0_hi, add_up(mul_up(b1_hi, r2), mul_up(b4_hi, r2q)));
                if (p3_hi < m3_lo) { r2_out = r2; return 2; }
            }
            // Mode B: B1(T1)*tau2 dominates on |tau2| = r2 -> 1 non-real root in |tau2| <= r2!
            if (b1_lo > 0.0) {
                double m1_lo = mul_dn(b1_lo, r2);
                double p1_hi = add_up(b0_hi, add_up(mul_up(b3_hi, r2cb), mul_up(b4_hi, r2q)));
                if (p1_hi < m1_lo && (best_r2_mode1 == 0.0 || r2 < best_r2_mode1)) {
                    best_r1_mode1 = r1; best_r2_mode1 = r2;
                }
            }
        }
        // Symmetric outer chart w2 = 1/tau2: G2 = B4 + B3*w2 + B1*w2^3 + B0*w2^4 = 0, q2_inv = 1 + c2m*w2^2 != 0!
        for (double w2 : w2_cands) {
            double w2sq = mul_up(w2, w2);
            double q2i_lo = sub_dn(1.0, mul_up(c2mr.hi, w2sq));
            if (q2i_lo <= 0.0) continue;
            double g10_lo = mul_dn(mul_dn(2.0, e1r.lo), mul_dn(sub_dn(1.0, r1), mul_dn(r1, mul_dn(sub_dn(2.0, r1), q2i_lo))));
            double g1p_hi = add_up(a1p2, add_up(mul_up(a1p1, w2), mul_up(a1p0, w2sq)));
            if (!(g1p_hi < g10_lo)) continue;
            double w2cb = mul_up(w2sq, w2), w2q = mul_up(w2sq, w2sq);
            // Mode A-outer: B1(T1)*w2^3 dominates on |w2| = w2 -> 3 non-real roots in Im(t1) > 0 => <= 10 real!
            if (b1_lo > 0.0) {
                double m3_lo = mul_dn(b1_lo, mul_dn(mul_dn(w2, w2), w2));
                double p3_hi = add_up(b4_hi, add_up(mul_up(b3_hi, w2), mul_up(b0_hi, w2q)));
                if (p3_hi < m3_lo) { r1_out = r1; r2_out = w2; return 2; }
            }
            // Mode B-outer: B3(T1)*w2 dominates on |w2| = w2 -> 1 non-real root in |1/tau2| <= w2!
            if (b3_lo > 0.0) {
                double m1_lo = mul_dn(b3_lo, w2);
                double p1_hi = add_up(b4_hi, add_up(mul_up(b1_hi, w2cb), mul_up(b0_hi, w2q)));
                if (p1_hi < m1_lo && (best_w2_out == 0.0 || w2 < best_w2_out)) {
                    best_r1_out = r1; best_w2_out = w2;
                }
            }
        }
        // Instant 2-pair 8A certification when Mode B-inner (|tau2|<=r2) and Mode B-outer (|1/tau2|<=w2) are disjoint!
        if (best_r2_mode1 > 0.0 && best_w2_out > 0.0 && mul_up(best_r2_mode1, best_w2_out) < 1.0) {
            r1_out = max(best_r1_mode1, best_r1_out); r2_out = best_r2_mode1;
            return 2;
        }

        // Mode B2: Linear-centered CTM2 shifted 1D quartic Rouche around z_p(p) = z0 + g*dp!
        if (b1_hi > 1e-6 || b3_hi > 1e-6) {
            fesetround(FE_TONEAREST);
            complex<double> bm0(B0.re.mid(), B0.im.mid()), bm1(B1.re.mid(), B1.im.mid());
            complex<double> bm3(B3.re.mid(), B3.im.mid()), bm4(B4.re.mid(), B4.im.mid());
            vector<complex<double>> zcands;
            if (abs(bm1) > 1e-8) zcands.push_back(-bm0 / bm1);
            if (abs(bm3) > 1e-8) {
                complex<double> sq = sqrt(-bm1 / bm3);
                zcands.push_back(sq); zcands.push_back(-sq);
            }
            for (auto& z : zcands) {
                for (int it=0; it<6; ++it) {
                    complex<double> fv = bm0 + bm1*z + bm3*z*z*z + bm4*z*z*z*z;
                    complex<double> df = bm1 + 3.0*bm3*z*z + 4.0*bm4*z*z*z;
                    if (abs(df) < 1e-12) break;
                    complex<double> dz = fv / df; z -= dz;
                    if (abs(dz) < 1e-12) break;
                }
            }
            fesetround(FE_UPWARD);
            // Precompute CTM2 for F2(i, z) = A0_t + A1_t*z + A3_t*z^3 + A4_t*z^4 (exact parameter correlation!):
            auto mk_f2i_tm2 = [&](int j) -> CTM2 {
                return CTM2(trunc_tm2(S.F2[0][j] - S.F2[2][j]), trunc_tm2(S.F2[1][j]));
            };
            CTM2 A0_t = mk_f2i_tm2(0), A1_t = mk_f2i_tm2(1), A3_t = mk_f2i_tm2(3), A4_t = mk_f2i_tm2(4);
            // Also derivative d/dt1 and d^2/dt1^2 coefficients at t1 = +i:
            auto mk_df2i_tm2 = [&](int j) -> CTM2 {
                return CTM2(trunc_tm2(S.F2[1][j]), trunc_tm2(2.0*S.F2[2][j]));
            };
            CTM2 D1_0 = mk_df2i_tm2(0), D1_1 = mk_df2i_tm2(1), D1_3 = mk_df2i_tm2(3), D1_4 = mk_df2i_tm2(4);
            CTM2 D2_0(trunc_tm2(S.F2[2][0])), D2_1(trunc_tm2(S.F2[2][1])), D2_3(trunc_tm2(S.F2[2][3])), D2_4(trunc_tm2(S.F2[2][4]));
            vector<pair<CTM2, double>> ok_disks;
            for (auto& z0 : zcands) {
                if (!isfinite(z0.real()) || !isfinite(z0.imag()) || abs(z0) >= 1.25) continue;
                CTM2 Z0_c(z0.real(), z0.imag()), Z0_2 = Z0_c*Z0_c, Z0_3 = Z0_2*Z0_c, Z0_4 = Z0_2*Z0_2;
                CTM2 F0_lin = A0_t + A1_t*Z0_c + A3_t*Z0_3 + A4_t*Z0_4;
                CTM2 dF0_c = A1_t + 3.0*A3_t*Z0_2 + 4.0*A4_t*Z0_3;
                fesetround(FE_TONEAREST);
                complex<double> dfm(dF0_c.re.c, dF0_c.im.c);
                bool df_ok = (abs(dfm) > 1e-8);
                CTM2 Zp(z0.real(), z0.imag());
                if (df_ok) {
                    for (int k=0; k<6; ++k) {
                        complex<double> gk = -complex<double>(F0_lin.re.g[k], F0_lin.im.g[k]) / dfm;
                        Zp.re.g[k] = gk.real(); Zp.im.g[k] = gk.imag();
                    }
                }
                fesetround(FE_UPWARD);
                if (!df_ok) continue;
                CTM2 Zp2 = Zp*Zp, Zp3 = Zp2*Zp, Zp4 = Zp2*Zp2;
                // Pass 2: cancel quadratic terms of F2(i, Zp) -> O(h^3) c0_0!!
                CTM2 F1_q = A0_t + A1_t*Zp + A3_t*Zp3 + A4_t*Zp4;
                fesetround(FE_TONEAREST);
                for (int m=0; m<21; ++m) {
                    complex<double> qm = -complex<double>(F1_q.re.q[m], F1_q.im.q[m]) / dfm;
                    Zp.re.q[m] = qm.real(); Zp.im.q[m] = qm.imag();
                }
                fesetround(FE_UPWARD);
                Zp2 = Zp*Zp; Zp3 = Zp2*Zp; Zp4 = Zp2*Zp2;
                CIv dT(Iv(-r1, r1), Iv(-r1, r1)), dT2 = dT*dT;
                CIv c0_0 = (A0_t + A1_t*Zp + A3_t*Zp3 + A4_t*Zp4).range();
                CIv c0_1 = (D1_0 + D1_1*Zp + D1_3*Zp3 + D1_4*Zp4).range();
                CIv c0_2 = (D2_0 + D2_1*Zp + D2_3*Zp3 + D2_4*Zp4).range();
                CIv c0 = c0_0 + c0_1*dT + c0_2*dT2;
                CIv c1_0 = (A1_t + 3.0*A3_t*Zp2 + 4.0*A4_t*Zp3).range();
                CIv c1_1 = (D1_1 + 3.0*D1_3*Zp2 + 4.0*D1_4*Zp3).range();
                CIv c1_2 = (D2_1 + 3.0*D2_3*Zp2 + 4.0*D2_4*Zp3).range();
                CIv c1 = c1_0 + c1_1*dT + c1_2*dT2;
                CIv Zr = Zp.range(), Z2 = Zr*Zr;
                CIv c2 = CIv(Iv(3.0))*B3*Zr + CIv(Iv(6.0))*B4*Z2;
                CIv c3 = B3 + CIv(Iv(4.0))*B4*Zr;
                double c1_lo = civ_abs_lo(c1);
                if (c1_lo <= 0.0) continue;
                double c0a = c0.abs_hi(), c2a = c2.abs_hi(), c3a = c3.abs_hi(), c4a = b4_hi;
                double zabs = Zr.abs_hi();
                double rhos[5] = {0.06, 0.12, 0.22, 0.38, 0.03};
                for (double rho : rhos) {
                    double r2m = add_up(zabs, rho);
                    double q2_lo = sub_dn(c2mr.lo, mul_up(r2m, r2m));
                    if (q2_lo <= 0.0) continue;
                    double r2msq = mul_up(r2m, r2m);
                    double f10_lo = mul_dn(mul_dn(2.0, e1r.lo), mul_dn(sub_dn(1.0, r1), mul_dn(r1, mul_dn(sub_dn(2.0, r1), q2_lo))));
                    double f1p_hi = add_up(a1p0, add_up(mul_up(a1p1, r2m), mul_up(a1p2, r2msq)));
                    if (!(f1p_hi < f10_lo)) continue;
                    double rho2 = mul_up(rho, rho), rho3 = mul_up(rho2, rho), rho4 = mul_up(rho2, rho2);
                    double rem_hi = add_up(c0a, add_up(mul_up(c2a, rho2), add_up(mul_up(c3a, rho3), mul_up(c4a, rho4))));
                    if (rem_hi < mul_dn(c1_lo, rho)) {
                        if (best_r2_mode1 == 0.0 || r2m < best_r2_mode1) { best_r1_mode1 = r1; best_r2_mode1 = r2m; }
                        bool disj_all = true;
                        for (auto& [gZp, gr] : ok_disks) {
                            CIv df = (Zp - gZp).range();
                            if (!(civ_abs_lo(df) > add_up(rho, gr))) { disj_all = false; break; }
                        }
                        if (disj_all) {
                            ok_disks.push_back({Zp, rho});
                            if (ok_disks.size() >= 2) { r1_out = r1; r2_out = r2m; return 2; }
                        }
                        break;
                    }
                }
            }
            // Mode B2-outer: CTM2 shifted 1D quartic Rouche in w2 = 1/tau2 around w_p(p) for G2 = A4 + A3*w + A1*w^3 + A0*w^4!
            if (abs(bm3) > 1e-8) {
                fesetround(FE_TONEAREST);
                vector<complex<double>> wcands;
                wcands.push_back(-bm4 / bm3);
                if (abs(bm1) > 1e-8) {
                    complex<double> sqw = sqrt(-bm3 / bm1);
                    wcands.push_back(sqw); wcands.push_back(-sqw);
                }
                for (auto& w : wcands) {
                    for (int it=0; it<6; ++it) {
                        complex<double> fv = bm4 + bm3*w + bm1*w*w*w + bm0*w*w*w*w;
                        complex<double> df = bm3 + 3.0*bm1*w*w + 4.0*bm0*w*w*w;
                        if (abs(df) < 1e-12) break;
                        complex<double> dw = fv / df; w -= dw;
                        if (abs(dw) < 1e-12) break;
                    }
                }
                fesetround(FE_UPWARD);
                vector<pair<CTM2, double>> ok_wdisks;
                for (auto& w0 : wcands) {
                    if (!isfinite(w0.real()) || !isfinite(w0.imag()) || abs(w0) >= 0.65) continue;
                    CTM2 W0_c(w0.real(), w0.imag()), W0_2 = W0_c*W0_c, W0_3 = W0_2*W0_c, W0_4 = W0_2*W0_2;
                    CTM2 G0_lin = A4_t + A3_t*W0_c + A1_t*W0_3 + A0_t*W0_4;
                    CTM2 dG0_c = A3_t + 3.0*A1_t*W0_2 + 4.0*A0_t*W0_3;
                    fesetround(FE_TONEAREST);
                    complex<double> dfm(dG0_c.re.c, dG0_c.im.c);
                    bool df_ok = (abs(dfm) > 1e-8);
                    CTM2 Wp(w0.real(), w0.imag());
                    if (df_ok) {
                        for (int k=0; k<6; ++k) {
                            complex<double> gk = -complex<double>(G0_lin.re.g[k], G0_lin.im.g[k]) / dfm;
                            Wp.re.g[k] = gk.real(); Wp.im.g[k] = gk.imag();
                        }
                    }
                    fesetround(FE_UPWARD);
                    if (!df_ok) continue;
                    CTM2 Wp2 = Wp*Wp, Wp3 = Wp2*Wp, Wp4 = Wp2*Wp2;
                    CTM2 G1_q = A4_t + A3_t*Wp + A1_t*Wp3 + A0_t*Wp4;
                    fesetround(FE_TONEAREST);
                    for (int m=0; m<21; ++m) {
                        complex<double> qm = -complex<double>(G1_q.re.q[m], G1_q.im.q[m]) / dfm;
                        Wp.re.q[m] = qm.real(); Wp.im.q[m] = qm.imag();
                    }
                    fesetround(FE_UPWARD);
                    Wp2 = Wp*Wp; Wp3 = Wp2*Wp; Wp4 = Wp2*Wp2;
                    CIv dT(Iv(-r1, r1), Iv(-r1, r1)), dT2 = dT*dT;
                    CIv c0_0 = (A4_t + A3_t*Wp + A1_t*Wp3 + A0_t*Wp4).range();
                    CIv c0_1 = (D1_4 + D1_3*Wp + D1_1*Wp3 + D1_0*Wp4).range();
                    CIv c0_2 = (D2_4 + D2_3*Wp + D2_1*Wp3 + D2_0*Wp4).range();
                    CIv c0 = c0_0 + c0_1*dT + c0_2*dT2;
                    CIv c1_0 = (A3_t + 3.0*A1_t*Wp2 + 4.0*A0_t*Wp3).range();
                    CIv c1_1 = (D1_3 + 3.0*D1_1*Wp2 + 4.0*D1_0*Wp3).range();
                    CIv c1_2 = (D2_3 + 3.0*D2_1*Wp2 + 4.0*D2_0*Wp3).range();
                    CIv c1 = c1_0 + c1_1*dT + c1_2*dT2;
                    CIv Wr = Wp.range(), W2 = Wr*Wr;
                    CIv c2 = CIv(Iv(3.0))*B1*Wr + CIv(Iv(6.0))*B0*W2;
                    CIv c3 = B1 + CIv(Iv(4.0))*B0*Wr;
                    double c1_lo = civ_abs_lo(c1);
                    if (c1_lo <= 0.0) continue;
                    double c0a = c0.abs_hi(), c2a = c2.abs_hi(), c3a = c3.abs_hi(), c4a = b0_hi;
                    double wabs = Wr.abs_hi();
                    double rhos[5] = {0.04, 0.08, 0.16, 0.28, 0.02};
                    for (double rho : rhos) {
                        double w2m = add_up(wabs, rho);
                        double w2msq = mul_up(w2m, w2m);
                        double q2i_lo = sub_dn(1.0, mul_up(c2mr.hi, w2msq));
                        if (q2i_lo <= 0.0) continue;
                        double g10_lo = mul_dn(mul_dn(2.0, e1r.lo), mul_dn(sub_dn(1.0, r1), mul_dn(r1, mul_dn(sub_dn(2.0, r1), q2i_lo))));
                        double g1p_hi = add_up(a1p2, add_up(mul_up(a1p1, w2m), mul_up(a1p0, w2msq)));
                        if (!(g1p_hi < g10_lo)) continue;
                        double rho2 = mul_up(rho, rho), rho3 = mul_up(rho2, rho), rho4 = mul_up(rho2, rho2);
                        double rem_hi = add_up(c0a, add_up(mul_up(c2a, rho2), add_up(mul_up(c3a, rho3), mul_up(c4a, rho4))));
                        if (rem_hi < mul_dn(c1_lo, rho)) {
                            if (best_w2_out == 0.0 || w2m < best_w2_out) { best_r1_out = r1; best_w2_out = w2m; }
                            if (best_r2_mode1 > 0.0 && mul_up(best_r2_mode1, best_w2_out) < 1.0) {
                                r1_out = max(best_r1_mode1, best_r1_out); r2_out = best_r2_mode1; return 2;
                            }
                            bool disj_all = true;
                            for (auto& [gWp, gr] : ok_wdisks) {
                                CIv df = (Wp - gWp).range();
                                if (!(civ_abs_lo(df) > add_up(rho, gr))) { disj_all = false; break; }
                            }
                            if (disj_all) {
                                ok_wdisks.push_back({Wp, rho});
                                if (ok_wdisks.size() >= 2) { r1_out = r1; r2_out = w2m; return 2; }
                            }
                            break;
                        }
                    }
                }
            }
        }

        // Mode C: Large-r2 boundary-split homotopy (r2 > sqrt(c2m))!
        // Proves deg((F1, F2), D1 x D2, 0) = 3 with ZERO base points inside D1 x D2 => <= 10 real!
        if (nur.lo > 0.0 && b3_hom_lo > 0.0) {
            double r2_big[4] = {2.0, 2.5, 3.2, 4.2};
            double f1_unit = mul_dn(mul_dn(2.0, e1r.lo), mul_dn(sub_dn(1.0, r1), mul_dn(r1, sub_dn(2.0, r1))));
            double four_e2sq_nu_q1 = mul_dn(4.0, mul_dn(mul_dn(e2r.lo, e2r.lo), mul_dn(nur.lo, q1_lo)));
            for (double r2 : r2_big) {
                double r2sq = mul_up(r2, r2), r2cb_dn = mul_dn(mul_dn(r2, r2), r2), r2q = mul_up(r2sq, r2sq);
                // 1) Check H2(lam) != 0 on D1 x {|tau2| = r2} for all lam in [0, 1]:
                double m3_lo = mul_dn(b3_hom_lo, r2cb_dn);
                double p3_hi = add_up(b0_hi, add_up(mul_up(b1_hi, r2), mul_up(b4_hi, r2q)));
                if (!(p3_hi < m3_lo)) continue;
                // 2) Choose dq > f1p_hi(r2) / f1_unit so H1(lam) != 0 whenever |c2m + tau2^2| >= dq on dD1 x D2:
                double f1p_hi = add_up(a1p0, add_up(mul_up(a1p1, r2), mul_up(a1p2, r2sq)));
                double dq = mul_up(1.25, div_up(f1p_hi, f1_unit)) + 1e-6;
                if (!(dq < c2mr.lo)) continue;
                // 3) Check H2(lam) != 0 whenever |c2m + tau2^2| <= dq on dD1 x D2:
                double t2_lo = sqrt_dn_upmode(sub_dn(c2mr.lo, dq));
                double t2_hi = sqrt_up(add_up(c2mr.hi, dq));
                double main_h2 = mul_dn(four_e2sq_nu_q1, t2_lo);
                double brk_hi = add_up(mul_up(b4_hi, add_up(c2mr.hi, mul_up(t2_hi, t2_hi))), mul_up(b3_hom_hi, t2_hi));
                if (mul_up(dq, brk_hi) < main_h2) {
                    r2_out = r2;
                    return 2;
                }
            }
        }
    }
    if (best_r2_mode1 > 0.0 && best_w2_out > 0.0 && mul_up(best_r2_mode1, best_w2_out) < 1.0) {
        r1_out = max(best_r1_mode1, best_r1_out); r2_out = best_r2_mode1; return 2;
    }
    if (best_r2_mode1 > 0.0) { r1_out = best_r1_mode1; r2_out = best_r2_mode1; return 1; }
    if (best_w2_out > 0.0) { r1_out = best_r1_out; r2_out = best_w2_out; return 3; }
    return 0;
}

// Exact polynomial (t1, W2) blow-up for Chart II nu -> 0 (especially near cI = b2, be = al + pi):
//   z2 = eta * W2,  eta = nu / (2 - s2^2),  works ALL the way to nu = 0 and e1 = 1!
bool certify_nu0_blowup(const SysC1_4& S, const Iv box[6], double bw_sens[6], double& bw_score) {
    if (box[0].hi > 0.12 || box[1].hi > 1.01) return false;
    Iv nu_iv = box[0], s2_iv = box[1], e1_iv = box[2];
    Iv s2sq_iv(mul_dn(s2_iv.lo, s2_iv.lo), mul_up(s2_iv.hi, s2_iv.hi));
    Iv c2m_iv = Iv(2.0) - s2sq_iv;
    if (c2m_iv.lo <= 0.5) return false;

    TM2 nu_t = trunc_tm2(S.nu), s2_t = trunc_tm2(S.s2), e1_t = trunc_tm2(S.e1);
    TM2 e2_t = trunc_tm2(S.e2), c2m_t = trunc_tm2(S.c2m), op_t = trunc_tm2(S.op_e1), om_t = trunc_tm2(S.om_e1);
    double am = box[3].mid(), ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
    double bm = box[5].mid(), bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
    TM2 ca = trunc_tm2(cos_tm4(am, ah, 3)), sa = trunc_tm2(sin_tm4(am, ah, 3));
    TM2 cb = trunc_tm2(cos_tm4(bm, bh, 5)), sb = trunc_tm2(sin_tm4(bm, bh, 5));
    TM2 cI_t = trunc_tm2(iv_to_tm4(box[4], 4));
    TM2 hp = 0.5*(TM2(1.0) + cI_t), hm = 0.5*(TM2(1.0) - cI_t);
    TM2 Px_t = hp*ca + hm*cb, Py_t = hp*sa + hm*sb;
    TM2 Qx_t = hm*sb - hp*sa, Qy_t = hp*ca - hm*cb;

    double s0 = s2_iv.mid(), sh = max(sub_up(s2_iv.hi, s0), sub_up(s0, s2_iv.lo));
    Iv s0i(s0), shi(sh), c0 = Iv(2.0) - Iv(mul_dn(s0,s0), mul_up(s0,s0));
    Iv ic0(-div_up(-1.0, c0.hi), div_up(1.0, c0.lo));
    Iv ic0_2 = ic0*ic0, ic0_3 = ic0_2*ic0;
    Iv f0_iv = ic0;
    Iv f1_iv = (Iv(2.0)*s0i*ic0_2)*shi;
    Iv f2_iv = ((Iv(2.0) + Iv(3.0)*Iv(mul_dn(s0,s0),mul_up(s0,s0)))*ic0_3)*Iv(mul_dn(sh,sh),mul_up(sh,sh));
    double sh3 = mul_up(mul_up(sh,sh), sh);
    double ic_hi = div_up(1.0, c2m_iv.lo), ic_hi2 = mul_up(ic_hi, ic_hi), ic_hi4 = mul_up(ic_hi2, ic_hi2);
    double f_rem = mul_up(sh3, mul_up(mul_up(4.0, s2_iv.hi), mul_up(add_up(2.0, s2sq_iv.hi), ic_hi4)));
    TM2 inv_c2m_t;
    inv_c2m_t.c = f0_iv.mid(); inv_c2m_t.g[1] = f1_iv.mid(); inv_c2m_t.q[QIDX[1][1]] = f2_iv.mid();
    double f_ce = add_up(max(fabs(sub_dn(f0_iv.lo,inv_c2m_t.c)),fabs(sub_up(f0_iv.hi,inv_c2m_t.c))),
                  add_up(max(fabs(sub_dn(f1_iv.lo,inv_c2m_t.g[1])),fabs(sub_up(f1_iv.hi,inv_c2m_t.g[1]))),
                         max(fabs(sub_dn(f2_iv.lo,inv_c2m_t.q[QIDX[1][1]])),fabs(sub_up(f2_iv.hi,inv_c2m_t.q[QIDX[1][1]])))));
    inv_c2m_t.rem = Iv(-add_up(f_rem, f_ce), add_up(f_rem, f_ce));

    Iv sc0(sqrt_dn_upmode(c0.lo), sqrt_up(c0.hi));
    Iv isc0(-div_up(-1.0, sc0.hi), div_up(1.0, sc0.lo));
    Iv g0_iv = sc0;
    Iv g1_iv = (Iv(-1.0)*s0i*isc0)*shi;
    Iv g2_iv = (Iv(-1.0)*isc0*ic0)*Iv(mul_dn(sh,sh),mul_up(sh,sh));
    double isc_hi = div_up(1.0, sqrt_dn_upmode(c2m_iv.lo));
    double g_rem = mul_up(sh3, mul_up(s2_iv.hi, mul_up(ic_hi2, isc_hi)));
    TM2 sc2m_t;
    sc2m_t.c = g0_iv.mid(); sc2m_t.g[1] = g1_iv.mid(); sc2m_t.q[QIDX[1][1]] = g2_iv.mid();
    double g_ce = add_up(max(fabs(sub_dn(g0_iv.lo,sc2m_t.c)),fabs(sub_up(g0_iv.hi,sc2m_t.c))),
                  add_up(max(fabs(sub_dn(g1_iv.lo,sc2m_t.g[1])),fabs(sub_up(g1_iv.hi,sc2m_t.g[1]))),
                         max(fabs(sub_dn(g2_iv.lo,sc2m_t.q[QIDX[1][1]])),fabs(sub_up(g2_iv.hi,sc2m_t.q[QIDX[1][1]])))));
    sc2m_t.rem = Iv(-add_up(g_rem, g_ce), add_up(g_rem, g_ce));

    TM2 b2_t = s2_t * sc2m_t;
    TM2 eta_t = nu_t * inv_c2m_t;
    TM2 e2sq_t = e2_t * e2_t;

    fesetround(FE_TONEAREST);
    double e1m=e1_t.c, opm=op_t.c, omm=om_t.c, e2m=e2_t.c, b2m=b2_t.c, etam=eta_t.c;
    double Pxm=Px_t.c, Pym=Py_t.c, Qxm=Qx_t.c, Qym=Qy_t.c;
    complex<double> Tc[3] = { {opm*Pym, b2m*opm*Qym}, {-2.0*Pxm, -2.0*b2m*Qxm}, {-omm*Pym, -b2m*omm*Qym} };
    complex<double> Uc[3] = { {Pxm, b2m*Qxm}, {2.0*Pym, 2.0*b2m*Qym}, {-Pxm, -b2m*Qxm} };
    complex<double> P4c[5]{};
    for(int i=0;i<3;++i) for(int j=0;j<3;++j) P4c[i+j] += Tc[i]*Uc[j];
    P4c[1] -= 2.0*e1m*e2m*e2m; P4c[3] -= 2.0*e1m*e2m*e2m;
    int hi = 4; while(hi > 0 && abs(P4c[hi]) < 1e-12) --hi;
    if (hi < 2) { fesetround(FE_UPWARD); return false; }
    complex<double> cp[5], r4[4];
    for(int i=0;i<=hi;++i) cp[i] = P4c[i]/P4c[hi];
    for(int k=0;k<hi;++k){ double a=TWO_PI_D*(k+0.137)/hi; r4[k]={0.85*cos(a), 0.85*sin(a)}; }
    for(int it=0;it<60;++it){
        double md=0;
        for(int i=0;i<hi;++i){
            complex<double> z=r4[i], pv=cp[hi], dpv=0;
            for(int m=hi-1;m>=0;--m){ dpv=dpv*z+pv; pv=pv*z+cp[m]; }
            if(abs(pv)<1e-14) continue;
            complex<double> sm=0; for(int j=0;j<hi;++j) if(j!=i && abs(z-r4[j])>1e-14) sm+=1.0/(z-r4[j]);
            complex<double> dz=pv/(dpv-pv*sm); r4[i]-=dz; md=max(md, abs(dz)/max(1.0,abs(z)));
        }
        if(md<1e-11) break;
    }

    struct BwCand { int c1; complex<double> x0, W0, Y11, Y12, Y21, Y22; };
    vector<BwCand> cands;
    auto eval_pt = [&](int c1, complex<double> x, complex<double> W, complex<double>& f1, complex<double>& f2,
                       complex<double>& f1x, complex<double>& f1w, complex<double>& f2x, complex<double>& f2w) {
        complex<double> x2 = x*x;
        complex<double> q1, dq1, TP, dTP, TQ, dTQ, U1P, dU1P, U1Q, dU1Q, poly1, dpoly1;
        if (c1 == 0) {
            q1 = opm + omm*x2; dq1 = 2.0*omm*x;
            TP = opm*Pym - 2.0*Pxm*x - omm*Pym*x2; dTP = -2.0*Pxm - 2.0*omm*Pym*x;
            TQ = opm*Qym - 2.0*Qxm*x - omm*Qym*x2; dTQ = -2.0*Qxm - 2.0*omm*Qym*x;
            U1P = Pxm + 2.0*Pym*x - Pxm*x2; dU1P = 2.0*Pym - 2.0*Pxm*x;
            U1Q = Qxm + 2.0*Qym*x - Qxm*x2; dU1Q = 2.0*Qym - 2.0*Qxm*x;
            poly1 = x*(1.0 + x2); dpoly1 = 1.0 + 3.0*x2;
        } else {
            q1 = omm + opm*x2; dq1 = 2.0*opm*x;
            TP = -omm*Pym - 2.0*Pxm*x + opm*Pym*x2; dTP = -2.0*Pxm + 2.0*opm*Pym*x;
            TQ = -omm*Qym - 2.0*Qxm*x + opm*Qym*x2; dTQ = -2.0*Qxm + 2.0*opm*Qym*x;
            U1P = -Pxm + 2.0*Pym*x + Pxm*x2; dU1P = 2.0*Pym + 2.0*Pxm*x;
            U1Q = -Qxm + 2.0*Qym*x + Qxm*x2; dU1Q = 2.0*Qym + 2.0*Qxm*x;
            poly1 = x*(1.0 + x2); dpoly1 = 1.0 + 3.0*x2;
        }
        complex<double> ew = etam*W, ew2 = ew*ew, ew4 = ew2*ew2;
        complex<double> c_a = 1.0 + ew2 - 2.0*e2m*ew, dc_a = 2.0*etam*(ew - e2m);
        complex<double> c_b = complex<double>(0.0, b2m)*(1.0 - ew2), dc_b = complex<double>(0.0, -2.0*b2m*etam)*ew;
        complex<double> br1 = TP*c_a + TQ*c_b;
        f1 = q1*br1 - 4.0*e1m*poly1*W;
        f1x = dq1*br1 + q1*(dTP*c_a + dTQ*c_b) - 4.0*e1m*dpoly1*W;
        f1w = q1*(TP*dc_a + TQ*dc_b) - 4.0*e1m*poly1;
        complex<double> i1m = complex<double>(0.0, 1.0)*(1.0 - ew2), di1m = complex<double>(0.0, -2.0*etam)*ew;
        complex<double> bp = b2m*(1.0 + ew2), dbp = 2.0*b2m*etam*ew;
        complex<double> S1 = etam*e2m*q1 + U1P, dS1 = etam*e2m*dq1 + dU1P;
        complex<double> br2 = S1*i1m - U1Q*bp;
        f2 = complex<double>(0.0, -e2m*e2m)*q1*(1.0 - ew4) + 2.0*W*br2;
        f2x = complex<double>(0.0, -e2m*e2m)*dq1*(1.0 - ew4) + 2.0*W*(dS1*i1m - dU1Q*bp);
        f2w = complex<double>(0.0, 4.0*e2m*e2m*etam)*q1*ew2*ew + 2.0*br2 + 2.0*W*(S1*di1m - U1Q*dbp);
    };
    for (int k=0; k<hi; ++k) {
        complex<double> t1 = r4[k];
        int c1 = (abs(t1) > 1.0) ? 1 : 0;
        complex<double> x0 = c1 ? (1.0/t1) : t1;
        complex<double> q1 = c1 ? (omm + opm*x0*x0) : (opm + omm*x0*x0);
        complex<double> u1p = c1 ? (-Pxm + 2.0*Pym*x0 + Pxm*x0*x0) : (Pxm + 2.0*Pym*x0 - Pxm*x0*x0);
        complex<double> u1q = c1 ? (-Qxm + 2.0*Qym*x0 + Qxm*x0*x0) : (Qxm + 2.0*Qym*x0 - Qxm*x0*x0);
        complex<double> den = complex<double>(0.0, 1.0)*u1p - b2m*u1q;
        if (abs(den) < 1e-6 || abs(q1) < 1e-4) continue;
        complex<double> W0 = complex<double>(0.0, e2m*e2m)*q1 / (2.0*den);
        complex<double> f1m, f2m, j11, j12, j21, j22;
        bool ok_n = true;
        for (int it=0; it<10; ++it) {
            eval_pt(c1, x0, W0, f1m, f2m, j11, j12, j21, j22);
            complex<double> det = j11*j22 - j12*j21;
            if (!isfinite(det.real()) || !isfinite(det.imag()) || abs(det) < 1e-12) { ok_n=false; break; }
            complex<double> dx = -(j22*f1m - j12*f2m)/det, dW = -(-j21*f1m + j11*f2m)/det;
            x0 += dx; W0 += dW;
            if (max(abs(dx), abs(dW)) < 1e-13) break;
        }
        if (!ok_n) continue;
        if (abs(x0) > 1.25) { x0 = 1.0/x0; c1 ^= 1; }
        eval_pt(c1, x0, W0, f1m, f2m, j11, j12, j21, j22);
        complex<double> det = j11*j22 - j12*j21;
        if (!isfinite(det.real()) || !isfinite(det.imag()) || abs(det) < 1e-12) continue;
        cands.push_back({c1, x0, W0, j22/det, -j12/det, -j21/det, j11/det});
    }
    fesetround(FE_UPWARD);
    if (cands.size() < 2) return false;

    CTM2 cPx(Px_t), cPy(Py_t), cQx(Qx_t), cQy(Qy_t), cb2(b2_t), ce1(e1_t), ce2(e2_t), ce2sq(e2sq_t);
    CTM2 cop(op_t), com(om_t), ceta(eta_t);
    Iv eta_r = eta_t.range();
    CIv iPx(Px_t.range()), iPy(Py_t.range()), iQx(Qx_t.range()), iQy(Qy_t.range());
    CIv ib2(b2_t.range()), ie1(e1_iv), ie2(e2_t.range()), ie2sq(e2sq_t.range()), iop(op_t.range()), iom(om_t.range()), ieta(eta_r);

    vector<tuple<int, CIv, CIv>> ok_bw;
    double best_fail = 1e9;
    for (auto& cd : cands) {
        CTM2 cY11(cd.Y11.real(), cd.Y11.imag()), cY12(cd.Y12.real(), cd.Y12.imag());
        CTM2 cY21(cd.Y21.real(), cd.Y21.imag()), cY22(cd.Y22.real(), cd.Y22.imag());
        auto eval_tm2 = [&](const CTM2& X, const CTM2& W, CTM2& f1, CTM2& f2) {
            CTM2 X2 = X*X;
            CTM2 q1 = (cd.c1==0) ? (cop + com*X2) : (com + cop*X2);
            CTM2 TP = (cd.c1==0) ? (cop*cPy - 2.0*cPx*X - com*cPy*X2) : (CTM2(0.0) - com*cPy - 2.0*cPx*X + cop*cPy*X2);
            CTM2 TQ = (cd.c1==0) ? (cop*cQy - 2.0*cQx*X - com*cQy*X2) : (CTM2(0.0) - com*cQy - 2.0*cQx*X + cop*cQy*X2);
            CTM2 U1P = (cd.c1==0) ? (cPx + 2.0*cPy*X - cPx*X2) : (CTM2(0.0) - cPx + 2.0*cPy*X + cPx*X2);
            CTM2 U1Q = (cd.c1==0) ? (cQx + 2.0*cQy*X - cQx*X2) : (CTM2(0.0) - cQx + 2.0*cQy*X + cQx*X2);
            CTM2 poly1 = X*(CTM2(1.0) + X2);
            CTM2 ew = ceta*W, ew2 = ew*ew, ew4 = ew2*ew2;
            CTM2 c_a = CTM2(1.0) + ew2 - 2.0*ce2*ew;
            CTM2 c_b = (CTM2(0.0, 1.0)*cb2)*(CTM2(1.0) - ew2);
            f1 = q1*(TP*c_a + TQ*c_b) - 4.0*ce1*poly1*W;
            CTM2 i1m = CTM2(0.0, 1.0)*(CTM2(1.0) - ew2);
            CTM2 bp = cb2*(CTM2(1.0) + ew2);
            CTM2 S1 = ceta*ce2*q1 + U1P;
            f2 = (CTM2(0.0, -1.0)*ce2sq)*q1*(CTM2(1.0) - ew4) + 2.0*W*(S1*i1m - U1Q*bp);
        };
        CTM2 F1_0, F2_0; eval_tm2(CTM2(cd.x0.real(),cd.x0.imag()), CTM2(cd.W0.real(),cd.W0.imag()), F1_0, F2_0);
        CTM2 V1_0 = cY11*F1_0 + cY12*F2_0, V2_0 = cY21*F1_0 + cY22*F2_0;
        CTM2 X_lin(cd.x0.real(),cd.x0.imag()), W_lin(cd.W0.real(),cd.W0.imag());
        for(int k=0;k<6;++k){ X_lin.re.g[k]=-V1_0.re.g[k]; X_lin.im.g[k]=-V1_0.im.g[k]; W_lin.re.g[k]=-V2_0.re.g[k]; W_lin.im.g[k]=-V2_0.im.g[k]; }
        CTM2 F1_1, F2_1; eval_tm2(X_lin, W_lin, F1_1, F2_1);
        CTM2 V1_1 = cY11*F1_1 + cY12*F2_1, V2_1 = cY21*F1_1 + cY22*F2_1;
        CTM2 X_q = X_lin, W_q = W_lin;
        for(int m=0;m<21;++m){ X_q.re.q[m]=-V1_1.re.q[m]; X_q.im.q[m]=-V1_1.im.q[m]; W_q.re.q[m]=-V2_1.re.q[m]; W_q.im.q[m]=-V2_1.im.q[m]; }
        CTM2 F1_r, F2_r; eval_tm2(X_q, W_q, F1_r, F2_r);
        CTM2 V1_r = cY11*F1_r + cY12*F2_r, V2_r = cY21*F1_r + cY22*F2_r;
        CIv v1 = V1_r.range(), v2 = V2_r.range();
        double eX = max(v1.re.abs_hi(), v1.im.abs_hi()), eW = max(v2.re.abs_hi(), v2.im.abs_hi());
        if (!isfinite(eX) || !isfinite(eW)) continue;
        CIv Xqr = X_q.range(), Wqr = W_q.range();
        CIv iY11(Iv(cd.Y11.real()),Iv(cd.Y11.imag())), iY12(Iv(cd.Y12.real()),Iv(cd.Y12.imag()));
        CIv iY21(Iv(cd.Y21.real()),Iv(cd.Y21.imag())), iY22(Iv(cd.Y22.real()),Iv(cd.Y22.imag()));
        bool cert_this = false;
        double best_kratio = 1e9;
        double mults[3] = {1.5, 2.5, 5.0};
        for (double mult : mults) {
            double rX = max(1e-7, mul_up(mult, eX)), rW = max(1e-7, mul_up(mult, eW));
            CIv XB(Iv(sub_dn(Xqr.re.lo,rX),add_up(Xqr.re.hi,rX)), Iv(sub_dn(Xqr.im.lo,rX),add_up(Xqr.im.hi,rX)));
            CIv WB(Iv(sub_dn(Wqr.re.lo,rW),add_up(Wqr.re.hi,rW)), Iv(sub_dn(Wqr.im.lo,rW),add_up(Wqr.im.hi,rW)));
            if (WB.re.contains_zero() && WB.im.contains_zero()) continue;
            if (!(mul_up(eta_r.hi, WB.abs_hi()) < 1.0)) continue;
            CIv XB2 = XB*XB;
            CIv q1v = (cd.c1==0) ? (iop + iom*XB2) : (iom + iop*XB2);
            if (q1v.re.contains_zero() && q1v.im.contains_zero()) continue;

            CIv dq1 = (cd.c1==0) ? (CIv(Iv(2.0))*iom*XB) : (CIv(Iv(2.0))*iop*XB);
            CIv TP = (cd.c1==0) ? (iop*iPy - CIv(Iv(2.0))*iPx*XB - iom*iPy*XB2) : (CIv(Iv(0.0)) - iom*iPy - CIv(Iv(2.0))*iPx*XB + iop*iPy*XB2);
            CIv dTP = (cd.c1==0) ? (CIv(Iv(0.0)) - CIv(Iv(2.0))*iPx - CIv(Iv(2.0))*iom*iPy*XB) : (CIv(Iv(0.0)) - CIv(Iv(2.0))*iPx + CIv(Iv(2.0))*iop*iPy*XB);
            CIv TQ = (cd.c1==0) ? (iop*iQy - CIv(Iv(2.0))*iQx*XB - iom*iQy*XB2) : (CIv(Iv(0.0)) - iom*iQy - CIv(Iv(2.0))*iQx*XB + iop*iQy*XB2);
            CIv dTQ = (cd.c1==0) ? (CIv(Iv(0.0)) - CIv(Iv(2.0))*iQx - CIv(Iv(2.0))*iom*iQy*XB) : (CIv(Iv(0.0)) - CIv(Iv(2.0))*iQx + CIv(Iv(2.0))*iop*iQy*XB);
            CIv U1P = (cd.c1==0) ? (iPx + CIv(Iv(2.0))*iPy*XB - iPx*XB2) : (CIv(Iv(0.0)) - iPx + CIv(Iv(2.0))*iPy*XB + iPx*XB2);
            CIv dU1P = (cd.c1==0) ? (CIv(Iv(2.0))*iPy - CIv(Iv(2.0))*iPx*XB) : (CIv(Iv(2.0))*iPy + CIv(Iv(2.0))*iPx*XB);
            CIv U1Q = (cd.c1==0) ? (iQx + CIv(Iv(2.0))*iQy*XB - iQx*XB2) : (CIv(Iv(0.0)) - iQx + CIv(Iv(2.0))*iQy*XB + iQx*XB2);
            CIv dU1Q = (cd.c1==0) ? (CIv(Iv(2.0))*iQy - CIv(Iv(2.0))*iQx*XB) : (CIv(Iv(2.0))*iQy + CIv(Iv(2.0))*iQx*XB);
            CIv poly1 = XB*(CIv(Iv(1.0)) + XB2), dpoly1 = CIv(Iv(1.0)) + CIv(Iv(3.0))*XB2;
            CIv ew = ieta*WB, ew2 = ew*ew, ew4 = ew2*ew2;
            CIv c_a = CIv(Iv(1.0)) + ew2 - CIv(Iv(2.0))*ie2*ew, dc_a = CIv(Iv(2.0))*ieta*(ew - ie2);
            CIv c_b = (CIv(Iv(0.0),Iv(1.0))*ib2)*(CIv(Iv(1.0)) - ew2), dc_b = (CIv(Iv(0.0),Iv(-2.0))*ib2*ieta)*ew;
            CIv br1 = TP*c_a + TQ*c_b;
            CIv J11 = dq1*br1 + q1v*(dTP*c_a + dTQ*c_b) - CIv(Iv(4.0))*ie1*dpoly1*WB;
            CIv J12 = q1v*(TP*dc_a + TQ*dc_b) - CIv(Iv(4.0))*ie1*poly1;
            CIv i1m = CIv(Iv(0.0),Iv(1.0))*(CIv(Iv(1.0)) - ew2), di1m = CIv(Iv(0.0),Iv(-2.0))*ieta*ew;
            CIv bp = ib2*(CIv(Iv(1.0)) + ew2), dbp = CIv(Iv(2.0))*ib2*ieta*ew;
            CIv S1 = ieta*ie2*q1v + U1P, dS1 = ieta*ie2*dq1 + dU1P;
            CIv br2 = S1*i1m - U1Q*bp;
            CIv J21 = (CIv(Iv(0.0),Iv(-1.0))*ie2sq)*dq1*(CIv(Iv(1.0)) - ew4) + CIv(Iv(2.0))*WB*(dS1*i1m - dU1Q*bp);
            CIv J22 = (CIv(Iv(0.0),Iv(4.0))*ie2sq*ieta)*q1v*ew2*ew + CIv(Iv(2.0))*br2 + CIv(Iv(2.0))*WB*(S1*di1m - U1Q*dbp);

            CIv K11 = CIv(Iv(1.0)) - (iY11*J11 + iY12*J21), K12 = CIv(Iv(0.0)) - (iY11*J12 + iY12*J22);
            CIv K21 = CIv(Iv(0.0)) - (iY21*J11 + iY22*J21), K22 = CIv(Iv(1.0)) - (iY21*J12 + iY22*J22);
            CIv dX(Iv(-rX,rX),Iv(-rX,rX)), dW(Iv(-rW,rW),Iv(-rW,rW));
            CIv img1 = (CIv(Iv(0.0)) - v1) + K11*dX + K12*dW;
            CIv img2 = (CIv(Iv(0.0)) - v2) + K21*dX + K22*dW;
            double kr = max(div_up(max(img1.re.abs_hi(),img1.im.abs_hi()), rX),
                            div_up(max(img2.re.abs_hi(),img2.im.abs_hi()), rW));
            if (kr < best_kratio) best_kratio = kr;
            if (max(img1.re.abs_hi(),img1.im.abs_hi()) < rX && max(img2.re.abs_hi(),img2.im.abs_hi()) < rW) {
                bool dup = false;
                for (auto& [gc1, gXB, gWB] : ok_bw) {
                    CIv d1 = (cd.c1 == gc1) ? (XB - gXB) : (XB*gXB - CIv(Iv(1.0)));
                    CIv d2 = WB - gWB;
                    if ((d1.re.contains_zero() && d1.im.contains_zero()) && (d2.re.contains_zero() && d2.im.contains_zero())) { dup = true; break; }
                }
                if (!dup) ok_bw.push_back({cd.c1, XB, WB});
                cert_this = true;
                break;
            }
        }
        if ((int)ok_bw.size() >= 2) return true;
        if (!cert_this && abs(cd.W0) < 2.5 && best_kratio < 1e8) {
            double sc_x = max(0.05, abs(cd.x0)), sc_w = max(0.05, abs(cd.W0));
            if (best_kratio < best_fail) {
                best_fail = best_kratio; bw_score = best_kratio;
                for(int k=0;k<6;++k) {
                    bw_sens[k] = max(max(hypot(X_lin.re.g[k],X_lin.im.g[k])/sc_x, hypot(W_lin.re.g[k],W_lin.im.g[k])/sc_w),
                                     max(hypot(X_q.re.q[QIDX[k][k]],X_q.im.q[QIDX[k][k]])/sc_x, hypot(W_q.re.q[QIDX[k][k]],W_q.im.q[QIDX[k][k]])/sc_w));
                }
            }
        }
    }
    return false;
}

// Exact 2D Rouche degree-2 certificate for colliding non-real double roots in Chart II!
// Given a candidate midpoint (xm, ym) near a rank-1 Jacobian complex double root in chart (c1, c2),
// transforms (x, y) = (xm, ym) + P*(u, v) and G = Q*F so G1 = u + O(|u,v|^2), G2 = c2*v^2 + O(u, v^3).
// Proves deg((F1,F2), D, 0) = 2 with D strictly non-real (disjoint from conj(D)) and q1, q2 != 0
// => >= 4 non-real roots in P^1 x P^1 \ BasePoints => <= 12 real stationary points (instant 8A)!
bool certify_double_nonreal_root(const SysC1_4& S, int c1, int c2, complex<double> xm, complex<double> ym) {
    if (!isfinite(xm.real()) || !isfinite(xm.imag()) || !isfinite(ym.real()) || !isfinite(ym.imag())) return false;
    if (fabs(xm.imag()) < 1e-4 && fabs(ym.imag()) < 1e-4) return false;

    // 1) Compute midpoint Jacobian J0 and constant scalar preconditioning matrices P, Q in FE_TONEAREST:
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

    // 2) Exact outward powers of xm, ym and shifted Taylor coefficients A1[a][b], A2[a][b]:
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

    // 3) Apply Q and P in CTM2 for a+b<=2, then apply linear parameter tracking u = Uc(p)+u', v = Vc(p)+v'!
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

    // Linear parameter tracking: Uc(p) cancels O(h) of G1(0,0), Vc(p) cancels O(h) of G2_v(0,0)!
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

    // Higher degrees a+b >= 3 in exact outward CIv (evaluated at |u|<=ruc+ru, |v|<=rvc+rv!):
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
    Iv opr = S.op_e1.range(), omr = S.om_e1.range(), c2mr = S.c2m.range();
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
            // Verify strictly non-real (disjoint from conjugate!) and zero base points on entire shifted bidisk:
            double dxr = add_up(mul_up(p00a, ru), mul_up(p01a, rv));
            double dyr = add_up(mul_up(p10a, ru), mul_up(p11a, rv));
            CIv XB(Iv(sub_dn(Xc_r.re.lo, dxr), add_up(Xc_r.re.hi, dxr)), Iv(sub_dn(Xc_r.im.lo, dxr), add_up(Xc_r.im.hi, dxr)));
            CIv YB(Iv(sub_dn(Yc_r.re.lo, dyr), add_up(Yc_r.re.hi, dyr)), Iv(sub_dn(Yc_r.im.lo, dyr), add_up(Yc_r.im.hi, dyr)));
            if (XB.im.contains_zero() && YB.im.contains_zero()) continue;
            CIv q1v = (c1==0) ? (CIv(opr) + CIv(omr)*(XB*XB)) : (CIv(omr) + CIv(opr)*(XB*XB));
            CIv q2v = (c2==0) ? (CIv(c2mr) + YB*YB) : (CIv(Iv(1.0)) + CIv(c2mr)*(YB*YB));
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
    TM1 nu, s2, e1, e2, c2m, op_e1, om_e1;
    TM1 F1[5][3], F2[3][5];
    Iv F1r[5][3], F2r[3][5];
};
SysC1_1 build_sys_c1_1(const Iv box[6]) {
    SysC1_1 S;
    S.nu=iv_to_tm1(box[0],0); S.s2=iv_to_tm1(box[1],1); S.e1=iv_to_tm1(box[2],2);
    double am=box[3].mid(), ah=max(sub_up(box[3].hi,am),sub_up(am,box[3].lo));
    TM1 ca=cos_tm1(am,ah,3), sa=sin_tm1(am,ah,3);
    TM1 cI=iv_to_tm1(box[4],4);
    double bm=box[5].mid(), bh=max(sub_up(box[5].hi,bm),sub_up(bm,box[5].lo));
    TM1 cb=cos_tm1(bm,bh,5), sb=sin_tm1(bm,bh,5);
    TM1 hp=0.5*(TM1(1.0)+cI), hm=0.5*(TM1(1.0)-cI);
    TM1 Px=hp*ca+hm*cb, Py=hp*sa+hm*sb;
    TM1 Qx=hm*sb-hp*sa, Qy=hp*ca-hm*cb;
    TM1 s2sq=S.s2*S.s2;
    S.e2=TM1(1.0)-s2sq; S.c2m=TM1(2.0)-s2sq; S.op_e1=TM1(1.0)+S.e1; S.om_e1=TM1(1.0)-S.e1;
    TM1 op2=S.op_e1*S.op_e1, om2=S.om_e1*S.om_e1;
    TM1 q1PT[5]={op2*Py, (-2.0)*(S.op_e1*Px), TM1(0.0), (-2.0)*(S.om_e1*Px), -(om2*Py)};
    TM1 q1QT[5]={op2*Qy, (-2.0)*(S.op_e1*Qx), TM1(0.0), (-2.0)*(S.om_e1*Qx), -(om2*Qy)};
    TM1 nus2sq=S.nu*s2sq, two_nus2=2.0*(S.nu*S.s2), neg_nu=-S.nu;
    TM1 two_e1_c2m=2.0*(S.e1*S.c2m), two_e1=2.0*S.e1;
    for(int i=0;i<5;++i) if(i!=2){ S.F1[i][0]=nus2sq*q1PT[i]; S.F1[i][1]=two_nus2*q1QT[i]; S.F1[i][2]=neg_nu*q1PT[i]; }
    S.F1[1][0]=S.F1[1][0]-two_e1_c2m; S.F1[3][0]=S.F1[3][0]-two_e1_c2m;
    S.F1[1][2]=S.F1[1][2]-two_e1;     S.F1[3][2]=S.F1[3][2]-two_e1;
    TM1 c2m2=S.c2m*S.c2m, s2_c2m2=S.s2*c2m2, two_c2m=2.0*S.c2m;
    TM1 U1P[3]={Px,2.0*Py,-Px}, U1Q[3]={Qx,2.0*Qy,-Qx};
    TM1 two_e2nu=2.0*(S.e2*S.nu), two_e2nu_op=two_e2nu*S.op_e1, two_e2nu_om=two_e2nu*S.om_e1;
    TM1 two_e2nus2_op=two_e2nu_op*s2sq, two_e2nus2_om=two_e2nu_om*s2sq;
    for(int i=0;i<3;++i){
        S.F2[i][0]=s2_c2m2*U1Q[i]; S.F2[i][1]=-(two_c2m*U1P[i]); S.F2[i][2]=TM1(0.0);
        S.F2[i][3]=(-2.0)*U1P[i];  S.F2[i][4]=-(S.s2*U1Q[i]);
    }
    S.F2[0][1]=S.F2[0][1]-two_e2nus2_op; S.F2[2][1]=S.F2[2][1]-two_e2nus2_om;
    S.F2[0][3]=S.F2[0][3]-two_e2nu_op;   S.F2[2][3]=S.F2[2][3]-two_e2nu_om;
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
            CTM1 q2_t = (c2==0) ? (CTM1(S.c2m) + Yout*Yout) : (CTM1(1.0) + CTM1(S.c2m)*(Yout*Yout));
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
    // box: [0]=nu, [1]=s2, [2]=e1, [3]=alpha, [4]=cI, [5]=beta
    // Exact Iv for e2 = 1 - s2^2 and d = sqrt(nu)*s2:
    Iv s2sq(mul_dn(box[1].lo, box[1].lo), mul_up(box[1].hi, box[1].hi));
    Iv e2 = Iv(1.0) - s2sq;
    if (ex.e_circ > 0.0) {
        if (box[2].hi <= ex.e_circ || e2.hi <= ex.e_circ) return true;
    }
    if (ex.eta_B > 0.0) {
        double cos_eta_up = cos_iv(Iv(ex.eta_B)).hi;
        if (box[2].hi <= ex.eta_B && e2.hi <= ex.eta_B && box[4].lo >= cos_eta_up) return true;
    }
    if (ex.coinc_eps > 0.0 && box[0].lo > 0.5 && box[2].lo >= 0.045) {
        // Exact Theorem B3 tube (#484): e1>=0.045, 1-d<=eps, |mu-(1-e1)|<=eps, |sin al|<=eps (cos al>0), sqrt(2(1-cI))<=eps
        double snu_lo = sqrt_dn_upmode(box[0].lo);
        double d_lo = mul_dn(snu_lo, box[1].lo);
        Iv mu_iv(-div_up(-1.0, box[0].hi), div_up(1.0, box[0].lo));
        Iv diff_mu = mu_iv - (Iv(1.0) - box[2]);
        double bxy_hi = sqrt_up(max(0.0, mul_up(2.0, sub_up(1.0, box[4].lo))));
        Iv sa = sin_iv(box[3]), ca = cos_iv(box[3]);
        if (sub_up(1.0, d_lo) <= ex.coinc_eps && diff_mu.abs_hi() <= ex.coinc_eps &&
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
    atomic<long long> cert_8a{0}, cert_8b_free{0}, excl_cnt{0}, visit_cnt{0}, fail_cnt{0}, init_done{0}, wind_ok{0};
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
                     << " t=" << setprecision(1) << fixed << el << "s\n" << flush;
            }

                if (box_excluded(nd.box, ex)) {
                    excl_cnt.fetch_add(1, memory_order_relaxed);
                    continue;
                }
                WindFailInfo wf;
                // Theorem B1 (Corollary B1-A dynamic, Case A, Case B — algebra/verify_theorem_b1_tiny_e2.py):
                if (nd.box[0].hi <= 0.05 && nd.box[2].lo >= 0.05) {
                    double rho_hi = div_up(mul_up(add_up(1.0, nd.box[2].hi), nd.box[0].hi), nd.box[2].lo);
                    if (rho_hi <= 0.05) {
                        Iv ca = cos_iv(nd.box[3]), sa = sin_iv(nd.box[3]), cb = cos_iv(nd.box[5]), sb = sin_iv(nd.box[5]);
                        Iv hp = Iv(0.5)*(Iv(1.0) + nd.box[4]), hm = Iv(0.5)*(Iv(1.0) - nd.box[4]);
                        Iv Px = hp*ca + hm*cb, Py = hp*sa + hm*sb, Qx = hm*sb - hp*sa, Qy = hp*ca - hm*cb;
                        Iv s2sq(mul_dn(nd.box[1].lo, nd.box[1].lo), mul_up(nd.box[1].hi, nd.box[1].hi));
                        Iv e2 = Iv(1.0) - s2sq;
                        Iv op_e2 = Iv(1.0) + e2;
                        Iv b2sq = s2sq * (Iv(2.0) - s2sq);
                        Iv inv_den(-div_up(-1.0, mul_up(op_e2.hi, op_e2.hi)), div_up(1.0, mul_dn(op_e2.lo, op_e2.lo)));
                        Iv sig_x_sq = (Px*Px + b2sq*(Qx*Qx)) * inv_den;
                        Iv sig_y_sq = (Py*Py + b2sq*(Qy*Qy)) * inv_den;
                        // Corollary B1-A (exact d=1 Rouche on |w|=2 for 10*rho<=1/2): sx > (71/16)*rho + (24625/3)*rho^2
                        double sx_lo = (sig_x_sq.lo > 0.0) ? sqrt_dn_upmode(sig_x_sq.lo) : 0.0;
                        double req_sx = add_up(mul_up(4.4375, rho_hi), mul_up(8209.0, mul_up(rho_hi, rho_hi)));
                        bool b1a_ok = (sx_lo > req_sx);
                        bool b1_caseA_ok = false;
                        if (!b1a_ok && rho_hi <= 0.0375 && e2.lo >= 0.5) {
                            double lhs_a = sub_dn(-div_up(-nd.box[2].lo, 18.0), sig_y_sq.hi);
                            double rhs_a = mul_up(45500.0, mul_up(sig_y_sq.hi, rho_hi));
                            if (lhs_a > rhs_a && lhs_a > 0.0) b1_caseA_ok = true;
                        }
                        // Theorem B1 Case B (exact 2x2 + 4x4 M-matrix for rho<=3.5e-5, sigma_y^2 > 3.25e8*rho)
                        bool b1_caseB_ok = (!b1a_ok && !b1_caseA_ok && rho_hi <= 3.5e-5 && sig_y_sq.lo > mul_up(3.25e8, rho_hi));
                        if (b1a_ok || b1_caseA_ok || b1_caseB_ok) {
                            cert_8a.fetch_add(1, memory_order_relaxed);
                            int cur=max_d.load(); while(nd.depth>cur && !max_d.compare_exchange_weak(cur, nd.depth)) {}
                            continue;
                        }
                    }
                }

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
                        auto cands = find_c1_roots(nd.box[0].mid(), nd.box[1].mid(), nd.box[2].mid(), nd.box[3].mid(), nd.box[4].mid(), nd.box[5].mid());
                        fesetround(FE_UPWARD);
                        if (!cands.empty()) {
                            done8a = try_list_4(cands.data(), (int)cands.size(), 2);
                        }
                    }
                } else {
                    SysC1_2 S2 = build_sys_c2_2(nd.box);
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
                            RootEval ev = tm2_banach_turbo(S2, h.c1, h.c2, h.x0, h.y0, X2, Y2, false);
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
                        auto cands = find_c1_roots(nd.box[0].mid(), nd.box[1].mid(), nd.box[2].mid(), nd.box[3].mid(), nd.box[4].mid(), nd.box[5].mid());
                        fesetround(FE_UPWARD);
                        if (!cands.empty()) {
                            done8a = try_list_2(cands.data(), (int)cands.size(), 2);
                        }
                    }
                }

                // Stage 2: ~15 us pre-screened 1D Winding BEFORE lazy TM4 for depth >= 14 (or fine boxes)!
                bool try_wind = (nd.depth >= 14) ||
                                (nd.box[2].lo < 0.26 && nd.depth >= 12) ||
                                ((nd.box[0].hi - nd.box[0].lo) < 0.025 && (nd.box[1].hi - nd.box[1].lo) < 0.015 &&
                                 (nd.box[2].hi - nd.box[2].lo) < 0.015 && (nd.box[4].hi - nd.box[4].lo) < 0.02);
                if (!done8a && try_wind) {
                    if (try_certify_winding_c2(nd.box, &wf)) {
                        done8a = true;
                        wind_ok.fetch_add(1, memory_order_relaxed);
                    } else if ((nd.depth >= 20 || (nd.box[2].lo < 0.26 && nd.depth >= 15)) && wf.ratio < 2.4) {
                        wind_near = true;
                    }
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
                if (!done8a && nd.box[1].hi <= 0.20) {
                    ensure_S();
                    double perp_r1 = 0.0, perp_r2 = 0.0;
                    int perp_mode = certify_nu0_perp_anti(S, nd.box, perp_r1, perp_r2);
                    if (perp_mode == 2) {
                        done8a = true;
                    } else if ((perp_mode == 1 || perp_mode == 3) && !ok2.empty()) {
                        for (auto& [gc1, gc2, gX, gY] : ok2) {
                            CIv gXr = gX.range(), gYr = gY.range();
                            bool disj_y = (perp_mode == 1)
                                ? ((gc2 == 0 && perp_r2 < civ_abs_lo(gYr)) || (gc2 == 1 && mul_up(perp_r2, gYr.abs_hi()) < 1.0))
                                : ((gc2 == 1 && perp_r2 < civ_abs_lo(gYr)) || (gc2 == 0 && mul_up(perp_r2, gYr.abs_hi()) < 1.0));
                            bool disj_x = false;
                            if (gc1 == 1) {
                                disj_x = (mul_up(add_up(1.0, perp_r1), gXr.abs_hi()) < 1.0);
                            } else {
                                CIv d1(gXr.re, gXr.im - Iv(1.0)), d2(gXr.re, gXr.im + Iv(1.0));
                                disj_x = (perp_r1 < civ_abs_lo(d1)) && (perp_r1 < civ_abs_lo(d2));
                            }
                            if (disj_x || disj_y) {
                                done8a = true; break;
                            }
                        }
                    }
                }
                if (!done8a && nd.box[0].hi <= 0.12 && nd.box[1].hi <= 1.01) {
                    ensure_S();
                    double bw_sens[6]{}; double bw_score = 1e9;
                    if (certify_nu0_blowup(S, nd.box, bw_sens, bw_score)) {
                        done8a = true;
                    } else if (bw_score < 1e8) {
                        array<double,6> bsa; for(int k=0;k<6;++k) bsa[k]=bw_sens[k];
                        fail_evals.push_back({bw_score, bsa});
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
                    int need_idx = max(0, (2 - (int)ok2.size()) - 1);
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
    cout << "[CHART2] nu=[" << root[0].lo << "," << root[0].hi << "] s2=[" << root[1].lo << "," << root[1].hi
         << "] e1=[" << root[2].lo << "," << root[2].hi << "] "
         << "CERT_8A=" << c8a << " WIND=" << wind_ok.load() << " EXCL=" << excl_cnt.load()
         << " "
         << "VISIT=" << visit_cnt.load() << " FAIL=" << fail_cnt.load() << " MAXD=" << max_d.load()
         << " TIME=" << setprecision(2) << secs << "s (" << setprecision(0) << (visit_cnt.load()/max(1e-6,secs)) << " box/s)\n" << flush;
    return (fail_cnt.load() == 0) ? 0 : 1;
}
