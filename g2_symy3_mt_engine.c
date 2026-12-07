/*
 * Multi-Threaded (pthreads) C11 + Coppersmith Block-Wiedemann (PM-Basis / 62-bit Montgomery NTT)
 * G2 Sextic Twist ECDLP Engine (Gaudry-SymS_3 vs. H_c-Masked Ordinate-SymY_3)
 *
 * Features:
 *   - Gaudry-SymS_3   (|FB_x| ~ q/2, d=2, Bezout 4)
 *   - Ordinate-SymY_3 (|FB_y| ~ q/6, d=3, Bezout 9, H_c-masked, radical-free recovery, mu_6 folding)
 *   - Parallel (pthreads, -t) factor-base construction and lock-free deterministic H_c-masked sampling
 *   - Linear algebra modes (--la-mode):
 *       (1) bw       : Coppersmith Block-Wiedemann (B=1,2,4,8) -- zero-barrier column-parallel Krylov
 *                      + Giorgi-Jeannerod-Villard PM-Basis (1-prime 62-bit NTT / 2-prime 55/57-bit CRT)
 *                      + zero-barrier parallel evaluation
 *       (2) par_spmv : Parallel row/col-partitioned CSR+CSC SpMV (B=1) + Half-GCD (PM-Basis B=1)
 *   - Unplanted FIPS 180-4 SHA-256 target derivation and 100% [k_rec]G == Q full-curve verification
 *
 * Build (Apple Silicon / arm64):
 *   clang -O3 -mcpu=apple-m1 -pthread -Wall -Wextra -Werror g2_symy3_mt_engine.c -o g2_symy3_mt_engine -lm
 * Build (generic x86_64 / Linux):
 *   cc -O3 -march=native -pthread -Wall -Wextra -Werror g2_symy3_mt_engine.c -o g2_symy3_mt_engine -lm
 */

#include <stdint.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <sched.h>
#include <sys/resource.h>

typedef unsigned __int128 u128;

/* ============================================================================
 * 1. Zamanlayıcı, PRNG (xoshiro256**) ve FIPS 180-4 SHA-256
 * ============================================================================ */
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

typedef struct {
    uint64_t s[4];
} Rng64;

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(Rng64 *r, uint64_t seed) {
    uint64_t st = seed;
    for (int i = 0; i < 4; ++i) r->s[i] = splitmix64(&st);
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next(Rng64 *r) {
    const uint64_t result = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return result;
}

static inline uint64_t rng_range(Rng64 *r, uint64_t n) {
    return rng_next(r) % n;
}

static inline uint64_t rng_range_nz(Rng64 *r, uint64_t n) {
    return 1ULL + (rng_next(r) % (n - 1ULL));
}

/* FIPS 180-4 SHA-256 */
static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, int n) {
    return (x >> n) | (x << (32 - n));
}

static void sha256_block(uint32_t state[8], const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)blk[4 * i] << 24) | ((uint32_t)blk[4 * i + 1] << 16) |
               ((uint32_t)blk[4 * i + 2] << 8) | (uint32_t)blk[4 * i + 3];
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_compute(const uint8_t *msg, size_t len, uint8_t out[32]) {
    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    size_t i = 0;
    while (i + 64 <= len) {
        sha256_block(state, msg + i);
        i += 64;
    }
    uint8_t pad[128];
    memset(pad, 0, sizeof(pad));
    size_t rem = len - i;
    memcpy(pad, msg + i, rem);
    pad[rem] = 0x80u;
    size_t pad_len = (rem < 56) ? 64 : 128;
    uint64_t bit_len = (uint64_t)len * 8ULL;
    for (int j = 0; j < 8; ++j) {
        pad[pad_len - 1 - j] = (uint8_t)(bit_len >> (8 * j));
    }
    sha256_block(state, pad);
    if (pad_len == 128) sha256_block(state, pad + 64);
    for (int j = 0; j < 8; ++j) {
        out[4 * j]     = (uint8_t)(state[j] >> 24);
        out[4 * j + 1] = (uint8_t)(state[j] >> 16);
        out[4 * j + 2] = (uint8_t)(state[j] >> 8);
        out[4 * j + 3] = (uint8_t)(state[j]);
    }
}

static uint64_t sha256_to_mod(const char *tag, uint64_t mod_n, char hex_out[65]) {
    uint8_t dig[32];
    sha256_compute((const uint8_t *)tag, strlen(tag), dig);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 32; ++i) {
        hex_out[2 * i] = HEX[dig[i] >> 4];
        hex_out[2 * i + 1] = HEX[dig[i] & 0xF];
    }
    hex_out[64] = '\0';
    u128 acc = 0;
    for (int i = 0; i < 32; ++i) {
        acc = (acc * 256u + dig[i]) % mod_n;
    }
    return (uint64_t)acc;
}

/* ============================================================================
 * 2. Barrett64 Modüler Aritmetik, F_{q^2} ve E'(F_{q^2}) Aritmetiği
 * ============================================================================ */
typedef struct {
    uint64_t m;
    uint64_t mu;
    bool fast_barrett;
} ModCtx;

static ModCtx modctx_init(uint64_t m) {
    ModCtx mc;
    mc.m = m;
    if (m > 0 && m < (1ULL << 31)) {
        mc.mu = (uint64_t)(((u128)1 << 64) / m);
        mc.fast_barrett = true;
    } else {
        mc.mu = 0;
        mc.fast_barrett = false;
    }
    return mc;
}

static inline uint64_t mod_add(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t s = a + b;
    return (s >= m) ? (s - m) : s;
}

static inline uint64_t mod_sub(uint64_t a, uint64_t b, uint64_t m) {
    return (a >= b) ? (a - b) : (a + m - b);
}

static inline uint64_t mod_neg(uint64_t a, uint64_t m) {
    return (a == 0) ? 0 : (m - a);
}

static inline uint64_t mod_reduce_u64(uint64_t x, const ModCtx *mc) {
    if (mc->fast_barrett) {
        uint64_t qh = (uint64_t)(((u128)x * mc->mu) >> 64);
        uint64_t r = x - qh * mc->m;
        if (r >= mc->m) r -= mc->m;
        if (r >= mc->m) r -= mc->m;
        return r;
    }
    return x % mc->m;
}

static inline uint64_t mod_reduce_u128(u128 x, const ModCtx *mc) {
    if (mc->fast_barrett && x < ((u128)1 << 64)) {
        return mod_reduce_u64((uint64_t)x, mc);
    }
    return (uint64_t)(x % mc->m);
}

static inline uint64_t mulmod(uint64_t a, uint64_t b, const ModCtx *mc) {
    if (mc->fast_barrett) {
        return mod_reduce_u64(a * b, mc);
    }
    return (uint64_t)(((u128)a * b) % mc->m);
}

static uint64_t powmod(uint64_t a, uint64_t e, const ModCtx *mc) {
    uint64_t res = 1;
    uint64_t b = a % mc->m;
    while (e > 0) {
        if (e & 1ULL) res = mulmod(res, b, mc);
        e >>= 1;
        if (e > 0) b = mulmod(b, b, mc);
    }
    return res;
}

static uint64_t invmod(uint64_t a, uint64_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)m;
    return (uint64_t)t;
}

static bool sqrt_mod_p(uint64_t a, const ModCtx *mq, uint64_t *out) {
    uint64_t q = mq->m;
    a %= q;
    if (a == 0) { *out = 0; return true; }
    if ((q & 3ULL) == 3ULL) {
        uint64_t r = powmod(a, (q + 1ULL) >> 2, mq);
        if (mulmod(r, r, mq) == a) { *out = r; return true; }
        return false;
    }
    if (powmod(a, (q - 1ULL) >> 1, mq) != 1ULL) return false;
    uint64_t q_odd = q - 1ULL;
    int s = 0;
    while ((q_odd & 1ULL) == 0) { q_odd >>= 1; s++; }
    uint64_t z = 2;
    while (powmod(z, (q - 1ULL) >> 1, mq) != q - 1ULL) z++;
    int m = s;
    uint64_t c = powmod(z, q_odd, mq);
    uint64_t t = powmod(a, q_odd, mq);
    uint64_t r = powmod(a, (q_odd + 1ULL) >> 1, mq);
    while (t != 1ULL) {
        int i = 1;
        uint64_t t2i = mulmod(t, t, mq);
        while (t2i != 1ULL) { t2i = mulmod(t2i, t2i, mq); i++; }
        uint64_t b = powmod(c, 1ULL << (m - i - 1), mq);
        m = i;
        c = mulmod(b, b, mq);
        t = mulmod(t, c, mq);
        r = mulmod(r, b, mq);
    }
    *out = r;
    return true;
}

typedef struct {
    uint64_t c0;
    uint64_t c1;
} Fq2;

typedef struct {
    ModCtx mq;
    uint64_t q;
    uint64_t delta;
    uint64_t inv2;
    Fq2 Bp;
    Fq2 zeta3;
    Fq2 zeta3_sq;
    uint64_t r;
    ModCtx mr;
    uint64_t c_cof;
    uint64_t lam;
} CurveCtx;

static inline bool fq2_eq(Fq2 a, Fq2 b) { return a.c0 == b.c0 && a.c1 == b.c1; }
static inline bool fq2_is_zero(Fq2 a) { return a.c0 == 0 && a.c1 == 0; }

static inline Fq2 fq2_add(Fq2 a, Fq2 b, const CurveCtx *C) {
    return (Fq2){ mod_add(a.c0, b.c0, C->q), mod_add(a.c1, b.c1, C->q) };
}

static inline Fq2 fq2_sub(Fq2 a, Fq2 b, const CurveCtx *C) {
    return (Fq2){ mod_sub(a.c0, b.c0, C->q), mod_sub(a.c1, b.c1, C->q) };
}

static inline Fq2 fq2_neg(Fq2 a, const CurveCtx *C) {
    return (Fq2){ mod_neg(a.c0, C->q), mod_neg(a.c1, C->q) };
}

static inline Fq2 fq2_mul(Fq2 a, Fq2 b, const CurveCtx *C) {
    uint64_t a0b0 = mulmod(a.c0, b.c0, &C->mq);
    uint64_t a1b1 = mulmod(a.c1, b.c1, &C->mq);
    uint64_t c0 = mod_add(a0b0, mulmod(C->delta, a1b1, &C->mq), C->q);
    uint64_t c1 = mod_add(mulmod(a.c0, b.c1, &C->mq), mulmod(a.c1, b.c0, &C->mq), C->q);
    return (Fq2){ c0, c1 };
}

static inline Fq2 fq2_sq(Fq2 a, const CurveCtx *C) {
    uint64_t a02 = mulmod(a.c0, a.c0, &C->mq);
    uint64_t a12 = mulmod(a.c1, a.c1, &C->mq);
    uint64_t c0 = mod_add(a02, mulmod(C->delta, a12, &C->mq), C->q);
    uint64_t t = mulmod(a.c0, a.c1, &C->mq);
    uint64_t c1 = mod_add(t, t, C->q);
    return (Fq2){ c0, c1 };
}

static inline Fq2 fq2_scale(uint64_t s, Fq2 a, const CurveCtx *C) {
    return (Fq2){ mulmod(s, a.c0, &C->mq), mulmod(s, a.c1, &C->mq) };
}

static inline Fq2 fq2_inv(Fq2 a, const CurveCtx *C) {
    uint64_t a02 = mulmod(a.c0, a.c0, &C->mq);
    uint64_t a12 = mulmod(a.c1, a.c1, &C->mq);
    uint64_t norm = mod_sub(a02, mulmod(C->delta, a12, &C->mq), C->q);
    uint64_t inv_n = invmod(norm, C->q);
    return (Fq2){ mulmod(a.c0, inv_n, &C->mq), mulmod(mod_neg(a.c1, C->q), inv_n, &C->mq) };
}

static Fq2 fq2_pow(Fq2 a, uint64_t e, const CurveCtx *C) {
    Fq2 res = {1, 0};
    Fq2 b = a;
    while (e > 0) {
        if (e & 1ULL) res = fq2_mul(res, b, C);
        e >>= 1;
        if (e > 0) b = fq2_sq(b, C);
    }
    return res;
}

static bool fq2_sqrt(Fq2 z, const CurveCtx *C, Fq2 *out) {
    if (fq2_is_zero(z)) { *out = (Fq2){0, 0}; return true; }
    if (z.c1 == 0) {
        uint64_t s0;
        if (sqrt_mod_p(z.c0, &C->mq, &s0)) { *out = (Fq2){s0, 0}; return true; }
        uint64_t s1;
        uint64_t t = mulmod(z.c0, invmod(C->delta, C->q), &C->mq);
        if (sqrt_mod_p(t, &C->mq, &s1)) { *out = (Fq2){0, s1}; return true; }
        return false;
    }
    uint64_t z02 = mulmod(z.c0, z.c0, &C->mq);
    uint64_t z12 = mulmod(z.c1, z.c1, &C->mq);
    uint64_t norm = mod_sub(z02, mulmod(C->delta, z12, &C->mq), C->q);
    uint64_t sn;
    if (!sqrt_mod_p(norm, &C->mq, &sn)) return false;
    for (int sgn = 0; sgn < 2; ++sgn) {
        uint64_t sum = (sgn == 0) ? mod_add(z.c0, sn, C->q) : mod_sub(z.c0, sn, C->q);
        uint64_t u_sq = mulmod(sum, C->inv2, &C->mq);
        uint64_t u_v;
        if (sqrt_mod_p(u_sq, &C->mq, &u_v) && u_v != 0) {
            uint64_t v_v = mulmod(z.c1, invmod(mod_add(u_v, u_v, C->q), C->q), &C->mq);
            Fq2 cand = {u_v, v_v};
            if (fq2_eq(fq2_sq(cand, C), z)) {
                if (cand.c0 > C->q - cand.c0 || (cand.c0 == 0 && cand.c1 > C->q - cand.c1)) {
                    cand = fq2_neg(cand, C);
                }
                *out = cand;
                return true;
            }
        }
    }
    return false;
}

static bool fq2_cbrt_any(Fq2 z, const CurveCtx *C, Rng64 *rng, Fq2 *out) {
    if (fq2_is_zero(z)) { *out = (Fq2){0, 0}; return true; }
    uint64_t n_ord = C->q * C->q - 1ULL;
    uint64_t m = n_ord / 3ULL;
    if (!fq2_eq(fq2_pow(z, m, C), (Fq2){1, 0})) return false;
    if (m % 3ULL != 0) {
        uint64_t e = ((m + 1ULL) % 3ULL == 0) ? ((m + 1ULL) / 3ULL) : ((2ULL * m + 1ULL) / 3ULL);
        Fq2 rt = fq2_pow(z, e, C);
        if (fq2_eq(fq2_mul(fq2_sq(rt, C), rt, C), z)) { *out = rt; return true; }
    }
    uint64_t t = n_ord;
    int s = 0;
    while (t % 3ULL == 0) { t /= 3ULL; s++; }
    Fq2 w;
    for (;;) {
        w.c0 = rng_range(rng, C->q);
        w.c1 = rng_range(rng, C->q);
        if (!fq2_is_zero(w) && !fq2_eq(fq2_pow(w, m, C), (Fq2){1, 0})) break;
    }
    Fq2 c = fq2_pow(w, t, C);
    uint64_t e = (t % 3ULL == 1ULL) ? ((2ULL * t + 1ULL) / 3ULL) : ((t + 1ULL) / 3ULL);
    Fq2 x_cur = fq2_pow(z, e, C);
    Fq2 h = fq2_mul(fq2_mul(fq2_sq(x_cur, C), x_cur, C), fq2_inv(z, C), C);
    uint64_t p3_sm1 = 1;
    for (int k = 0; k < s - 1; ++k) p3_sm1 *= 3ULL;
    Fq2 z_root = fq2_pow(c, p3_sm1, C);
    Fq2 c_cur = c;
    int m_cur = s;
    while (!fq2_eq(h, (Fq2){1, 0})) {
        int i = 1;
        Fq2 hi = fq2_mul(fq2_sq(h, C), h, C);
        while (!fq2_eq(hi, (Fq2){1, 0})) {
            hi = fq2_mul(fq2_sq(hi, C), hi, C);
            i++;
        }
        uint64_t p3_im1 = 1;
        for (int k = 0; k < i - 1; ++k) p3_im1 *= 3ULL;
        Fq2 h_top = fq2_pow(h, p3_im1, C);
        uint64_t p3_diff = 1;
        for (int k = 0; k < m_cur - i - 1; ++k) p3_diff *= 3ULL;
        Fq2 b = fq2_pow(c_cur, p3_diff, C);
        Fq2 b3 = fq2_mul(fq2_sq(b, C), b, C);
        if (fq2_eq(h_top, z_root)) {
            x_cur = fq2_mul(x_cur, fq2_inv(b, C), C);
            h = fq2_mul(h, fq2_inv(b3, C), C);
        } else {
            x_cur = fq2_mul(x_cur, b, C);
            h = fq2_mul(h, b3, C);
        }
        c_cur = b3;
        m_cur = i;
    }
    *out = x_cur;
    return true;
}

typedef struct {
    Fq2 x;
    Fq2 y;
    bool inf;
} Pt;

static inline Pt pt_inf(void) { return (Pt){{0, 0}, {0, 0}, true}; }

static inline bool pt_eq(Pt a, Pt b) {
    if (a.inf && b.inf) return true;
    if (a.inf || b.inf) return false;
    return fq2_eq(a.x, b.x) && fq2_eq(a.y, b.y);
}

static inline Pt pt_neg(Pt P, const CurveCtx *C) {
    if (P.inf) return P;
    return (Pt){ P.x, fq2_neg(P.y, C), false };
}

static bool pt_on_curve(Pt P, const CurveCtx *C) {
    if (P.inf) return true;
    Fq2 lhs = fq2_sq(P.y, C);
    Fq2 rhs = fq2_add(fq2_mul(fq2_sq(P.x, C), P.x, C), C->Bp, C);
    return fq2_eq(lhs, rhs);
}

static Pt pt_add(Pt P, Pt Q, const CurveCtx *C) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    Fq2 num, den;
    if (fq2_eq(P.x, Q.x)) {
        if (fq2_is_zero(fq2_add(P.y, Q.y, C))) return pt_inf();
        num = fq2_scale(3ULL % C->q, fq2_sq(P.x, C), C);
        den = fq2_add(P.y, P.y, C);
    } else {
        num = fq2_sub(Q.y, P.y, C);
        den = fq2_sub(Q.x, P.x, C);
    }
    Fq2 lam = fq2_mul(num, fq2_inv(den, C), C);
    Fq2 x3 = fq2_sub(fq2_sub(fq2_sq(lam, C), P.x, C), Q.x, C);
    Fq2 y3 = fq2_sub(fq2_mul(lam, fq2_sub(P.x, x3, C), C), P.y, C);
    return (Pt){ x3, y3, false };
}

static Pt pt_mul(uint64_t k, Pt P, const CurveCtx *C) {
    Pt res = pt_inf();
    Pt addend = P;
    while (k > 0) {
        if (k & 1ULL) res = pt_add(res, addend, C);
        k >>= 1;
        if (k > 0) addend = pt_add(addend, addend, C);
    }
    return res;
}

static Pt pt_random(const CurveCtx *C, Rng64 *rng) {
    for (;;) {
        Fq2 x = { rng_range(rng, C->q), rng_range(rng, C->q) };
        Fq2 rhs = fq2_add(fq2_mul(fq2_sq(x, C), x, C), C->Bp, C);
        Fq2 y;
        if (fq2_sqrt(rhs, C, &y) && !fq2_is_zero(y)) {
            if (rng_next(rng) & 1ULL) y = fq2_neg(y, C);
            return (Pt){ x, y, false };
        }
    }
}

/* ============================================================================
 * 3. Stack-Tabanlı Hızlı Bézout + Newton + Cantor-Zassenhaus Çözücüsü (F_q)
 * ============================================================================ */
#define MAX_PDEG 12

typedef struct {
    int deg;
    uint64_t c[MAX_PDEG + 1];
} Poly1;

static inline void poly1_trim(Poly1 *p) {
    while (p->deg >= 0 && p->c[p->deg] == 0) p->deg--;
}

static Poly1 poly1_mod(Poly1 a, const Poly1 *b, const ModCtx *mq) {
    poly1_trim(&a);
    if (b->deg < 0) return a;
    uint64_t inv_lb = invmod(b->c[b->deg], mq->m);
    while (a.deg >= b->deg) {
        int sh = a.deg - b->deg;
        uint64_t fac = mulmod(a.c[a.deg], inv_lb, mq);
        for (int i = 0; i <= b->deg; ++i) {
            a.c[sh + i] = mod_sub(a.c[sh + i], mulmod(fac, b->c[i], mq), mq->m);
        }
        poly1_trim(&a);
    }
    return a;
}

static Poly1 poly1_mulmod(const Poly1 *a, const Poly1 *b, const Poly1 *mod_p, const ModCtx *mq) {
    Poly1 res;
    res.deg = -1;
    if (a->deg < 0 || b->deg < 0) return res;
    uint64_t tmp[2 * MAX_PDEG + 2];
    int d_res = a->deg + b->deg;
    memset(tmp, 0, (size_t)(d_res + 1) * sizeof(uint64_t));
    for (int i = 0; i <= a->deg; ++i) {
        if (!a->c[i]) continue;
        for (int j = 0; j <= b->deg; ++j) {
            if (!b->c[j]) continue;
            tmp[i + j] = mod_add(tmp[i + j], mulmod(a->c[i], b->c[j], mq), mq->m);
        }
    }
    uint64_t inv_lb = invmod(mod_p->c[mod_p->deg], mq->m);
    while (d_res >= mod_p->deg) {
        if (tmp[d_res]) {
            int sh = d_res - mod_p->deg;
            uint64_t fac = mulmod(tmp[d_res], inv_lb, mq);
            for (int i = 0; i <= mod_p->deg; ++i) {
                tmp[sh + i] = mod_sub(tmp[sh + i], mulmod(fac, mod_p->c[i], mq), mq->m);
            }
        }
        d_res--;
    }
    while (d_res >= 0 && tmp[d_res] == 0) d_res--;
    res.deg = d_res;
    for (int i = 0; i <= d_res; ++i) res.c[i] = tmp[i];
    return res;
}

static Poly1 poly1_powmod(Poly1 base, uint64_t e, const Poly1 *mod_p, const ModCtx *mq) {
    Poly1 res;
    res.deg = 0; res.c[0] = 1;
    Poly1 b = poly1_mod(base, mod_p, mq);
    while (e > 0) {
        if (e & 1ULL) res = poly1_mulmod(&res, &b, mod_p, mq);
        e >>= 1;
        if (e > 0) b = poly1_mulmod(&b, &b, mod_p, mq);
    }
    return res;
}

static Poly1 poly1_gcd(Poly1 a, Poly1 b, const ModCtx *mq) {
    poly1_trim(&a);
    poly1_trim(&b);
    while (b.deg >= 0) {
        Poly1 rem = poly1_mod(a, &b, mq);
        a = b;
        b = rem;
    }
    if (a.deg >= 0) {
        uint64_t inv_l = invmod(a.c[a.deg], mq->m);
        for (int i = 0; i <= a.deg; ++i) a.c[i] = mulmod(a.c[i], inv_l, mq);
    }
    return a;
}

static int poly1_roots_fq(Poly1 p, const ModCtx *mq, Rng64 *rng, uint64_t roots_out[MAX_PDEG]) {
    poly1_trim(&p);
    if (p.deg <= 0) return 0;
    if (p.deg == 1) {
        roots_out[0] = mulmod(mod_neg(p.c[0], mq->m), invmod(p.c[1], mq->m), mq);
        return 1;
    }
    Poly1 x_poly;
    x_poly.deg = 1; x_poly.c[0] = 0; x_poly.c[1] = 1;
    Poly1 xq = poly1_powmod(x_poly, mq->m, &p, mq);
    if (xq.deg < 1) {
        if (xq.deg < 0) xq.c[0] = 0;
        xq.c[1] = 0;
        xq.deg = 1;
    }
    xq.c[1] = mod_sub(xq.c[1], 1ULL, mq->m);
    poly1_trim(&xq);
    Poly1 g = poly1_gcd(p, xq, mq);
    if (g.deg <= 0) return 0;

    Poly1 stack[16];
    int sp = 0;
    stack[sp++] = g;
    int n_roots = 0;
    uint64_t half_q = (mq->m - 1ULL) >> 1;

    while (sp > 0) {
        Poly1 h = stack[--sp];
        if (h.deg <= 0) continue;
        if (h.deg == 1) {
            roots_out[n_roots++] = mulmod(mod_neg(h.c[0], mq->m), invmod(h.c[1], mq->m), mq);
            continue;
        }
        if (h.deg == 2) {
            uint64_t inv_a = invmod(h.c[2], mq->m);
            uint64_t b = mulmod(h.c[1], inv_a, mq);
            uint64_t c = mulmod(h.c[0], inv_a, mq);
            uint64_t disc = mod_sub(mulmod(b, b, mq), mulmod(4ULL % mq->m, c, mq), mq->m);
            uint64_t sd;
            if (sqrt_mod_p(disc, mq, &sd)) {
                uint64_t inv2 = (mq->m + 1ULL) >> 1;
                uint64_t r1 = mulmod(mod_sub(sd, b, mq->m), inv2, mq);
                uint64_t r2 = mulmod(mod_sub(mod_neg(sd, mq->m), b, mq->m), inv2, mq);
                roots_out[n_roots++] = r1;
                if (r2 != r1) roots_out[n_roots++] = r2;
            }
            continue;
        }
        for (;;) {
            Poly1 lin;
            lin.deg = 1; lin.c[0] = rng_range(rng, mq->m); lin.c[1] = 1;
            Poly1 pw = poly1_powmod(lin, half_q, &h, mq);
            if (pw.deg < 0) {
                pw.deg = 0; pw.c[0] = mq->m - 1ULL;
            } else {
                pw.c[0] = mod_sub(pw.c[0], 1ULL, mq->m);
                poly1_trim(&pw);
            }
            Poly1 d1 = poly1_gcd(h, pw, mq);
            if (d1.deg > 0 && d1.deg < h.deg) {
                Poly1 rem = h;
                Poly1 quot;
                quot.deg = h.deg - d1.deg;
                memset(quot.c, 0, sizeof(quot.c));
                uint64_t inv_ld = invmod(d1.c[d1.deg], mq->m);
                while (rem.deg >= d1.deg) {
                    int sh = rem.deg - d1.deg;
                    uint64_t fac = mulmod(rem.c[rem.deg], inv_ld, mq);
                    quot.c[sh] = fac;
                    for (int i = 0; i <= d1.deg; ++i) {
                        rem.c[sh + i] = mod_sub(rem.c[sh + i], mulmod(fac, d1.c[i], mq), mq->m);
                    }
                    poly1_trim(&rem);
                }
                poly1_trim(&quot);
                stack[sp++] = d1;
                stack[sp++] = quot;
                break;
            }
        }
    }
    return n_roots;
}

static Poly1 newton_interp_0_to_D(const uint64_t *vals, int D, const uint64_t *inv_ints, const ModCtx *mq) {
    uint64_t dd[MAX_PDEG + 1] = {0};
    for (int i = 0; i <= D; ++i) dd[i] = vals[i];
    for (int step = 1; step <= D; ++step) {
        uint64_t inv_s = inv_ints[step];
        for (int i = D; i >= step; --i) {
            dd[i] = mulmod(mod_sub(dd[i], dd[i - 1], mq->m), inv_s, mq);
        }
    }
    uint64_t coeffs[MAX_PDEG + 1];
    int len = 1;
    coeffs[0] = dd[D];
    for (int k = D - 1; k >= 0; --k) {
        uint64_t nc[MAX_PDEG + 1];
        memset(nc, 0, (size_t)(len + 1) * sizeof(uint64_t));
        uint64_t km = (uint64_t)k % mq->m;
        for (int i = 0; i < len; ++i) {
            nc[i + 1] = mod_add(nc[i + 1], coeffs[i], mq->m);
            nc[i] = mod_sub(nc[i], mulmod(km, coeffs[i], mq), mq->m);
        }
        nc[0] = mod_add(nc[0], dd[k], mq->m);
        len++;
        memcpy(coeffs, nc, (size_t)len * sizeof(uint64_t));
    }
    Poly1 res;
    res.deg = len - 1;
    for (int i = 0; i < len; ++i) res.c[i] = coeffs[i];
    poly1_trim(&res);
    return res;
}

typedef struct {
    uint64_t r1;
    uint64_t r2;
} Sol2;

static int solve_bivar_bezout_fq(
    const uint64_t A[4][4],
    const uint64_t B[4][4],
    int d_max,
    const uint64_t *inv_ints,
    const ModCtx *mq,
    Rng64 *rng,
    Sol2 sols_out[24]
) {
    int eff_d = 0;
    for (int j = d_max; j >= 1; --j) {
        bool nz = false;
        for (int i = 0; i <= d_max - j; ++i) {
            if (A[j][i] != 0 || B[j][i] != 0) { nz = true; break; }
        }
        if (nz) { eff_d = j; break; }
    }
    if (eff_d == 0) {
        Poly1 pa, pb;
        pa.deg = d_max; pb.deg = d_max;
        for (int i = 0; i <= d_max; ++i) { pa.c[i] = A[0][i]; pb.c[i] = B[0][i]; }
        Poly1 g0 = poly1_gcd(pa, pb, mq);
        uint64_t rts[MAX_PDEG];
        int nr = poly1_roots_fq(g0, mq, rng, rts);
        for (int i = 0; i < nr; ++i) sols_out[i] = (Sol2){ rts[i], 0 };
        return nr;
    }

    int D = eff_d * d_max;
    uint64_t vals[MAX_PDEG + 1];
    uint64_t q = mq->m;

    for (int x = 0; x <= D; ++x) {
        uint64_t xv = (uint64_t)x;
        uint64_t av[4] = {0, 0, 0, 0};
        uint64_t bv[4] = {0, 0, 0, 0};
        for (int j = 0; j <= eff_d; ++j) {
            int max_i = d_max - j;
            uint64_t acc_a = 0, acc_b = 0;
            for (int i = max_i; i >= 0; --i) {
                acc_a = mod_add(mulmod(acc_a, xv, mq), A[j][i], q);
                acc_b = mod_add(mulmod(acc_b, xv, mq), B[j][i], q);
            }
            av[j] = acc_a;
            bv[j] = acc_b;
        }
        uint64_t bm[3][3];
        for (int i = 0; i < eff_d; ++i) {
            for (int j = i; j < eff_d; ++j) {
                int lo_k = i + j + 1 - eff_d;
                if (lo_k < 0) lo_k = 0;
                uint64_t acc = 0;
                for (int k = lo_k; k <= i; ++k) {
                    int m_idx = i + j + 1 - k;
                    uint64_t term = mod_sub(mulmod(av[m_idx], bv[k], mq), mulmod(bv[m_idx], av[k], mq), q);
                    acc = mod_add(acc, term, q);
                }
                bm[i][j] = acc;
                bm[j][i] = acc;
            }
        }
        uint64_t det = 0;
        if (eff_d == 1) {
            det = bm[0][0];
        } else if (eff_d == 2) {
            det = mod_sub(mulmod(bm[0][0], bm[1][1], mq), mulmod(bm[0][1], bm[1][0], mq), q);
        } else {
            uint64_t c0 = mod_sub(mulmod(bm[1][1], bm[2][2], mq), mulmod(bm[1][2], bm[2][1], mq), q);
            uint64_t c1 = mod_sub(mulmod(bm[1][0], bm[2][2], mq), mulmod(bm[1][2], bm[2][0], mq), q);
            uint64_t c2 = mod_sub(mulmod(bm[1][0], bm[2][1], mq), mulmod(bm[1][1], bm[2][0], mq), q);
            uint64_t t0 = mulmod(bm[0][0], c0, mq);
            uint64_t t1 = mulmod(bm[0][1], c1, mq);
            uint64_t t2 = mulmod(bm[0][2], c2, mq);
            det = mod_add(mod_sub(t0, t1, q), t2, q);
        }
        vals[x] = det;
    }

    Poly1 res_poly = newton_interp_0_to_D(vals, D, inv_ints, mq);
    if (res_poly.deg <= 0) return 0;

    uint64_t s1_rts[MAX_PDEG];
    int n_s1 = poly1_roots_fq(res_poly, mq, rng, s1_rts);
    int n_sol = 0;
    for (int idx = 0; idx < n_s1; ++idx) {
        uint64_t r1 = s1_rts[idx];
        Poly1 u0, u1;
        u0.deg = eff_d; u1.deg = eff_d;
        for (int j = 0; j <= eff_d; ++j) {
            int max_i = d_max - j;
            uint64_t a0 = 0, a1 = 0;
            for (int i = max_i; i >= 0; --i) {
                a0 = mod_add(mulmod(a0, r1, mq), A[j][i], q);
                a1 = mod_add(mulmod(a1, r1, mq), B[j][i], q);
            }
            u0.c[j] = a0;
            u1.c[j] = a1;
        }
        Poly1 g2 = poly1_gcd(u0, u1, mq);
        uint64_t s2_rts[MAX_PDEG];
        int n_s2 = poly1_roots_fq(g2, mq, rng, s2_rts);
        for (int j = 0; j < n_s2 && n_sol < 24; ++j) {
            sols_out[n_sol++] = (Sol2){ r1, s2_rts[j] };
        }
    }
    return n_sol;
}

/* ============================================================================
 * 4. Weil Şablon Değerlendiricileri (S_3 ve Y_3) ve Radikalsiz Apsis Kurtarımı
 * ============================================================================ */
static void eval_sym_s3_weil(Fq2 xR, const CurveCtx *C, uint64_t A[4][4], uint64_t B[4][4]) {
    memset(A, 0, 16 * sizeof(uint64_t));
    memset(B, 0, 16 * sizeof(uint64_t));
    Fq2 xR2 = fq2_sq(xR, C);
    Fq2 m4xR2 = fq2_scale(C->q - (4ULL % C->q), xR2, C);
    Fq2 m2xR = fq2_scale(C->q - (2ULL % C->q), xR, C);
    Fq2 m4Bp = fq2_scale(C->q - (4ULL % C->q), C->Bp, C);
    Fq2 m4BpxR = fq2_mul(m4Bp, xR, C);

    A[0][0] = m4BpxR.c0; B[0][0] = m4BpxR.c1;
    A[0][1] = m4Bp.c0;   B[0][1] = m4Bp.c1;
    A[0][2] = xR2.c0;    B[0][2] = xR2.c1;
    A[1][0] = m4xR2.c0;  B[1][0] = m4xR2.c1;
    A[1][1] = m2xR.c0;   B[1][1] = m2xR.c1;
    A[2][0] = 1;         B[2][0] = 0;
}

static void eval_sym_y3_weil(Fq2 yR, const CurveCtx *C, uint64_t A[4][4], uint64_t B[4][4]) {
    Fq2 y3 = fq2_neg(yR, C);
    Fq2 y3_2 = fq2_sq(y3, C);
    Fq2 y3_3 = fq2_mul(y3_2, y3, C);
    Fq2 Bp = C->Bp;
    Fq2 Bp2 = fq2_sq(Bp, C);
    Fq2 n18B = fq2_scale(18ULL % C->q, Bp, C);
    Fq2 n81B2 = fq2_scale(81ULL % C->q, Bp2, C);
    Fq2 m27 = { C->q - (27ULL % C->q), 0 };

    Fq2 M[4][4];
    memset(M, 0, sizeof(M));

    M[0][3] = y3_3;
    M[1][2] = fq2_scale(3ULL % C->q, y3_2, C);
    M[2][1] = fq2_scale(3ULL % C->q, y3, C);
    M[3][0] = (Fq2){1, 0};

    M[0][2] = fq2_mul(n18B, y3_2, C);
    M[1][1] = fq2_mul(n18B, fq2_scale(2ULL % C->q, y3, C), C);
    M[2][0] = n18B;

    M[0][1] = fq2_mul(n81B2, y3, C);
    M[1][0] = n81B2;

    Fq2 c00 = fq2_mul(Bp, y3, C);
    Fq2 c10 = Bp;
    Fq2 c01 = y3;

    M[0][0] = fq2_add(M[0][0], fq2_mul(m27, fq2_sq(c00, C), C), C);
    M[0][1] = fq2_add(M[0][1], fq2_mul(m27, fq2_scale(2ULL % C->q, fq2_mul(c00, c10, C), C), C), C);
    M[1][0] = fq2_add(M[1][0], fq2_mul(m27, fq2_scale(2ULL % C->q, fq2_mul(c00, c01, C), C), C), C);
    M[0][2] = fq2_add(M[0][2], fq2_mul(m27, fq2_sq(c10, C), C), C);
    M[1][1] = fq2_add(M[1][1], fq2_mul(m27, fq2_scale(2ULL % C->q, fq2_mul(c10, c01, C), C), C), C);
    M[2][0] = fq2_add(M[2][0], fq2_mul(m27, fq2_sq(c01, C), C), C);

    for (int e2 = 0; e2 <= 3; ++e2) {
        for (int e1 = 0; e1 <= 3; ++e1) {
            A[e2][e1] = M[e2][e1].c0;
            B[e2][e1] = M[e2][e1].c1;
        }
    }
}

static bool recover_x_radical_free(Fq2 y1, Fq2 y2, Fq2 xR, Fq2 yR, const CurveCtx *C, Fq2 *x1_out, Fq2 *x2_out) {
    Fq2 y3 = fq2_neg(yR, C);
    Fq2 y12 = fq2_add(y1, y2, C);
    Fq2 e1 = fq2_add(y12, y3, C);
    Fq2 e2 = fq2_add(fq2_mul(y1, y2, C), fq2_mul(y3, y12, C), C);
    Fq2 e3 = fq2_mul(fq2_mul(y1, y2, C), y3, C);
    Fq2 denom = fq2_add(e2, fq2_scale(9ULL % C->q, C->Bp, C), C);
    if (fq2_is_zero(denom)) return false;
    Fq2 num = fq2_scale(C->q - (3ULL % C->q), fq2_add(e3, fq2_mul(C->Bp, e1, C), C), C);
    Fq2 v = fq2_mul(num, fq2_inv(denom, C), C);
    Fq2 y3pv = fq2_add(y3, v, C);
    if (fq2_is_zero(y3pv)) return false;
    Fq2 a = fq2_mul(xR, fq2_inv(y3pv, C), C);
    *x1_out = fq2_mul(a, fq2_add(y1, v, C), C);
    *x2_out = fq2_mul(a, fq2_add(y2, v, C), C);
    return true;
}

/* ============================================================================
 * 5. Açık-Adreslemeli Hash Tablosu (seen_R_x) ve Seyrek Satır Listesi
 * ============================================================================ */
typedef struct {
    uint64_t *keys;
    uint32_t cap;
    uint32_t count;
} HashSet64;

static HashSet64 hs_init(uint32_t init_cap) {
    uint32_t cap = 64;
    while (cap < init_cap) cap <<= 1;
    HashSet64 hs;
    hs.cap = cap;
    hs.count = 0;
    hs.keys = (uint64_t *)calloc(cap, sizeof(uint64_t));
    return hs;
}

static void hs_free(HashSet64 *hs) { free(hs->keys); hs->keys = NULL; }

static inline uint64_t pack_xR(Fq2 xR) {
    uint64_t k = ((xR.c0 + 1ULL) << 32) | (xR.c1 + 1ULL);
    return k ? k : 1ULL;
}

static inline uint64_t hash64(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static void hs_grow(HashSet64 *hs) {
    uint32_t new_cap = hs->cap << 1;
    uint64_t *nk = (uint64_t *)calloc(new_cap, sizeof(uint64_t));
    uint32_t mask = new_cap - 1;
    for (uint32_t i = 0; i < hs->cap; ++i) {
        uint64_t k = hs->keys[i];
        if (k) {
            uint32_t pos = (uint32_t)(hash64(k) & mask);
            while (nk[pos]) pos = (pos + 1) & mask;
            nk[pos] = k;
        }
    }
    free(hs->keys);
    hs->keys = nk;
    hs->cap = new_cap;
}

static bool hs_insert(HashSet64 *hs, uint64_t key) {
    if ((hs->count + 1) * 10 >= hs->cap * 7) hs_grow(hs);
    uint32_t mask = hs->cap - 1;
    uint32_t pos = (uint32_t)(hash64(key) & mask);
    while (hs->keys[pos]) {
        if (hs->keys[pos] == key) return false;
        pos = (pos + 1) & mask;
    }
    hs->keys[pos] = key;
    hs->count++;
    return true;
}

typedef struct {
    uint32_t c[3];
    uint32_t v[3];
    uint32_t rhs;
    uint8_t len;
} SparseRow;

typedef struct {
    SparseRow *rows;
    uint32_t n_rows;
    uint32_t cap;
} RowList;

static void rl_init(RowList *rl, uint32_t cap) {
    rl->rows = (SparseRow *)malloc(cap * sizeof(SparseRow));
    rl->n_rows = 0;
    rl->cap = cap;
}

static void rl_push(RowList *rl, uint32_t c1, uint64_t v1, uint32_t c2, uint64_t v2,
                    uint32_t target_col, uint64_t vt, uint64_t rhs, uint64_t r) {
    if (rl->n_rows == rl->cap) {
        rl->cap = rl->cap * 2;
        rl->rows = (SparseRow *)realloc(rl->rows, rl->cap * sizeof(SparseRow));
    }
    SparseRow sr;
    sr.rhs = (uint32_t)(rhs % r);
    sr.len = 0;
    uint32_t cs[3] = {c1, c2, target_col};
    uint64_t vs[3] = {v1 % r, v2 % r, vt % r};
    for (int i = 0; i < 3; ++i) {
        if (vs[i] == 0) continue;
        bool merged = false;
        for (int j = 0; j < sr.len; ++j) {
            if (sr.c[j] == cs[i]) {
                uint64_t s = mod_add(sr.v[j], vs[i], r);
                if (s == 0) {
                    sr.c[j] = sr.c[sr.len - 1];
                    sr.v[j] = sr.v[sr.len - 1];
                    sr.len--;
                } else {
                    sr.v[j] = (uint32_t)s;
                }
                merged = true;
                break;
            }
        }
        if (!merged) {
            sr.c[sr.len] = cs[i];
            sr.v[sr.len] = (uint32_t)vs[i];
            sr.len++;
        }
    }
    if (sr.len > 0) {
        rl->rows[rl->n_rows++] = sr;
    }
}

/* ============================================================================
 * 6. 1-Prime 62-bit & 2-Prime 55/57-bit Montgomery NTT + Garner CRT
 * ============================================================================ */
#define NTT_P62 4179340454199820289ULL /* 29 * 2^57 + 1 (62 bit), g=3 (tek-asal hızlı yol!) */
#define NTT_P1  31525197391593473ULL   /* 7 * 2^52 + 1 (55 bit), g=3 */
#define NTT_P2  112589990684262401ULL  /* 25 * 2^52 + 1 (57 bit), g=3 */
#define NTT_INV_P1_P2 81314993271967291ULL

typedef struct {
    uint64_t mod;
    uint64_t g;
    uint64_t n_inv; /* -mod^{-1} mod 2^64 */
    uint64_t r2;    /* 2^128 mod mod */
    uint64_t one;   /* 2^64 mod mod */
    uint64_t fwd_w[24]; /* len = 2^s için wlen (Montgomery) */
    uint64_t inv_w[24]; /* len = 2^s için wlen^{-1} (Montgomery) */
    uint64_t inv_n[24]; /* (2^s)^{-1} (Montgomery) */
} MontCtx;

static inline uint64_t mont_reduce(u128 x, const MontCtx *mc) {
    uint64_t q = (uint64_t)x * mc->n_inv;
    uint64_t t = (uint64_t)((x + (u128)q * mc->mod) >> 64);
    return (t >= mc->mod) ? (t - mc->mod) : t;
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, const MontCtx *mc) {
    return mont_reduce((u128)a * b, mc);
}

static inline uint64_t mont_to(uint64_t a, const MontCtx *mc) {
    return mont_mul(a, mc->r2, mc);
}

static inline uint64_t mont_from(uint64_t a, const MontCtx *mc) {
    return mont_reduce((u128)a, mc);
}

static uint64_t mont_pow(uint64_t a_m, uint64_t e, const MontCtx *mc) {
    uint64_t res = mc->one;
    uint64_t b = a_m;
    while (e > 0) {
        if (e & 1ULL) res = mont_mul(res, b, mc);
        e >>= 1;
        if (e > 0) b = mont_mul(b, b, mc);
    }
    return res;
}

static MontCtx mont_init(uint64_t mod, uint64_t g) {
    MontCtx mc;
    memset(&mc, 0, sizeof(mc));
    mc.mod = mod;
    mc.g = g;
    uint64_t inv = 1;
    for (int i = 0; i < 6; ++i) inv *= (2ULL - mod * inv);
    mc.n_inv = (uint64_t)(0ULL - inv);
    u128 r1 = ((u128)1 << 64) % mod;
    mc.one = (uint64_t)r1;
    mc.r2 = (uint64_t)((r1 * r1) % mod);
    uint64_t g_m = mont_to(g, &mc);
    for (int s = 1; s < 24; ++s) {
        uint64_t len = 1ULL << s;
        uint64_t e = (mod - 1ULL) / len;
        mc.fwd_w[s] = mont_pow(g_m, e, &mc);
        mc.inv_w[s] = mont_pow(g_m, mod - 1ULL - e, &mc);
        mc.inv_n[s] = mont_pow(mont_to(len, &mc), mod - 2ULL, &mc);
    }
    return mc;
}

static MontCtx G_MONT62, G_MONT1, G_MONT2;
static bool G_NTT_INIT = false;

static void init_ntt_globals(void) {
    if (!G_NTT_INIT) {
        G_MONT62 = mont_init(NTT_P62, 3ULL);
        G_MONT1  = mont_init(NTT_P1, 3ULL);
        G_MONT2  = mont_init(NTT_P2, 3ULL);
        G_NTT_INIT = true;
    }
}

static void ntt_transform(uint64_t *a, size_t n, bool invert, const MontCtx *mc) {
    for (size_t i = 1, j = 0; i < n; ++i) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            uint64_t tmp = a[i]; a[i] = a[j]; a[j] = tmp;
        }
    }
    uint64_t mod = mc->mod;
    int s = 1;
    for (size_t len = 2; len <= n; len <<= 1, ++s) {
        uint64_t wlen = invert ? mc->inv_w[s] : mc->fwd_w[s];
        size_t half = len >> 1;
        for (size_t i = 0; i < n; i += len) {
            uint64_t w = mc->one;
            uint64_t *ap = a + i;
            for (size_t j = 0; j < half; ++j) {
                uint64_t u = ap[j];
                uint64_t v = mont_mul(ap[j + half], w, mc);
                uint64_t sum = u + v;
                if (sum >= mod) sum -= mod;
                uint64_t dif = (u >= v) ? (u - v) : (u + mod - v);
                ap[j] = sum;
                ap[j + half] = dif;
                w = mont_mul(w, wlen, mc);
            }
        }
    }
    if (invert) {
        int log_n = 0;
        for (size_t t = n; t > 1; t >>= 1) log_n++;
        uint64_t inv_n = mc->inv_n[log_n];
        for (size_t i = 0; i < n; ++i) a[i] = mont_mul(a[i], inv_n, mc);
    }
}

static inline uint32_t crt_garner_mod_r(uint64_t x1, uint64_t x2, const ModCtx *mr) {
    /* x = x1 + P1 * (((x2 - x1) mod P2) * INV_P1_P2 mod P2) */
    uint64_t x1_m2 = (x1 >= NTT_P2) ? (x1 - NTT_P2) : x1;
    uint64_t diff = (x2 >= x1_m2) ? (x2 - x1_m2) : (x2 + NTT_P2 - x1_m2);
    uint64_t k = (uint64_t)(((u128)diff * NTT_INV_P1_P2) % NTT_P2);
    uint64_t p1_mod_r = mod_reduce_u64(NTT_P1, mr);
    uint64_t k_mod_r = mod_reduce_u64(k, mr);
    uint64_t x1_mod_r = mod_reduce_u64(x1, mr);
    return (uint32_t)mod_add(x1_mod_r, mulmod(p1_mod_r, k_mod_r, mr), mr->m);
}

/* ============================================================================
 * 7. Giorgi-Jeannerod-Villard PM-Basis (Block-Wiedemann lingen, B = 1, 2, 4, 8)
 *    Polinom Matrisi: P[r_idx][c_idx][deg], düz bellek: ((r_idx*cols + c_idx)*stride + deg)
 * ============================================================================ */
typedef struct {
    int rows;
    int cols;
    int len; /* maksimum katsayı sayısı (derece <= len - 1) */
    uint32_t *data;
} PolyMat;

static PolyMat pm_alloc(int rows, int cols, int len) {
    PolyMat M;
    M.rows = rows; M.cols = cols; M.len = len;
    M.data = (uint32_t *)calloc((size_t)rows * (size_t)cols * (size_t)len, sizeof(uint32_t));
    return M;
}

static void pm_free(PolyMat *M) { free(M->data); M->data = NULL; }

static inline uint32_t *pm_entry(const PolyMat *M, int r_i, int c_i) {
    return M->data + ((size_t)(r_i * M->cols + c_i) * (size_t)M->len);
}

/* Paralel NTT Polinom Matrisi Çarpımı (1-Prime 62-bit hızlı yol + 2-Prime CRT yedekli!) */
typedef struct {
    int tid;
    int n_threads;
    int R, K_dim, C;
    size_t n_fft;
    bool single_prime;
    const PolyMat *A;
    const PolyMat *B;
    PolyMat *Out;
    int lo_deg;
    int out_len;
    uint64_t *A1, *A2, *B1, *B2;
    const ModCtx *mr;
} PmMulJob;

static void *pm_ntt_fwd_worker(void *arg) {
    PmMulJob *J = (PmMulJob *)arg;
    size_t n_fft = J->n_fft;
    int totA = J->R * J->K_dim;
    int totB = J->K_dim * J->C;
    if (J->single_prime) {
        for (int idx = J->tid; idx < totA; idx += J->n_threads) {
            int i = idx / J->K_dim, k = idx % J->K_dim;
            const uint32_t *src = pm_entry(J->A, i, k);
            uint64_t *d1 = J->A1 + (size_t)idx * n_fft;
            for (int t = 0; t < J->A->len; ++t) d1[t] = mont_to(src[t], &G_MONT62);
            memset(d1 + J->A->len, 0, (n_fft - (size_t)J->A->len) * sizeof(uint64_t));
            ntt_transform(d1, n_fft, false, &G_MONT62);
        }
        for (int idx = J->tid; idx < totB; idx += J->n_threads) {
            int k = idx / J->C, j = idx % J->C;
            const uint32_t *src = pm_entry(J->B, k, j);
            uint64_t *d1 = J->B1 + (size_t)idx * n_fft;
            for (int t = 0; t < J->B->len; ++t) d1[t] = mont_to(src[t], &G_MONT62);
            memset(d1 + J->B->len, 0, (n_fft - (size_t)J->B->len) * sizeof(uint64_t));
            ntt_transform(d1, n_fft, false, &G_MONT62);
        }
        return NULL;
    }
    for (int idx = J->tid; idx < totA; idx += J->n_threads) {
        int i = idx / J->K_dim, k = idx % J->K_dim;
        const uint32_t *src = pm_entry(J->A, i, k);
        uint64_t *d1 = J->A1 + (size_t)idx * n_fft;
        uint64_t *d2 = J->A2 + (size_t)idx * n_fft;
        for (int t = 0; t < J->A->len; ++t) {
            uint64_t v = src[t];
            d1[t] = mont_to(v, &G_MONT1);
            d2[t] = mont_to(v, &G_MONT2);
        }
        memset(d1 + J->A->len, 0, (n_fft - (size_t)J->A->len) * sizeof(uint64_t));
        memset(d2 + J->A->len, 0, (n_fft - (size_t)J->A->len) * sizeof(uint64_t));
        ntt_transform(d1, n_fft, false, &G_MONT1);
        ntt_transform(d2, n_fft, false, &G_MONT2);
    }
    for (int idx = J->tid; idx < totB; idx += J->n_threads) {
        int k = idx / J->C, j = idx % J->C;
        const uint32_t *src = pm_entry(J->B, k, j);
        uint64_t *d1 = J->B1 + (size_t)idx * n_fft;
        uint64_t *d2 = J->B2 + (size_t)idx * n_fft;
        for (int t = 0; t < J->B->len; ++t) {
            uint64_t v = src[t];
            d1[t] = mont_to(v, &G_MONT1);
            d2[t] = mont_to(v, &G_MONT2);
        }
        memset(d1 + J->B->len, 0, (n_fft - (size_t)J->B->len) * sizeof(uint64_t));
        memset(d2 + J->B->len, 0, (n_fft - (size_t)J->B->len) * sizeof(uint64_t));
        ntt_transform(d1, n_fft, false, &G_MONT1);
        ntt_transform(d2, n_fft, false, &G_MONT2);
    }
    return NULL;
}

static void *pm_ntt_dot_inv_worker(void *arg) {
    PmMulJob *J = (PmMulJob *)arg;
    size_t n_fft = J->n_fft;
    int totC = J->R * J->C;
    if (J->single_prime) {
        uint64_t *c1 = (uint64_t *)malloc(n_fft * sizeof(uint64_t));
        const uint64_t *ap[16], *bp[16];
        int K_dim = J->K_dim;
        for (int idx = J->tid; idx < totC; idx += J->n_threads) {
            int i = idx / J->C, j = idx % J->C;
            for (int k = 0; k < K_dim; ++k) {
                ap[k] = J->A1 + (size_t)(i * K_dim + k) * n_fft;
                bp[k] = J->B1 + (size_t)(k * J->C + j) * n_fft;
            }
            if (K_dim <= 8) {
                for (size_t t = 0; t < n_fft; ++t) {
                    u128 acc = 0;
                    for (int k = 0; k < K_dim; ++k) acc += (u128)ap[k][t] * bp[k][t];
                    c1[t] = mont_reduce(acc, &G_MONT62);
                }
            } else {
                for (size_t t = 0; t < n_fft; ++t) {
                    u128 acc0 = 0, acc1 = 0;
                    for (int k = 0; k < 8; ++k) acc0 += (u128)ap[k][t] * bp[k][t];
                    for (int k = 8; k < K_dim; ++k) acc1 += (u128)ap[k][t] * bp[k][t];
                    uint64_t s = mont_reduce(acc0, &G_MONT62) + mont_reduce(acc1, &G_MONT62);
                    if (s >= NTT_P62) s -= NTT_P62;
                    c1[t] = s;
                }
            }
            ntt_transform(c1, n_fft, true, &G_MONT62);
            uint32_t *dst = pm_entry(J->Out, i, j);
            for (int t = 0; t < J->out_len; ++t) {
                size_t pos = (size_t)(J->lo_deg + t);
                if (pos < n_fft) {
                    uint64_t v1 = mont_from(c1[pos], &G_MONT62);
                    dst[t] = (uint32_t)mod_reduce_u64(v1, J->mr);
                } else {
                    dst[t] = 0;
                }
            }
        }
        free(c1);
        return NULL;
    }

    uint64_t *c1 = (uint64_t *)malloc(n_fft * sizeof(uint64_t));
    uint64_t *c2 = (uint64_t *)malloc(n_fft * sizeof(uint64_t));
    const uint64_t *ap1[16], *bp1[16], *ap2[16], *bp2[16];
    int K_dim = J->K_dim;
    for (int idx = J->tid; idx < totC; idx += J->n_threads) {
        int i = idx / J->C, j = idx % J->C;
        for (int k = 0; k < K_dim; ++k) {
            ap1[k] = J->A1 + (size_t)(i * K_dim + k) * n_fft;
            bp1[k] = J->B1 + (size_t)(k * J->C + j) * n_fft;
            ap2[k] = J->A2 + (size_t)(i * K_dim + k) * n_fft;
            bp2[k] = J->B2 + (size_t)(k * J->C + j) * n_fft;
        }
        for (size_t t = 0; t < n_fft; ++t) {
            u128 acc1 = 0, acc2 = 0;
            for (int k = 0; k < K_dim; ++k) {
                acc1 += (u128)ap1[k][t] * bp1[k][t];
                acc2 += (u128)ap2[k][t] * bp2[k][t];
            }
            c1[t] = mont_reduce(acc1, &G_MONT1);
            c2[t] = mont_reduce(acc2, &G_MONT2);
        }
        ntt_transform(c1, n_fft, true, &G_MONT1);
        ntt_transform(c2, n_fft, true, &G_MONT2);
        uint32_t *dst = pm_entry(J->Out, i, j);
        for (int t = 0; t < J->out_len; ++t) {
            size_t pos = (size_t)(J->lo_deg + t);
            if (pos < n_fft) {
                uint64_t v1 = mont_from(c1[pos], &G_MONT1);
                uint64_t v2 = mont_from(c2[pos], &G_MONT2);
                dst[t] = crt_garner_mod_r(v1, v2, J->mr);
            } else {
                dst[t] = 0;
            }
        }
    }
    free(c1); free(c2);
    return NULL;
}

static PolyMat pm_mul_slice(const PolyMat *A, const PolyMat *B, int lo_deg, int out_len,
                            const ModCtx *mr, int n_threads) {
    int R = A->rows, K_dim = A->cols, C = B->cols;
    PolyMat Out = pm_alloc(R, C, out_len);
    int full_len = A->len + B->len - 1;
    if (full_len <= 0) return Out;

    if (A->len <= 16 || B->len <= 16) {
        for (int i = 0; i < R; ++i) {
            for (int j = 0; j < C; ++j) {
                uint32_t *dst = pm_entry(&Out, i, j);
                for (int t = 0; t < out_len; ++t) {
                    int deg = lo_deg + t;
                    int a_lo = deg - (B->len - 1);
                    if (a_lo < 0) a_lo = 0;
                    int a_hi = deg;
                    if (a_hi >= A->len) a_hi = A->len - 1;
                    if (a_lo > a_hi) continue;
                    u128 acc = 0;
                    for (int k = 0; k < K_dim; ++k) {
                        const uint32_t *pa = pm_entry(A, i, k);
                        const uint32_t *pb = pm_entry(B, k, j);
                        for (int u = a_lo; u <= a_hi; ++u) {
                            acc += (u128)pa[u] * pb[deg - u];
                        }
                    }
                    dst[t] = (uint32_t)mod_reduce_u128(acc, mr);
                }
            }
        }
        return Out;
    }

    size_t n_fft = 1;
    while ((int)n_fft < full_len) n_fft <<= 1;

    int min_len = (A->len < B->len) ? A->len : B->len;
    u128 max_coeff = (u128)K_dim * (u128)min_len * (u128)(mr->m - 1ULL) * (u128)(mr->m - 1ULL);
    bool single_prime = (max_coeff < (u128)NTT_P62);

    uint64_t *A1 = (uint64_t *)malloc((size_t)R * (size_t)K_dim * n_fft * sizeof(uint64_t));
    uint64_t *B1 = (uint64_t *)malloc((size_t)K_dim * (size_t)C * n_fft * sizeof(uint64_t));
    uint64_t *A2 = single_prime ? NULL : (uint64_t *)malloc((size_t)R * (size_t)K_dim * n_fft * sizeof(uint64_t));
    uint64_t *B2 = single_prime ? NULL : (uint64_t *)malloc((size_t)K_dim * (size_t)C * n_fft * sizeof(uint64_t));

    int use_t = (n_fft >= 1024 && n_threads > 1) ? n_threads : 1;
    if (use_t > 16) use_t = 16;

    if (use_t == 1) {
        PmMulJob job = { 0, 1, R, K_dim, C, n_fft, single_prime, A, B, &Out, lo_deg, out_len, A1, A2, B1, B2, mr };
        pm_ntt_fwd_worker(&job);
        pm_ntt_dot_inv_worker(&job);
    } else {
        pthread_t th[16];
        PmMulJob jobs[16];
        for (int t = 0; t < use_t; ++t) {
            jobs[t] = (PmMulJob){ t, use_t, R, K_dim, C, n_fft, single_prime, A, B, &Out, lo_deg, out_len, A1, A2, B1, B2, mr };
            pthread_create(&th[t], NULL, pm_ntt_fwd_worker, &jobs[t]);
        }
        for (int t = 0; t < use_t; ++t) pthread_join(th[t], NULL);
        for (int t = 0; t < use_t; ++t) pthread_create(&th[t], NULL, pm_ntt_dot_inv_worker, &jobs[t]);
        for (int t = 0; t < use_t; ++t) pthread_join(th[t], NULL);
    }

    free(A1); free(A2); free(B1); free(B2);
    return Out;
}

/* Taban Durum: M-Basis (Giorgi-Jeannerod-Villard) d <= 48 */
static PolyMat m_basis_base(const PolyMat *E_in, int d, int *delta, const ModCtx *mr) {
    int m = E_in->rows;
    int n = E_in->cols; /* 2*B */
    uint64_t r = mr->m;

    /* E'nin yerel kopyası (uzunluk d) */
    PolyMat E = pm_alloc(m, n, d);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            int cp = (E_in->len < d) ? E_in->len : d;
            memcpy(pm_entry(&E, i, j), pm_entry(E_in, i, j), (size_t)cp * sizeof(uint32_t));
        }
    }
    PolyMat P = pm_alloc(n, n, d + 1);
    for (int j = 0; j < n; ++j) pm_entry(&P, j, j)[0] = 1;

    int perm[32];
    bool is_piv[32];

    for (int step = 0; step < d; ++step) {
        int cur_len_E = d - step;
        int cur_len_P = step + 1;

        for (int j = 0; j < n; ++j) { perm[j] = j; is_piv[j] = false; }
        /* Küçük delta'dan büyüğe kararlı insertion sort */
        for (int a = 1; a < n; ++a) {
            int key = perm[a];
            int b = a - 1;
            while (b >= 0 && delta[perm[b]] > delta[key]) {
                perm[b + 1] = perm[b];
                b--;
            }
            perm[b + 1] = key;
        }

        for (int row = 0; row < m; ++row) {
            int piv_pos = -1;
            for (int pos = 0; pos < n; ++pos) {
                int col = perm[pos];
                if (!is_piv[col] && pm_entry(&E, row, col)[0] != 0) {
                    piv_pos = pos;
                    break;
                }
            }
            if (piv_pos < 0) continue;
            int pcol = perm[piv_pos];
            is_piv[pcol] = true;
            uint64_t inv_pv = invmod(pm_entry(&E, row, pcol)[0], r);

            for (int pos = piv_pos + 1; pos < n; ++pos) {
                int col = perm[pos];
                if (is_piv[col]) continue;
                uint64_t val = pm_entry(&E, row, col)[0];
                if (val == 0) continue;
                uint64_t fac = mulmod(val, inv_pv, mr);
                uint64_t neg_fac = mod_neg(fac, r);
                /* E[:, col] += neg_fac * E[:, pcol] */
                for (int ri = 0; ri < m; ++ri) {
                    uint32_t *ec = pm_entry(&E, ri, col);
                    const uint32_t *ep = pm_entry(&E, ri, pcol);
                    for (int t = 0; t < cur_len_E; ++t) {
                        if (ep[t]) ec[t] = (uint32_t)mod_add(ec[t], mulmod(neg_fac, ep[t], mr), r);
                    }
                }
                /* P[:, col] += neg_fac * P[:, pcol] */
                for (int ri = 0; ri < n; ++ri) {
                    uint32_t *pc = pm_entry(&P, ri, col);
                    const uint32_t *pp = pm_entry(&P, ri, pcol);
                    for (int t = 0; t < cur_len_P; ++t) {
                        if (pp[t]) pc[t] = (uint32_t)mod_add(pc[t], mulmod(neg_fac, pp[t], mr), r);
                    }
                }
            }
        }

        /* Pivot olmayan sütunlarda E[:, col] /= X; pivot sütunlarda P[:, col] *= X ve delta++ */
        for (int col = 0; col < n; ++col) {
            if (is_piv[col]) {
                delta[col]++;
                for (int ri = 0; ri < n; ++ri) {
                    uint32_t *pp = pm_entry(&P, ri, col);
                    for (int t = cur_len_P; t >= 1; --t) pp[t] = pp[t - 1];
                    pp[0] = 0;
                }
            } else {
                for (int ri = 0; ri < m; ++ri) {
                    uint32_t *ec = pm_entry(&E, ri, col);
                    for (int t = 0; t < cur_len_E - 1; ++t) ec[t] = ec[t + 1];
                    ec[cur_len_E - 1] = 0;
                }
            }
        }
    }
    pm_free(&E);
    return P;
}

static int pm_effective_len(const PolyMat *M) {
    int max_d = 0;
    int tot = M->rows * M->cols;
    for (int idx = 0; idx < tot; ++idx) {
        const uint32_t *p = M->data + (size_t)idx * (size_t)M->len;
        for (int t = M->len - 1; t > max_d; --t) {
            if (p[t] != 0) { max_d = t; break; }
        }
    }
    return max_d + 1;
}

static PolyMat pm_trim(PolyMat M) {
    int eff = pm_effective_len(&M);
    if (eff >= M.len) return M;
    PolyMat T = pm_alloc(M.rows, M.cols, eff);
    for (int i = 0; i < M.rows; ++i) {
        for (int j = 0; j < M.cols; ++j) {
            memcpy(pm_entry(&T, i, j), pm_entry(&M, i, j), (size_t)eff * sizeof(uint32_t));
        }
    }
    pm_free(&M);
    return T;
}

/* Özyinelemeli PM-Basis (Giorgi-Jeannerod-Villard) */
static PolyMat pm_basis_rec(const PolyMat *E, int d, int *delta, const ModCtx *mr, int n_threads) {
    if (d <= 16) {
        return pm_trim(m_basis_base(E, d, delta, mr));
    }
    int d1 = d / 2;
    int d2 = d - d1;

    /* E1 = E mod X^{d1} */
    PolyMat E1 = pm_alloc(E->rows, E->cols, d1);
    for (int i = 0; i < E->rows; ++i) {
        for (int j = 0; j < E->cols; ++j) {
            int cp = (E->len < d1) ? E->len : d1;
            memcpy(pm_entry(&E1, i, j), pm_entry(E, i, j), (size_t)cp * sizeof(uint32_t));
        }
    }
    PolyMat P1 = pm_basis_rec(&E1, d1, delta, mr, n_threads);
    pm_free(&E1);

    /* E2 = (E * P1) >> d1 (uzunluk d2) */
    PolyMat E2 = pm_mul_slice(E, &P1, d1, d2, mr, n_threads);
    PolyMat P2 = pm_basis_rec(&E2, d2, delta, mr, n_threads);
    pm_free(&E2);

    /* P = P1 * P2 */
    int max_out = P1.len + P2.len - 1;
    if (max_out > d + 1) max_out = d + 1;
    PolyMat P = pm_mul_slice(&P1, &P2, 0, max_out, mr, n_threads);
    pm_free(&P1);
    pm_free(&P2);
    return pm_trim(P);
}

/* ============================================================================
 * 8. 2-Core + Homojen CSR/CSC Matrisi + Block-Wiedemann & Paralel SpMV Çözücü
 * ============================================================================ */
typedef struct {
    SparseRow *core_rows;
    uint32_t N; /* core sütun sayısı (son sütun target_col) */
    uint32_t M; /* core satır sayısı */
    size_t prep_bytes;
} CoreSystem;

static CoreSystem extract_2core(const RowList *rl, uint32_t n_vars) {
    uint32_t target_col = n_vars - 1;
    uint32_t m_tot = rl->n_rows;

    uint32_t *col_cnt = (uint32_t *)calloc(n_vars + 1, sizeof(uint32_t));
    for (uint32_t i = 0; i < m_tot; ++i) {
        for (int k = 0; k < rl->rows[i].len; ++k) col_cnt[rl->rows[i].c[k] + 1]++;
    }
    for (uint32_t c = 0; c < n_vars; ++c) col_cnt[c + 1] += col_cnt[c];
    uint32_t nnz = col_cnt[n_vars];
    uint32_t *col_rows = (uint32_t *)malloc((nnz + 1) * sizeof(uint32_t));
    uint32_t *col_pos = (uint32_t *)malloc(n_vars * sizeof(uint32_t));
    memcpy(col_pos, col_cnt, n_vars * sizeof(uint32_t));
    for (uint32_t i = 0; i < m_tot; ++i) {
        for (int k = 0; k < rl->rows[i].len; ++k) {
            uint32_t c = rl->rows[i].c[k];
            col_rows[col_pos[c]++] = i;
        }
    }

    uint32_t *deg_col = (uint32_t *)malloc(n_vars * sizeof(uint32_t));
    for (uint32_t c = 0; c < n_vars; ++c) deg_col[c] = col_cnt[c + 1] - col_cnt[c];

    uint8_t *active_row = (uint8_t *)malloc(m_tot);
    memset(active_row, 1, m_tot);

    uint32_t *queue = (uint32_t *)malloc(n_vars * sizeof(uint32_t));
    uint32_t q_top = 0;
    for (uint32_t c = 0; c < target_col; ++c) {
        if (deg_col[c] == 1) queue[q_top++] = c;
    }

    while (q_top > 0) {
        uint32_t c = queue[--q_top];
        if (deg_col[c] != 1) continue;
        for (uint32_t p = col_cnt[c]; p < col_cnt[c + 1]; ++p) {
            uint32_t r_idx = col_rows[p];
            if (active_row[r_idx]) {
                active_row[r_idx] = 0;
                for (int k = 0; k < rl->rows[r_idx].len; ++k) {
                    uint32_t c2 = rl->rows[r_idx].c[k];
                    deg_col[c2]--;
                    if (c2 != target_col && deg_col[c2] == 1) queue[q_top++] = c2;
                }
                break;
            }
        }
    }

    uint8_t *vis_col = (uint8_t *)calloc(n_vars, 1);
    uint8_t *vis_row = (uint8_t *)calloc(m_tot, 1);
    uint32_t *bfs = (uint32_t *)malloc(n_vars * sizeof(uint32_t));
    uint32_t b_head = 0, b_tail = 0;
    vis_col[target_col] = 1;
    bfs[b_tail++] = target_col;
    while (b_head < b_tail) {
        uint32_t cur = bfs[b_head++];
        for (uint32_t p = col_cnt[cur]; p < col_cnt[cur + 1]; ++p) {
            uint32_t r_idx = col_rows[p];
            if (active_row[r_idx] && !vis_row[r_idx]) {
                vis_row[r_idx] = 1;
                for (int k = 0; k < rl->rows[r_idx].len; ++k) {
                    uint32_t nb = rl->rows[r_idx].c[k];
                    if (!vis_col[nb]) {
                        vis_col[nb] = 1;
                        bfs[b_tail++] = nb;
                    }
                }
            }
        }
    }

    int32_t *col_map = (int32_t *)malloc(n_vars * sizeof(int32_t));
    uint32_t N = 0;
    for (uint32_t c = 0; c < target_col; ++c) {
        if (vis_col[c] && deg_col[c] > 0) col_map[c] = (int32_t)(N++);
        else col_map[c] = -1;
    }
    col_map[target_col] = (int32_t)(N++);

    uint32_t M = 0;
    for (uint32_t i = 0; i < m_tot; ++i) if (vis_row[i]) M++;

    SparseRow *core_rows = (SparseRow *)malloc((M + 1) * sizeof(SparseRow));
    uint32_t w = 0;
    for (uint32_t i = 0; i < m_tot; ++i) {
        if (!vis_row[i]) continue;
        SparseRow sr;
        sr.rhs = rl->rows[i].rhs;
        sr.len = 0;
        for (int k = 0; k < rl->rows[i].len; ++k) {
            int32_t nc = col_map[rl->rows[i].c[k]];
            if (nc >= 0) {
                sr.c[sr.len] = (uint32_t)nc;
                sr.v[sr.len] = rl->rows[i].v[k];
                sr.len++;
            }
        }
        core_rows[w++] = sr;
    }

    size_t prep_bytes = (size_t)(n_vars + 1) * 4 + (size_t)(nnz + 1) * 4 +
                        (size_t)n_vars * 16 + (size_t)m_tot * 2 + (size_t)M * sizeof(SparseRow);

    free(col_cnt); free(col_rows); free(col_pos); free(deg_col);
    free(active_row); free(queue); free(vis_col); free(vis_row); free(bfs); free(col_map);

    return (CoreSystem){ core_rows, N, M, prep_bytes };
}

/* Kompakt 32-bit Homojen Matris (M x N_h, satır başına <= 4 eleman) */
typedef struct {
    uint32_t c[4];
    uint32_t v[4];
    uint32_t len;
    uint32_t _pad;
} HomRow;

typedef struct {
    HomRow *rows;      /* M satır */
    uint32_t *csc_ptr; /* N_h + 1 (sadece par_spmv için) */
    uint32_t *csc_row; /* nnz */
    uint32_t *csc_val; /* nnz */
    uint32_t M;
    uint32_t Nh;
    uint32_t max_col_deg;
    bool safe_u64_acc;
} HomMatrix;

static HomMatrix build_hom_matrix(const CoreSystem *cs, const ModCtx *mr, bool build_csc) {
    HomMatrix H;
    memset(&H, 0, sizeof(H));
    H.M = cs->M;
    H.Nh = cs->N + 1;
    uint64_t r = mr->m;
    H.rows = (HomRow *)malloc(H.M * sizeof(HomRow));
    uint32_t *col_deg = (uint32_t *)calloc(H.Nh + 1, sizeof(uint32_t));
    uint32_t nnz = 0;

    for (uint32_t i = 0; i < H.M; ++i) {
        const SparseRow *sr = &cs->core_rows[i];
        HomRow hr;
        hr.len = sr->len;
        hr._pad = 0;
        for (int k = 0; k < sr->len; ++k) {
            hr.c[k] = sr->c[k];
            hr.v[k] = sr->v[k];
            col_deg[sr->c[k]]++;
        }
        if (sr->rhs != 0) {
            hr.c[hr.len] = cs->N; /* son sütun = -rhs */
            hr.v[hr.len] = (uint32_t)mod_neg(sr->rhs, r);
            col_deg[cs->N]++;
            hr.len++;
        }
        H.rows[i] = hr;
        nnz += hr.len;
    }

    uint32_t max_deg = 0;
    for (uint32_t j = 0; j < H.Nh; ++j) {
        if (col_deg[j] > max_deg) max_deg = col_deg[j];
    }
    H.max_col_deg = max_deg;
    /* acc_buf taşma kontrolü: max_deg * (r-1)^2 < 2^64 */
    u128 max_sum = (u128)max_deg * (u128)(r - 1ULL) * (u128)(r - 1ULL);
    H.safe_u64_acc = (r < (1ULL << 30)) && (max_sum < ((u128)1 << 63));

    if (build_csc) {
        H.csc_ptr = (uint32_t *)calloc(H.Nh + 1, sizeof(uint32_t));
        for (uint32_t j = 0; j < H.Nh; ++j) H.csc_ptr[j + 1] = H.csc_ptr[j] + col_deg[j];
        H.csc_row = (uint32_t *)malloc((nnz + 1) * sizeof(uint32_t));
        H.csc_val = (uint32_t *)malloc((nnz + 1) * sizeof(uint32_t));
        uint32_t *pos = (uint32_t *)malloc(H.Nh * sizeof(uint32_t));
        memcpy(pos, H.csc_ptr, H.Nh * sizeof(uint32_t));
        for (uint32_t i = 0; i < H.M; ++i) {
            const HomRow *hr = &H.rows[i];
            for (uint32_t k = 0; k < hr->len; ++k) {
                uint32_t c = hr->c[k];
                uint32_t p = pos[c]++;
                H.csc_row[p] = i;
                H.csc_val[p] = hr->v[k];
            }
        }
        free(pos);
    }
    free(col_deg);
    return H;
}

static void free_hom_matrix(HomMatrix *H) {
    free(H->rows);
    free(H->csc_ptr);
    free(H->csc_row);
    free(H->csc_val);
}

/* Tek vektör H*v = D2 * A^T * D1 * A * v (hızlı u64 veya u128 biriktiricili) */
static void apply_H_vec(
    const HomMatrix *H,
    const uint32_t *D1, const uint32_t *D2,
    const uint32_t *in_v, uint32_t *out_v,
    uint64_t *acc64, u128 *acc128,
    const ModCtx *mr
) {
    uint32_t M = H->M, Nh = H->Nh;
    const HomRow *rows = H->rows;
    if (H->safe_u64_acc) {
        memset(acc64, 0, (size_t)Nh * sizeof(uint64_t));
        for (uint32_t i = 0; i < M; ++i) {
            const HomRow *hr = &rows[i];
            uint64_t s = 0;
            uint32_t len = hr->len;
            if (len == 4) {
                s = (uint64_t)hr->v[0] * in_v[hr->c[0]] + (uint64_t)hr->v[1] * in_v[hr->c[1]]
                  + (uint64_t)hr->v[2] * in_v[hr->c[2]] + (uint64_t)hr->v[3] * in_v[hr->c[3]];
                uint64_t sm = mulmod(mod_reduce_u64(s, mr), D1[i], mr);
                if (sm) {
                    acc64[hr->c[0]] += (uint64_t)hr->v[0] * sm;
                    acc64[hr->c[1]] += (uint64_t)hr->v[1] * sm;
                    acc64[hr->c[2]] += (uint64_t)hr->v[2] * sm;
                    acc64[hr->c[3]] += (uint64_t)hr->v[3] * sm;
                }
            } else if (len == 3) {
                s = (uint64_t)hr->v[0] * in_v[hr->c[0]] + (uint64_t)hr->v[1] * in_v[hr->c[1]]
                  + (uint64_t)hr->v[2] * in_v[hr->c[2]];
                uint64_t sm = mulmod(mod_reduce_u64(s, mr), D1[i], mr);
                if (sm) {
                    acc64[hr->c[0]] += (uint64_t)hr->v[0] * sm;
                    acc64[hr->c[1]] += (uint64_t)hr->v[1] * sm;
                    acc64[hr->c[2]] += (uint64_t)hr->v[2] * sm;
                }
            } else {
                for (uint32_t k = 0; k < len; ++k) s += (uint64_t)hr->v[k] * in_v[hr->c[k]];
                uint64_t sm = mulmod(mod_reduce_u64(s, mr), D1[i], mr);
                if (sm) {
                    for (uint32_t k = 0; k < len; ++k) acc64[hr->c[k]] += (uint64_t)hr->v[k] * sm;
                }
            }
        }
        for (uint32_t j = 0; j < Nh; ++j) {
            out_v[j] = (uint32_t)mulmod(mod_reduce_u64(acc64[j], mr), D2[j], mr);
        }
    } else {
        memset(acc128, 0, (size_t)Nh * sizeof(u128));
        for (uint32_t i = 0; i < M; ++i) {
            const HomRow *hr = &rows[i];
            u128 s = 0;
            for (uint32_t k = 0; k < hr->len; ++k) s += (u128)hr->v[k] * in_v[hr->c[k]];
            uint64_t sm = mulmod(mod_reduce_u128(s, mr), D1[i], mr);
            if (sm) {
                for (uint32_t k = 0; k < hr->len; ++k) acc128[hr->c[k]] += (u128)hr->v[k] * sm;
            }
        }
        for (uint32_t j = 0; j < Nh; ++j) {
            out_v[j] = (uint32_t)mulmod(mod_reduce_u128(acc128[j], mr), D2[j], mr);
        }
    }
}

/* ---------- Block-Wiedemann İşçileri (Sıfır Bariyer + Seyrek Projeksiyon U!) ---------- */
#define U_SPARSE_W 8

typedef struct {
    int tid;
    int n_threads;
    int B;
    int K_seq;
    const HomMatrix *H;
    const uint32_t *D1;
    const uint32_t *D2;
    const uint32_t (*U_idx)[U_SPARSE_W]; /* B x 8 rastgele koordinat */
    const uint32_t (*U_val)[U_SPARSE_W]; /* B x 8 rastgele ağırlık */
    const uint32_t *V0; /* B x Nh */
    uint32_t *S_seq;    /* K_seq x B x B: S[(k*B + i)*B + j] */
    const ModCtx *mr;
} BwKrylovJob;

static void *bw_krylov_worker(void *arg) {
    BwKrylovJob *J = (BwKrylovJob *)arg;
    uint32_t Nh = J->H->Nh;
    int B = J->B;
    int K_seq = J->K_seq;

    uint32_t *cur = (uint32_t *)malloc(Nh * sizeof(uint32_t));
    uint32_t *nxt = (uint32_t *)malloc(Nh * sizeof(uint32_t));
    uint64_t *acc64 = J->H->safe_u64_acc ? (uint64_t *)malloc(Nh * sizeof(uint64_t)) : NULL;
    u128 *acc128 = J->H->safe_u64_acc ? NULL : (u128 *)malloc(Nh * sizeof(u128));

    for (int col = J->tid; col < B; col += J->n_threads) {
        apply_H_vec(J->H, J->D1, J->D2, J->V0 + (size_t)col * Nh, cur, acc64, acc128, J->mr);
        for (int k = 0; k < K_seq; ++k) {
            for (int row = 0; row < B; ++row) {
                const uint32_t *ui = J->U_idx[row];
                const uint32_t *uv = J->U_val[row];
                u128 dot = 0;
                for (int w = 0; w < U_SPARSE_W; ++w) {
                    dot += (u128)uv[w] * cur[ui[w]];
                }
                J->S_seq[((size_t)k * (size_t)B + (size_t)row) * (size_t)B + (size_t)col] =
                    (uint32_t)mod_reduce_u128(dot, J->mr);
            }
            if (k + 1 < K_seq) {
                apply_H_vec(J->H, J->D1, J->D2, cur, nxt, acc64, acc128, J->mr);
                uint32_t *tmp = cur; cur = nxt; nxt = tmp;
            }
        }
    }
    free(cur); free(nxt); free(acc64); free(acc128);
    return NULL;
}

typedef struct {
    int tid;
    int n_threads;
    int B;
    int L_deg;
    const HomMatrix *H;
    const uint32_t *D1;
    const uint32_t *D2;
    const uint32_t *V0;    /* B x Nh */
    const uint32_t *f_til; /* B x (L_deg + 1): f_til[col * (L_deg+1) + j] */
    uint32_t *z_partials;  /* n_threads x Nh */
    const ModCtx *mr;
} BwEvalJob;

static void *bw_eval_worker(void *arg) {
    BwEvalJob *J = (BwEvalJob *)arg;
    uint32_t Nh = J->H->Nh;
    int B = J->B;
    int L = J->L_deg;
    uint64_t r = J->mr->m;

    uint32_t *z_loc = J->z_partials + (size_t)J->tid * Nh;
    memset(z_loc, 0, Nh * sizeof(uint32_t));

    uint32_t *cur = (uint32_t *)malloc(Nh * sizeof(uint32_t));
    uint32_t *nxt = (uint32_t *)malloc(Nh * sizeof(uint32_t));
    uint64_t *acc64 = J->H->safe_u64_acc ? (uint64_t *)malloc(Nh * sizeof(uint64_t)) : NULL;
    u128 *acc128 = J->H->safe_u64_acc ? NULL : (u128 *)malloc(Nh * sizeof(u128));

    for (int col = J->tid; col < B; col += J->n_threads) {
        memcpy(cur, J->V0 + (size_t)col * Nh, Nh * sizeof(uint32_t));
        const uint32_t *fc = J->f_til + (size_t)col * (size_t)(L + 1);
        for (int j = 0; j <= L; ++j) {
            uint64_t cj = fc[j];
            if (cj) {
                for (uint32_t idx = 0; idx < Nh; ++idx) {
                    z_loc[idx] = (uint32_t)mod_add(z_loc[idx], mulmod(cj, cur[idx], J->mr), r);
                }
            }
            if (j < L) {
                apply_H_vec(J->H, J->D1, J->D2, cur, nxt, acc64, acc128, J->mr);
                uint32_t *tmp = cur; cur = nxt; nxt = tmp;
            }
        }
    }
    free(cur); free(nxt); free(acc64); free(acc128);
    return NULL;
}

/* ---------- Paralel Satır/Sütun-Bölmeli CSR+CSC SpMV (macOS SpinBarrier) ---------- */
typedef struct {
    _Atomic uint32_t count;
    _Atomic uint32_t sense;
    uint32_t n_threads;
} SpinBarrier;

static void sb_init(SpinBarrier *sb, uint32_t n) {
    atomic_store_explicit(&sb->count, n, memory_order_relaxed);
    atomic_store_explicit(&sb->sense, 0, memory_order_relaxed);
    sb->n_threads = n;
}

static inline void sb_wait(SpinBarrier *sb, uint32_t *local_sense) {
    uint32_t ls = !(*local_sense);
    *local_sense = ls;
    if (atomic_fetch_sub_explicit(&sb->count, 1, memory_order_acq_rel) == 1) {
        atomic_store_explicit(&sb->count, sb->n_threads, memory_order_relaxed);
        atomic_store_explicit(&sb->sense, ls, memory_order_release);
    } else {
        int spins = 0;
        while (atomic_load_explicit(&sb->sense, memory_order_acquire) != ls) {
            if (++spins < 128) {
#if defined(__aarch64__)
                __asm__ __volatile__("yield" ::: "memory");
#endif
            } else {
                sched_yield();
            }
        }
    }
}

typedef struct {
    int tid;
    int n_threads;
    int K_seq;
    int L_deg;
    bool eval_mode;
    const HomMatrix *H;
    const uint32_t *D1;
    const uint32_t *D2;
    const uint32_t *u_vec;
    const uint32_t *f_til;
    uint32_t *v_buf0;
    uint32_t *v_buf1;
    uint32_t *w_mid;
    uint32_t *z_out;
    uint32_t *S_seq;
    uint64_t *dot_partials;
    SpinBarrier *bar;
    const ModCtx *mr;
} ParSpmvJob;

static void *par_spmv_worker(void *arg) {
    ParSpmvJob *J = (ParSpmvJob *)arg;
    uint32_t M = J->H->M, Nh = J->H->Nh;
    uint32_t r_lo = (uint32_t)(((uint64_t)M * (uint64_t)J->tid) / (uint64_t)J->n_threads);
    uint32_t r_hi = (uint32_t)(((uint64_t)M * (uint64_t)(J->tid + 1)) / (uint64_t)J->n_threads);
    uint32_t c_lo = (uint32_t)(((uint64_t)Nh * (uint64_t)J->tid) / (uint64_t)J->n_threads);
    uint32_t c_hi = (uint32_t)(((uint64_t)Nh * (uint64_t)(J->tid + 1)) / (uint64_t)J->n_threads);
    uint32_t ls = 0;
    uint64_t r = J->mr->m;
    int steps = J->eval_mode ? (J->L_deg + 1) : J->K_seq;

    uint32_t *cur = J->v_buf0;
    uint32_t *nxt = J->v_buf1;

    for (int step = 0; step < steps; ++step) {
        if (!J->eval_mode) {
            /* dot(u, cur) parçası */
            u128 dot = 0;
            for (uint32_t j = c_lo; j < c_hi; ++j) dot += (u128)J->u_vec[j] * cur[j];
            J->dot_partials[J->tid] = mod_reduce_u128(dot, J->mr);
        } else {
            uint64_t cj = J->f_til[step];
            if (cj) {
                for (uint32_t j = c_lo; j < c_hi; ++j) {
                    J->z_out[j] = (uint32_t)mod_add(J->z_out[j], mulmod(cj, cur[j], J->mr), r);
                }
            }
        }
        if (step + 1 == steps) {
            if (!J->eval_mode) {
                sb_wait(J->bar, &ls);
                if (J->tid == 0) {
                    u128 tot = 0;
                    for (int t = 0; t < J->n_threads; ++t) tot += J->dot_partials[t];
                    J->S_seq[step] = (uint32_t)mod_reduce_u128(tot, J->mr);
                }
            }
            break;
        }
        /* Faz 1: w_mid[r_lo..r_hi] = D1 * (A * cur) */
        for (uint32_t i = r_lo; i < r_hi; ++i) {
            const HomRow *hr = &J->H->rows[i];
            u128 s = 0;
            for (uint32_t k = 0; k < hr->len; ++k) s += (u128)hr->v[k] * cur[hr->c[k]];
            J->w_mid[i] = (uint32_t)mulmod(mod_reduce_u128(s, J->mr), J->D1[i], J->mr);
        }
        sb_wait(J->bar, &ls);
        if (!J->eval_mode && J->tid == 0) {
            u128 tot = 0;
            for (int t = 0; t < J->n_threads; ++t) tot += J->dot_partials[t];
            J->S_seq[step] = (uint32_t)mod_reduce_u128(tot, J->mr);
        }
        /* Faz 2: nxt[c_lo..c_hi] = D2 * (A^T * w_mid) */
        for (uint32_t j = c_lo; j < c_hi; ++j) {
            u128 s = 0;
            uint32_t p0 = J->H->csc_ptr[j], p1 = J->H->csc_ptr[j + 1];
            for (uint32_t p = p0; p < p1; ++p) {
                s += (u128)J->H->csc_val[p] * J->w_mid[J->H->csc_row[p]];
            }
            nxt[j] = (uint32_t)mulmod(mod_reduce_u128(s, J->mr), J->D2[j], J->mr);
        }
        sb_wait(J->bar, &ls);
        uint32_t *tmp = cur; cur = nxt; nxt = tmp;
    }
    return NULL;
}

typedef struct {
    bool ok;
    uint64_t k_rec;
    uint32_t core_N;
    uint32_t core_M;
    int attempts;
    int used_B;
    double core_prep_ms;
    double krylov_ms;
    double lingen_ms;
    double eval_ms;
    double wied_ms;
    size_t mem_wied_bytes;
} WiedResult;

static bool verify_core_solution(const CoreSystem *cs, const uint32_t *x, const ModCtx *mr) {
    for (uint32_t i = 0; i < cs->M; ++i) {
        const SparseRow *sr = &cs->core_rows[i];
        u128 s = 0;
        for (int k = 0; k < sr->len; ++k) s += (u128)sr->v[k] * x[sr->c[k]];
        if (mod_reduce_u128(s, mr) != sr->rhs) return false;
    }
    return true;
}

static WiedResult solve_linear_algebra(
    const RowList *rl, uint32_t n_vars, const ModCtx *mr, uint64_t seed,
    int n_threads, int block_B, bool use_par_spmv
) {
    WiedResult wr;
    memset(&wr, 0, sizeof(wr));
    uint64_t r = mr->m;
    init_ntt_globals();

    double t_p0 = now_ms();
    CoreSystem cs = extract_2core(rl, n_vars);
    wr.core_prep_ms = now_ms() - t_p0;
    wr.core_N = cs.N;
    wr.core_M = cs.M;

    if (cs.N <= 1 || cs.M < cs.N) {
        free(cs.core_rows);
        return wr;
    }

    int B = use_par_spmv ? 1 : block_B;
    if (B < 1) B = 1;
    if (B > 8) B = 8;
    wr.used_B = B;

    HomMatrix H = build_hom_matrix(&cs, mr, use_par_spmv);
    uint32_t Nh = H.Nh, M = H.M;

    double t_all0 = now_ms();
    Rng64 rng;
    rng_seed(&rng, seed);

    int K_seq = 2 * (int)((Nh + (uint32_t)B - 1) / (uint32_t)B) + 28;
    if (K_seq < 32) K_seq = 32;

    uint32_t *D1 = (uint32_t *)malloc(M * sizeof(uint32_t));
    uint32_t *D2 = (uint32_t *)malloc(Nh * sizeof(uint32_t));
    uint32_t U_idx[8][U_SPARSE_W];
    uint32_t U_val[8][U_SPARSE_W];
    uint32_t *U_dense = use_par_spmv ? (uint32_t *)malloc(Nh * sizeof(uint32_t)) : NULL;
    uint32_t *V0 = (uint32_t *)malloc((size_t)B * Nh * sizeof(uint32_t));
    uint32_t *S_seq = (uint32_t *)calloc((size_t)K_seq * (size_t)B * (size_t)B, sizeof(uint32_t));
    uint32_t *z_vec = (uint32_t *)malloc(Nh * sizeof(uint32_t));
    uint32_t *hz_vec = (uint32_t *)malloc(Nh * sizeof(uint32_t));
    uint32_t *x_sol = (uint32_t *)malloc(cs.N * sizeof(uint32_t));
    uint64_t *acc64 = H.safe_u64_acc ? (uint64_t *)malloc(Nh * sizeof(uint64_t)) : NULL;
    u128 *acc128 = H.safe_u64_acc ? NULL : (u128 *)malloc(Nh * sizeof(u128));

    wr.mem_wied_bytes = cs.prep_bytes
        + (size_t)M * sizeof(HomRow)
        + (use_par_spmv ? ((size_t)Nh * 4 + (size_t)M * 32) : 0)
        + (size_t)M * 4 + (size_t)Nh * (4 + (size_t)B * 4 + 16)
        + (size_t)K_seq * (size_t)B * (size_t)B * 4
        + (size_t)(2 * B) * (size_t)(2 * B) * (size_t)(K_seq / 2 + 32) * 4;

    int eff_t = n_threads;
    if (eff_t < 1) eff_t = 1;
    if (eff_t > 16) eff_t = 16;

    for (int att = 0; att < 8; ++att) {
        for (uint32_t i = 0; i < M; ++i) D1[i] = (uint32_t)rng_range_nz(&rng, r);
        for (uint32_t j = 0; j < Nh; ++j) D2[j] = (uint32_t)rng_range_nz(&rng, r);
        for (int row = 0; row < B; ++row) {
            for (int w = 0; w < U_SPARSE_W; ++w) {
                U_idx[row][w] = (uint32_t)rng_range(&rng, Nh);
                U_val[row][w] = (uint32_t)rng_range_nz(&rng, r);
            }
        }
        if (use_par_spmv) {
            for (uint32_t j = 0; j < Nh; ++j) U_dense[j] = (uint32_t)rng_range_nz(&rng, r);
        }
        for (size_t i = 0; i < (size_t)B * Nh; ++i) {
            V0[i] = (uint32_t)rng_range_nz(&rng, r);
        }

        /* AŞAMA 1: Krylov Dizisi */
        double tk0 = now_ms();
        if (use_par_spmv) {
            uint32_t *v0_buf = (uint32_t *)malloc(Nh * sizeof(uint32_t));
            uint32_t *v1_buf = (uint32_t *)malloc(Nh * sizeof(uint32_t));
            uint32_t *w_mid  = (uint32_t *)malloc(M * sizeof(uint32_t));
            uint64_t dot_p[16];
            /* Y = H * V0 */
            apply_H_vec(&H, D1, D2, V0, v0_buf, acc64, acc128, mr);
            if (eff_t == 1) {
                for (int k = 0; k < K_seq; ++k) {
                    u128 dot = 0;
                    for (uint32_t j = 0; j < Nh; ++j) dot += (u128)U_dense[j] * v0_buf[j];
                    S_seq[k] = (uint32_t)mod_reduce_u128(dot, mr);
                    if (k + 1 < K_seq) {
                        apply_H_vec(&H, D1, D2, v0_buf, v1_buf, acc64, acc128, mr);
                        uint32_t *tmp = v0_buf; v0_buf = v1_buf; v1_buf = tmp;
                    }
                }
            } else {
                SpinBarrier bar;
                sb_init(&bar, (uint32_t)eff_t);
                pthread_t th[16];
                ParSpmvJob jobs[16];
                for (int t = 0; t < eff_t; ++t) {
                    jobs[t] = (ParSpmvJob){
                        t, eff_t, K_seq, 0, false, &H, D1, D2, U_dense, NULL,
                        v0_buf, v1_buf, w_mid, NULL, S_seq, dot_p, &bar, mr
                    };
                    pthread_create(&th[t], NULL, par_spmv_worker, &jobs[t]);
                }
                for (int t = 0; t < eff_t; ++t) pthread_join(th[t], NULL);
            }
            free(v0_buf); free(v1_buf); free(w_mid);
        } else {
            int kt = (eff_t < B) ? eff_t : B;
            if (kt == 1) {
                BwKrylovJob job = { 0, 1, B, K_seq, &H, D1, D2, U_idx, U_val, V0, S_seq, mr };
                bw_krylov_worker(&job);
            } else {
                pthread_t th[16];
                BwKrylovJob jobs[16];
                for (int t = 0; t < kt; ++t) {
                    jobs[t] = (BwKrylovJob){ t, kt, B, K_seq, &H, D1, D2, U_idx, U_val, V0, S_seq, mr };
                    pthread_create(&th[t], NULL, bw_krylov_worker, &jobs[t]);
                }
                for (int t = 0; t < kt; ++t) pthread_join(th[t], NULL);
            }
        }
        wr.krylov_ms += (now_ms() - tk0);

        /* AŞAMA 2: PM-Basis (Block-Wiedemann lingen / Half-GCD) */
        double tl0 = now_ms();
        PolyMat E0 = pm_alloc(B, 2 * B, K_seq);
        for (int k = 0; k < K_seq; ++k) {
            for (int row = 0; row < B; ++row) {
                for (int col = 0; col < B; ++col) {
                    pm_entry(&E0, row, col)[k] =
                        S_seq[((size_t)k * (size_t)B + (size_t)row) * (size_t)B + (size_t)col];
                }
            }
        }
        for (int row = 0; row < B; ++row) {
            pm_entry(&E0, row, B + row)[0] = (uint32_t)(r - 1ULL);
        }
        int delta[32];
        for (int j = 0; j < B; ++j) delta[j] = 0;
        for (int j = B; j < 2 * B; ++j) delta[j] = 1;

        PolyMat P = pm_basis_rec(&E0, K_seq, delta, mr, eff_t);
        pm_free(&E0);
        wr.lingen_ms += (now_ms() - tl0);

        /* Sütunları delta[col] artan sırasına göre sırala ve adayları dene */
        int ord[32];
        for (int j = 0; j < 2 * B; ++j) ord[j] = j;
        for (int a = 1; a < 2 * B; ++a) {
            int key = ord[a], b = a - 1;
            while (b >= 0 && delta[ord[b]] > delta[key]) { ord[b + 1] = ord[b]; b--; }
            ord[b + 1] = key;
        }

        /* AŞAMA 3: Çözüm Değerlendirme */
        double te0 = now_ms();
        int tried = 0;
        for (int oi = 0; oi < 2 * B && tried < B + 1; ++oi) {
            int pcol = ord[oi];
            int deg_f = delta[pcol];
            if (deg_f <= 0 || deg_f >= K_seq - 4) continue;
            if (deg_f >= P.len) deg_f = P.len - 1;

            /* Ters polinom hat_f[col][j] = P[col][pcol][deg_f - j] */
            int nu = 0;
            while (nu <= deg_f) {
                bool all_zero = true;
                for (int c = 0; c < B; ++c) {
                    if (pm_entry(&P, c, pcol)[deg_f - nu] != 0) { all_zero = false; break; }
                }
                if (!all_zero) break;
                nu++;
            }
            if (nu > deg_f) continue;
            tried++;

            int L_deg = deg_f - nu;
            uint32_t *f_til = (uint32_t *)malloc((size_t)B * (size_t)(L_deg + 1) * sizeof(uint32_t));
            for (int c = 0; c < B; ++c) {
                const uint32_t *src = pm_entry(&P, c, pcol);
                uint32_t *dst = f_til + (size_t)c * (size_t)(L_deg + 1);
                for (int j = 0; j <= L_deg; ++j) {
                    dst[j] = src[deg_f - nu - j];
                }
            }

            if (use_par_spmv) {
                memset(z_vec, 0, Nh * sizeof(uint32_t));
                uint32_t *v0_buf = (uint32_t *)malloc(Nh * sizeof(uint32_t));
                uint32_t *v1_buf = (uint32_t *)malloc(Nh * sizeof(uint32_t));
                uint32_t *w_mid  = (uint32_t *)malloc(M * sizeof(uint32_t));
                memcpy(v0_buf, V0, Nh * sizeof(uint32_t));
                if (eff_t == 1) {
                    for (int j = 0; j <= L_deg; ++j) {
                        uint64_t cj = f_til[j];
                        if (cj) {
                            for (uint32_t idx = 0; idx < Nh; ++idx) {
                                z_vec[idx] = (uint32_t)mod_add(z_vec[idx], mulmod(cj, v0_buf[idx], mr), r);
                            }
                        }
                        if (j < L_deg) {
                            apply_H_vec(&H, D1, D2, v0_buf, v1_buf, acc64, acc128, mr);
                            uint32_t *tmp = v0_buf; v0_buf = v1_buf; v1_buf = tmp;
                        }
                    }
                } else {
                    SpinBarrier bar;
                    sb_init(&bar, (uint32_t)eff_t);
                    pthread_t th[16];
                    ParSpmvJob jobs[16];
                    for (int t = 0; t < eff_t; ++t) {
                        jobs[t] = (ParSpmvJob){
                            t, eff_t, 0, L_deg, true, &H, D1, D2, NULL, f_til,
                            v0_buf, v1_buf, w_mid, z_vec, NULL, NULL, &bar, mr
                        };
                        pthread_create(&th[t], NULL, par_spmv_worker, &jobs[t]);
                    }
                    for (int t = 0; t < eff_t; ++t) pthread_join(th[t], NULL);
                }
                free(v0_buf); free(v1_buf); free(w_mid);
            } else {
                int et = (eff_t < B) ? eff_t : B;
                uint32_t *z_part = (uint32_t *)malloc((size_t)et * Nh * sizeof(uint32_t));
                if (et == 1) {
                    BwEvalJob job = { 0, 1, B, L_deg, &H, D1, D2, V0, f_til, z_part, mr };
                    bw_eval_worker(&job);
                    memcpy(z_vec, z_part, Nh * sizeof(uint32_t));
                } else {
                    pthread_t th[16];
                    BwEvalJob jobs[16];
                    for (int t = 0; t < et; ++t) {
                        jobs[t] = (BwEvalJob){ t, et, B, L_deg, &H, D1, D2, V0, f_til, z_part, mr };
                        pthread_create(&th[t], NULL, bw_eval_worker, &jobs[t]);
                    }
                    for (int t = 0; t < et; ++t) pthread_join(th[t], NULL);
                    for (uint32_t idx = 0; idx < Nh; ++idx) {
                        uint64_t sum = 0;
                        for (int t = 0; t < et; ++t) {
                            sum = mod_add(sum, z_part[(size_t)t * Nh + idx], r);
                        }
                        z_vec[idx] = (uint32_t)sum;
                    }
                }
                free(z_part);
            }
            free(f_til);

            /* H*z == 0 olana kadar en fazla nu+2 kez ilerle */
            bool nz = false;
            for (uint32_t idx = 0; idx < Nh; ++idx) if (z_vec[idx]) { nz = true; break; }
            if (!nz) continue;

            for (int step = 0; step <= nu + 2; ++step) {
                apply_H_vec(&H, D1, D2, z_vec, hz_vec, acc64, acc128, mr);
                bool hz_zero = true;
                for (uint32_t idx = 0; idx < Nh; ++idx) if (hz_vec[idx]) { hz_zero = false; break; }
                if (hz_zero) break;
                memcpy(z_vec, hz_vec, Nh * sizeof(uint32_t));
            }

            if (z_vec[Nh - 1] != 0) {
                uint64_t inv_last = invmod(z_vec[Nh - 1], r);
                for (uint32_t idx = 0; idx < cs.N; ++idx) {
                    x_sol[idx] = (uint32_t)mulmod(z_vec[idx], inv_last, mr);
                }
                if (verify_core_solution(&cs, x_sol, mr)) {
                    wr.ok = true;
                    wr.k_rec = x_sol[cs.N - 1];
                    wr.attempts = att + 1;
                    break;
                }
            }
        }
        wr.eval_ms += (now_ms() - te0);
        pm_free(&P);
        if (wr.ok) {
            wr.wied_ms = now_ms() - t_all0;
            break;
        }
    }

    free(D1); free(D2); free(U_dense); free(V0); free(S_seq);
    free(z_vec); free(hz_vec); free(x_sol); free(acc64); free(acc128);
    free_hom_matrix(&H);
    free(cs.core_rows);
    return wr;
}

/* ============================================================================
 * 9. Paralel Çarpan Tabanı + Paralel H_c-Maskeli İlişki Toplama
 * ============================================================================ */
typedef struct {
    int tid;
    int n_threads;
    bool is_symy3;
    const CurveCtx *C;
    uint64_t seed;
    uint8_t *fb_ok;
    Fq2 *fb_aux;
    uint64_t t_start;
    uint64_t t_end;
} FbBuildJob;

static void *fb_build_worker(void *arg) {
    FbBuildJob *J = (FbBuildJob *)arg;
    const CurveCtx *C = J->C;
    Rng64 rng;
    rng_seed(&rng, J->seed ^ ((uint64_t)(J->tid + 1) * 0x9e3779b97f4a7c15ULL));

    if (!J->is_symy3) {
        for (uint64_t t = J->t_start; t < J->t_end; ++t) {
            uint64_t t3 = mulmod(mulmod(t, t, &C->mq), t, &C->mq);
            Fq2 rhs = fq2_add((Fq2){t3, 0}, C->Bp, C);
            Fq2 y;
            if (fq2_sqrt(rhs, C, &y) && !fq2_is_zero(y)) {
                J->fb_ok[t] = 1;
                J->fb_aux[t] = y;
            } else {
                J->fb_ok[t] = 0;
            }
        }
    } else {
        for (uint64_t t = J->t_start; t < J->t_end; ++t) {
            if (t == 0) { J->fb_ok[0] = 0; continue; }
            uint64_t t2 = mulmod(t, t, &C->mq);
            Fq2 rhs = fq2_sub((Fq2){t2, 0}, C->Bp, C);
            Fq2 x_can;
            if (fq2_cbrt_any(rhs, C, &rng, &x_can) && !fq2_is_zero(x_can)) {
                J->fb_ok[t] = 1;
                J->fb_aux[t] = fq2_inv(x_can, C);
            } else {
                J->fb_ok[t] = 0;
            }
        }
    }
    return NULL;
}

typedef struct {
    uint64_t xR_key;
    uint32_t c1, c2;
    uint32_t v1, v2, vt, rhs;
} RelCand;

typedef struct {
    int tid;
    bool is_symy3;
    const CurveCtx *C;
    Pt G;
    Pt Q;
    const int32_t *fb_col;
    const Fq2 *fb_aux;
    const uint64_t *inv_ints;
    uint64_t lam_pows[3];
    uint64_t seed;
    uint32_t target_total;
    _Atomic uint32_t *shared_found;
    RelCand *out_buf;
    uint32_t out_len;
    uint32_t out_cap;
    uint64_t steps;
    uint64_t hits;
} RelWorkerJob;

static void *rel_collect_worker(void *arg) {
    RelWorkerJob *J = (RelWorkerJob *)arg;
    const CurveCtx *C = J->C;
    Rng64 rng;
    rng_seed(&rng, J->seed);
    uint64_t half_q = (C->q - 1ULL) >> 1;

    uint64_t br_a[16], br_b[16];
    Pt br_pt[16];
    for (int h = 0; h < 16; ++h) {
        br_a[h] = rng_range_nz(&rng, C->r);
        br_b[h] = rng_range_nz(&rng, C->r);
        Pt base = pt_add(pt_mul(br_a[h], J->G, C), pt_mul(br_b[h], J->Q, C), C);
        Pt mask = pt_mul(C->r, pt_random(C, &rng), C);
        br_pt[h] = pt_add(base, mask, C);
    }

    uint64_t cur_a = rng_range_nz(&rng, C->r);
    uint64_t cur_b = rng_range_nz(&rng, C->r);
    Pt cur_R = pt_add(pt_add(pt_mul(cur_a, J->G, C), pt_mul(cur_b, J->Q, C), C),
                      pt_mul(C->r, pt_random(C, &rng), C), C);

    uint64_t A_s2[4][4], B_s2[4][4];
    Sol2 sols[24];
    uint64_t local_steps = 0, local_hits = 0;

    while (atomic_load_explicit(J->shared_found, memory_order_relaxed) < J->target_total) {
        local_steps++;
        uint32_t h_idx;
        if (cur_R.inf) {
            h_idx = (uint32_t)(local_steps & 15ULL);
        } else {
            h_idx = (uint32_t)((cur_R.x.c0 ^ (cur_R.x.c1 << 1) ^ cur_R.y.c0) & 15ULL);
        }
        cur_R = pt_add(cur_R, br_pt[h_idx], C);
        cur_a = mod_add(cur_a, br_a[h_idx], C->r);
        cur_b = mod_add(cur_b, br_b[h_idx], C->r);
        if (cur_R.inf) continue;

        /* Her 16384 adımda taze H_c-maskeli yeniden konumlandırma (döngü riskini sıfırlar) */
        if ((local_steps & 16383ULL) == 0) {
            cur_a = rng_range_nz(&rng, C->r);
            cur_b = rng_range_nz(&rng, C->r);
            cur_R = pt_add(pt_add(pt_mul(cur_a, J->G, C), pt_mul(cur_b, J->Q, C), C),
                           pt_mul(C->r, pt_random(C, &rng), C), C);
            if (cur_R.inf) continue;
        }

        if (!J->is_symy3) {
            eval_sym_s3_weil(cur_R.x, C, A_s2, B_s2);
            int ns = solve_bivar_bezout_fq(A_s2, B_s2, 2, J->inv_ints, &C->mq, &rng, sols);
            for (int si = 0; si < ns; ++si) {
                uint64_t r1 = sols[si].r1, r2 = sols[si].r2;
                uint64_t disc = mod_sub(mulmod(r1, r1, &C->mq), mulmod(4ULL % C->q, r2, &C->mq), C->q);
                uint64_t sd;
                if (!sqrt_mod_p(disc, &C->mq, &sd)) continue;
                uint64_t t1 = mulmod(mod_add(r1, sd, C->q), C->inv2, &C->mq);
                uint64_t t2 = mulmod(mod_sub(r1, sd, C->q), C->inv2, &C->mq);
                int32_t c1 = J->fb_col[t1], c2 = J->fb_col[t2];
                if (c1 < 0 || c2 < 0) continue;
                Pt P1p = { {t1, 0}, J->fb_aux[t1], false };
                Pt P2p = { {t2, 0}, J->fb_aux[t2], false };
                int s1_m = 0, s2_m = 0;
                for (int s1 = 1; s1 >= -1 && !s1_m; s1 -= 2) {
                    Pt Q1 = (s1 == 1) ? P1p : pt_neg(P1p, C);
                    for (int s2 = 1; s2 >= -1; s2 -= 2) {
                        Pt Q2 = (s2 == 1) ? P2p : pt_neg(P2p, C);
                        if (pt_eq(pt_add(Q1, Q2, C), cur_R)) {
                            s1_m = s1; s2_m = s2;
                            break;
                        }
                    }
                }
                if (s1_m != 0) {
                    if (J->out_len == J->out_cap) {
                        J->out_cap = (J->out_cap == 0) ? 1024 : (J->out_cap * 2);
                        J->out_buf = (RelCand *)realloc(J->out_buf, J->out_cap * sizeof(RelCand));
                    }
                    J->out_buf[J->out_len++] = (RelCand){
                        pack_xR(cur_R.x),
                        (uint32_t)c1, (uint32_t)c2,
                        (uint32_t)((s1_m == 1) ? 1ULL : (C->r - 1ULL)),
                        (uint32_t)((s2_m == 1) ? 1ULL : (C->r - 1ULL)),
                        (uint32_t)mod_neg(cur_b, C->r),
                        (uint32_t)cur_a
                    };
                    local_hits++;
                    atomic_fetch_add_explicit(J->shared_found, 1, memory_order_relaxed);
                    break;
                }
            }
        } else {
            eval_sym_y3_weil(cur_R.y, C, A_s2, B_s2);
            int ns = solve_bivar_bezout_fq(A_s2, B_s2, 3, J->inv_ints, &C->mq, &rng, sols);
            for (int si = 0; si < ns; ++si) {
                uint64_t r1 = sols[si].r1, r2 = sols[si].r2;
                uint64_t disc = mod_sub(mulmod(r1, r1, &C->mq), mulmod(4ULL % C->q, r2, &C->mq), C->q);
                uint64_t sd;
                if (!sqrt_mod_p(disc, &C->mq, &sd)) continue;
                uint64_t v1 = mulmod(mod_add(r1, sd, C->q), C->inv2, &C->mq);
                uint64_t v2 = mulmod(mod_sub(r1, sd, C->q), C->inv2, &C->mq);
                if (v1 == 0 || v2 == 0) continue;
                uint64_t t1, t2;
                int s1_sgn, s2_sgn;
                if (v1 <= half_q) { t1 = v1; s1_sgn = 1; } else { t1 = C->q - v1; s1_sgn = -1; }
                if (v2 <= half_q) { t2 = v2; s2_sgn = 1; } else { t2 = C->q - v2; s2_sgn = -1; }
                int32_t c1 = J->fb_col[t1], c2 = J->fb_col[t2];
                if (c1 < 0 || c2 < 0) continue;
                Fq2 x1_rec, x2_rec;
                if (!recover_x_radical_free((Fq2){v1, 0}, (Fq2){v2, 0}, cur_R.x, cur_R.y, C, &x1_rec, &x2_rec)) continue;
                Fq2 rat1 = fq2_mul(x1_rec, J->fb_aux[t1], C);
                int pw1 = -1;
                if (fq2_eq(rat1, (Fq2){1, 0})) pw1 = 0;
                else if (fq2_eq(rat1, C->zeta3)) pw1 = 1;
                else if (fq2_eq(rat1, C->zeta3_sq)) pw1 = 2;
                else continue;
                Fq2 rat2 = fq2_mul(x2_rec, J->fb_aux[t2], C);
                int pw2 = -1;
                if (fq2_eq(rat2, (Fq2){1, 0})) pw2 = 0;
                else if (fq2_eq(rat2, C->zeta3)) pw2 = 1;
                else if (fq2_eq(rat2, C->zeta3_sq)) pw2 = 2;
                else continue;

                uint64_t cf1 = (s1_sgn == 1) ? J->lam_pows[pw1] : mod_neg(J->lam_pows[pw1], C->r);
                uint64_t cf2 = (s2_sgn == 1) ? J->lam_pows[pw2] : mod_neg(J->lam_pows[pw2], C->r);
                if (J->out_len == J->out_cap) {
                    J->out_cap = (J->out_cap == 0) ? 1024 : (J->out_cap * 2);
                    J->out_buf = (RelCand *)realloc(J->out_buf, J->out_cap * sizeof(RelCand));
                }
                J->out_buf[J->out_len++] = (RelCand){
                    pack_xR(cur_R.x),
                    (uint32_t)c1, (uint32_t)c2,
                    (uint32_t)cf1, (uint32_t)cf2,
                    (uint32_t)mod_neg(cur_b, C->r),
                    (uint32_t)cur_a
                };
                local_hits++;
                atomic_fetch_add_explicit(J->shared_found, 1, memory_order_relaxed);
                break;
            }
        }
    }

    J->steps = local_steps;
    J->hits = local_hits;
    return NULL;
}

/* ============================================================================
 * 10. Uçtan Uca Çok-Çekirdekli G2 ECDLP Çözücüsü
 * ============================================================================ */
typedef struct {
    bool solved;
    uint64_t k_rec;
    bool verified_kG_eq_Q;
    uint32_t n_fb;
    uint64_t steps;
    uint32_t relations;
    double P_split;
    double fb_ms;
    double rel_ms;
    double core_prep_ms;
    double krylov_ms;
    double lingen_ms;
    double eval_ms;
    double wied_la_ms;
    double total_ms;
    uint32_t wied_core_N;
    uint32_t wied_core_M;
    int wied_attempts;
    int used_B;
    size_t mem_fb_bytes;
    size_t mem_rel_bytes;
    size_t mem_wied_bytes;
    size_t mem_total_bytes;
} SolveStats;

static SolveStats solve_g2_ecdlp_mt(
    bool is_symy3,
    const CurveCtx *C,
    Pt G,
    Pt Q,
    uint64_t seed,
    int n_threads,
    int block_B,
    bool use_par_spmv
) {
    SolveStats st;
    memset(&st, 0, sizeof(st));
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 16) n_threads = 16;

    uint64_t inv_ints[16];
    inv_ints[0] = 0;
    for (int i = 1; i < 16; ++i) inv_ints[i] = invmod((uint64_t)i, C->q);

    uint64_t lam_pows[3] = { 1ULL, C->lam % C->r, mulmod(C->lam, C->lam, &C->mr) };
    uint64_t half_q = (C->q - 1ULL) >> 1;

    /* 1. Paralel Çarpan Tabanı İnşası */
    double t_fb0 = now_ms();
    size_t fb_table_len = is_symy3 ? (size_t)(half_q + 1) : (size_t)C->q;
    uint8_t *fb_ok = (uint8_t *)malloc(fb_table_len);
    int32_t *fb_col = (int32_t *)malloc(fb_table_len * sizeof(int32_t));
    Fq2 *fb_aux = (Fq2 *)malloc(fb_table_len * sizeof(Fq2));

    if (n_threads == 1) {
        FbBuildJob job = { 0, 1, is_symy3, C, seed, fb_ok, fb_aux, 0, (uint64_t)fb_table_len };
        fb_build_worker(&job);
    } else {
        pthread_t th[16];
        FbBuildJob jobs[16];
        for (int t = 0; t < n_threads; ++t) {
            uint64_t lo = ((uint64_t)fb_table_len * (uint64_t)t) / (uint64_t)n_threads;
            uint64_t hi = ((uint64_t)fb_table_len * (uint64_t)(t + 1)) / (uint64_t)n_threads;
            jobs[t] = (FbBuildJob){ t, n_threads, is_symy3, C, seed, fb_ok, fb_aux, lo, hi };
            pthread_create(&th[t], NULL, fb_build_worker, &jobs[t]);
        }
        for (int t = 0; t < n_threads; ++t) pthread_join(th[t], NULL);
    }

    uint32_t n_fb = 0;
    for (size_t t = 0; t < fb_table_len; ++t) {
        if (fb_ok[t]) fb_col[t] = (int32_t)(n_fb++);
        else fb_col[t] = -1;
    }
    free(fb_ok);
    st.fb_ms = now_ms() - t_fb0;
    st.n_fb = n_fb;
    st.mem_fb_bytes = fb_table_len * (sizeof(int32_t) + sizeof(Fq2));

    /* 2. Paralel H_c-Maskeli İlişki Toplama + Deterministik Birleştirme + Block-Wiedemann LA */
    uint32_t n_vars = n_fb + 1;
    uint32_t target_col = n_fb;
    RowList rl;
    rl_init(&rl, n_fb + n_fb / 4 + 64);
    HashSet64 seen = hs_init(n_fb * 2 + 256);

    uint32_t batch_target = (uint32_t)((double)n_fb * 1.04) + 16;
    uint32_t batch_step = (n_fb / 25 > 16) ? (n_fb / 25) : 16;

    double t_rel_total = 0.0;
    double t_core_total = 0.0;
    double t_kry_total = 0.0;
    double t_lin_total = 0.0;
    double t_ev_total = 0.0;
    double t_wied_total = 0.0;
    uint64_t total_steps = 0, total_hits = 0;
    WiedResult last_wr;
    memset(&last_wr, 0, sizeof(last_wr));

    for (int round = 0; round < 16; ++round) {
        double tr0 = now_ms();
        while (rl.n_rows < batch_target) {
            uint32_t need = batch_target - rl.n_rows;
            uint32_t req = need + (need / 50) + (uint32_t)n_threads * 4;
            _Atomic uint32_t shared_found;
            atomic_store(&shared_found, 0);

            RelWorkerJob jobs[16];
            pthread_t th[16];
            for (int t = 0; t < n_threads; ++t) {
                memset(&jobs[t], 0, sizeof(RelWorkerJob));
                jobs[t].tid = t;
                jobs[t].is_symy3 = is_symy3;
                jobs[t].C = C;
                jobs[t].G = G;
                jobs[t].Q = Q;
                jobs[t].fb_col = fb_col;
                jobs[t].fb_aux = fb_aux;
                jobs[t].inv_ints = inv_ints;
                memcpy(jobs[t].lam_pows, lam_pows, sizeof(lam_pows));
                jobs[t].seed = seed ^ ((uint64_t)(t + 1) * 0x9e3779b97f4a7c15ULL)
                                    ^ ((uint64_t)(round * 31 + rl.n_rows + 1) * 0xbf58476d1ce4e5b9ULL);
                jobs[t].target_total = req;
                jobs[t].shared_found = &shared_found;
                jobs[t].out_cap = (req / (uint32_t)n_threads) + 64;
                jobs[t].out_buf = (RelCand *)malloc(jobs[t].out_cap * sizeof(RelCand));
            }
            if (n_threads == 1) {
                rel_collect_worker(&jobs[0]);
            } else {
                for (int t = 0; t < n_threads; ++t) {
                    pthread_create(&th[t], NULL, rel_collect_worker, &jobs[t]);
                }
                for (int t = 0; t < n_threads; ++t) pthread_join(th[t], NULL);
            }
            /* Deterministik birleştirme (tid = 0..n_threads-1 sırasıyla!) */
            for (int t = 0; t < n_threads; ++t) {
                total_steps += jobs[t].steps;
                total_hits += jobs[t].hits;
                for (uint32_t idx = 0; idx < jobs[t].out_len; ++idx) {
                    if (rl.n_rows >= batch_target) break;
                    const RelCand *rc = &jobs[t].out_buf[idx];
                    if (hs_insert(&seen, rc->xR_key)) {
                        rl_push(&rl, rc->c1, rc->v1, rc->c2, rc->v2, target_col, rc->vt, rc->rhs, C->r);
                    }
                }
                free(jobs[t].out_buf);
            }
        }
        t_rel_total += (now_ms() - tr0);

        last_wr = solve_linear_algebra(
            &rl, n_vars, &C->mr,
            seed + 9999ULL + (uint64_t)round * 131ULL,
            n_threads, block_B, use_par_spmv
        );
        t_core_total += last_wr.core_prep_ms;
        t_kry_total  += last_wr.krylov_ms;
        t_lin_total  += last_wr.lingen_ms;
        t_ev_total   += last_wr.eval_ms;
        t_wied_total += last_wr.wied_ms;

        if (last_wr.ok) {
            st.solved = true;
            st.k_rec = last_wr.k_rec;
            st.verified_kG_eq_Q = pt_eq(pt_mul(st.k_rec, G, C), Q);
            break;
        }
        batch_target += batch_step;
    }

    st.steps = total_steps;
    st.relations = rl.n_rows;
    st.P_split = (double)total_hits / (double)(total_steps ? total_steps : 1);
    st.rel_ms = t_rel_total;
    st.core_prep_ms = t_core_total;
    st.krylov_ms = t_kry_total;
    st.lingen_ms = t_lin_total;
    st.eval_ms = t_ev_total;
    st.wied_la_ms = t_wied_total;
    st.total_ms = st.fb_ms + st.rel_ms + st.core_prep_ms + st.wied_la_ms;
    st.wied_core_N = last_wr.core_N;
    st.wied_core_M = last_wr.core_M;
    st.wied_attempts = last_wr.attempts;
    st.used_B = last_wr.used_B;
    st.mem_rel_bytes = (size_t)rl.cap * sizeof(SparseRow) + (size_t)seen.cap * sizeof(uint64_t);
    st.mem_wied_bytes = last_wr.mem_wied_bytes;
    st.mem_total_bytes = st.mem_fb_bytes + st.mem_rel_bytes + st.mem_wied_bytes;

    free(fb_col); free(fb_aux); free(rl.rows); hs_free(&seen);
    return st;
}

/* ============================================================================
 * 11. Eğri Kurulumu, Profil Modu ve Ana Benchmark
 * ============================================================================ */
typedef struct {
    const char *id;
    const char *family;
    uint64_t q;
    uint64_t delta;
    uint64_t Bp0, Bp1;
    uint64_t r;
    uint64_t c_cof;
    int ord_bits;
} CurveSpec;

static void init_curve_and_G(const CurveSpec *sp, CurveCtx *C, Pt *G_out) {
    memset(C, 0, sizeof(*C));
    C->q = sp->q;
    C->mq = modctx_init(sp->q);
    C->delta = sp->delta % sp->q;
    C->inv2 = (sp->q + 1ULL) >> 1;
    C->Bp = (Fq2){ sp->Bp0 % sp->q, sp->Bp1 % sp->q };
    C->r = sp->r;
    C->mr = modctx_init(sp->r);
    C->c_cof = sp->c_cof;

    uint64_t z3 = 0;
    for (uint64_t a = 2; a < sp->q; ++a) {
        uint64_t cand = powmod(a, (sp->q - 1ULL) / 3ULL, &C->mq);
        if (cand != 1ULL) { z3 = cand; break; }
    }
    C->zeta3 = (Fq2){ z3, 0 };
    C->zeta3_sq = fq2_sq(C->zeta3, C);

    Rng64 rng;
    rng_seed(&rng, 7000ULL + sp->q);
    Pt G;
    for (;;) {
        Pt P = pt_random(C, &rng);
        G = pt_mul(C->c_cof, P, C);
        if (!G.inf && pt_mul(C->r, G, C).inf) break;
    }

    Pt phiG = { fq2_mul(C->zeta3, G.x, C), G.y, false };
    uint64_t lam = 0;
    for (uint64_t a = 2; a < C->r; ++a) {
        uint64_t cand = powmod(a, (C->r - 1ULL) / 3ULL, &C->mr);
        if (cand != 1ULL) {
            if (pt_eq(pt_mul(cand, G, C), phiG)) { lam = cand; break; }
            uint64_t cand2 = mulmod(cand, cand, &C->mr);
            if (pt_eq(pt_mul(cand2, G, C), phiG)) { lam = cand2; break; }
        }
    }
    if (lam == 0 || !pt_on_curve(G, C)) {
        fprintf(stderr, "HATA: %s icin G veya lam bulunamadi!\n", sp->id);
        exit(1);
    }
    C->lam = lam;
    *G_out = G;
}

static const CurveSpec SUITE[] = {
    { "BLS381type_q50131",  "BLS12-381-tipi B'=4(1+u)",   50131,  50130,      4,      4,  1773613,  1417, 32 },
    { "BLS381type_q80347",  "BLS12-381-tipi B'=4(1+u)",   80347,  80346,      4,      4,  1014877,  6361, 33 },
    { "BN254type_q120091",  "BN254-tipi B'=3/(9+u)",     120091, 120090,  10252,  92265,  2262937,  6373, 34 },
    { "BLS381type_q165379", "BLS12-381-tipi B'=4(1+u)",  165379, 165378,      4,      4,  2274469, 12025, 35 },
    { "BLS381type_q230683", "BLS12-381-tipi B'=4(1+u)",  230683, 230682,      4,      4,  3631633, 14653, 36 },
};
static const int N_SUITE = (int)(sizeof(SUITE) / sizeof(SUITE[0]));

int main(int argc, char **argv) {
    int n_threads = 8;
    int block_B = 4;
    bool use_par_spmv = false;
    uint64_t max_q = 300000ULL;
    uint64_t only_q = 0;
    bool profile_la = false;
    bool scale_threads = false;
    const char *json_path = "metrics.json";

    for (int i = 1; i < argc; ++i) {
        if ((strcmp(argv[i], "-t") == 0 || strcmp(argv[i], "--threads") == 0) && i + 1 < argc) {
            n_threads = atoi(argv[++i]);
        } else if ((strcmp(argv[i], "-B") == 0 || strcmp(argv[i], "--block") == 0) && i + 1 < argc) {
            block_B = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--la-mode") == 0 && i + 1 < argc) {
            const char *m = argv[++i];
            use_par_spmv = (strcmp(m, "par_spmv") == 0);
        } else if (strcmp(argv[i], "--max-q") == 0 && i + 1 < argc) {
            max_q = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--only-q") == 0 && i + 1 < argc) {
            only_q = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--profile-la") == 0) {
            profile_la = true;
        } else if (strcmp(argv[i], "--scale-threads") == 0) {
            scale_threads = true;
        } else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) {
            json_path = argv[++i];
        }
    }

    /* Hızlı LA profil modu: q=50,131 üzerinde par_spmv vs BW(B=2,4,8) ölç */
    if (profile_la) {
        const CurveSpec *sp = &SUITE[0];
        CurveCtx C; Pt G;
        init_curve_and_G(sp, &C, &G);
        char tag[128], hex[65];
        snprintf(tag, sizeof(tag), "YOL2_PROFILE|%s", sp->id);
        uint64_t k_star = sha256_to_mod(tag, C.r - 2ULL, hex) + 1ULL;
        Pt Q = pt_mul(k_star, G, &C);

        printf("=== LA PROFILI (%s, q=%llu, t=%d) ===\n", sp->id, (unsigned long long)sp->q, n_threads);
        struct { const char *lbl; bool par; int B; } cfgs[] = {
            { "par_spmv(B=1)", true,  1 },
            { "BW(B=2)",       false, 2 },
            { "BW(B=4)",       false, 4 },
            { "BW(B=8)",       false, 8 },
        };
        for (int ci = 0; ci < 4; ++ci) {
            SolveStats sg = solve_g2_ecdlp_mt(false, &C, G, Q, 11000ULL + sp->q, n_threads, cfgs[ci].B, cfgs[ci].par);
            SolveStats sy = solve_g2_ecdlp_mt(true,  &C, G, Q, 21000ULL + sp->q, n_threads, cfgs[ci].B, cfgs[ci].par);
            if (!sg.solved || !sg.verified_kG_eq_Q || sg.k_rec != k_star ||
                !sy.solved || !sy.verified_kG_eq_Q || sy.k_rec != k_star) {
                fprintf(stderr, "PROFIL HATA (%s)!\n", cfgs[ci].lbl);
                return 2;
            }
            printf("%-14s | Gaudry LA=%7.1f ms (Kry=%6.1f Lin=%5.1f Ev=%6.1f) E2E=%7.1f | "
                   "SymY3 LA=%6.1f ms (Kry=%5.1f Lin=%4.1f Ev=%5.1f) E2E=%6.1f | E2E=%.2fx\n",
                   cfgs[ci].lbl,
                   sg.wied_la_ms, sg.krylov_ms, sg.lingen_ms, sg.eval_ms, sg.total_ms,
                   sy.wied_la_ms, sy.krylov_ms, sy.lingen_ms, sy.eval_ms, sy.total_ms,
                   sg.total_ms / sy.total_ms);
        }
        return 0;
    }

    FILE *jf = fopen(json_path, "w");
    if (!jf) { perror("fopen json"); return 1; }

    double t_all0 = now_ms();
    printf("=================================================================================================================\n");
    printf("YOL 2 — ÇOK-ÇEKİRDEKLİ C11/arm64 G2 MOTORU (pthreads -t %d | %s B=%d | SHA-256 Ekili-Olmayan)\n",
           n_threads, use_par_spmv ? "par_spmv" : "Block-Wiedemann", use_par_spmv ? 1 : block_B);
    printf("=================================================================================================================\n");
    printf("%-18s | %6s | %11s | %13s | %16s | %16s | %9s\n",
           "Egri", "q", "FB_x -> FB_y", "Rel ms (G/Y)", "BW-LA ms (G/Y)", "E2E ms (G/Y)", "E2E Hiz");
    printf("-----------------------------------------------------------------------------------------------------------------\n");
    fflush(stdout);

    fprintf(jf, "{\n");
    fprintf(jf, "  \"motor\": \"C11/arm64 pthreads + Coppersmith Block-Wiedemann (PM-Basis + 2-Prime 55/57-bit Montgomery NTT)\",\n");
    fprintf(jf, "  \"threads\": %d,\n", n_threads);
    fprintf(jf, "  \"la_mode\": \"%s\",\n", use_par_spmv ? "par_spmv" : "block_wiedemann");
    fprintf(jf, "  \"block_B\": %d,\n", use_par_spmv ? 1 : block_B);

    /* İsteğe bağlı: 1 vs 4 vs 8 çekirdek paralel ölçeklenme tablosu (q=50,131 üzerinde) */
    fprintf(jf, "  \"thread_scaling\": [\n");
    if (scale_threads) {
        const CurveSpec *sp = &SUITE[0];
        CurveCtx C; Pt G;
        init_curve_and_G(sp, &C, &G);
        char tag[128], hex[65];
        snprintf(tag, sizeof(tag), "YOL2_SCALE_UNPLANTED|%s", sp->id);
        uint64_t k_star = sha256_to_mod(tag, C.r - 2ULL, hex) + 1ULL;
        Pt Q = pt_mul(k_star, G, &C);
        int t_list[3] = { 1, 4, 8 };
        double g_t1 = 0.0, y_t1 = 0.0;
        for (int ti = 0; ti < 3; ++ti) {
            int nt = t_list[ti];
            SolveStats sg = solve_g2_ecdlp_mt(false, &C, G, Q, 30000ULL + sp->q, nt, block_B, use_par_spmv);
            SolveStats sy = solve_g2_ecdlp_mt(true,  &C, G, Q, 40000ULL + sp->q, nt, block_B, use_par_spmv);
            if (!sg.solved || !sg.verified_kG_eq_Q || sg.k_rec != k_star ||
                !sy.solved || !sy.verified_kG_eq_Q || sy.k_rec != k_star) {
                fprintf(stderr, "KRITIK HATA: thread_scaling t=%d basarisiz!\n", nt);
                return 2;
            }
            if (ti == 0) { g_t1 = sg.total_ms; y_t1 = sy.total_ms; }
            fprintf(jf,
                "    %s{\"curve\": \"%s\", \"q\": %llu, \"threads\": %d, \"block_B\": %d, \"k_star\": %llu, \"verified\": true, "
                "\"Gaudry_rel_ms\": %.2f, \"Gaudry_la_ms\": %.2f, \"Gaudry_total_ms\": %.2f, \"Gaudry_parallel_speedup\": %.2f, "
                "\"SymY3_rel_ms\": %.2f, \"SymY3_la_ms\": %.2f, \"SymY3_total_ms\": %.2f, \"SymY3_parallel_speedup\": %.2f, "
                "\"e2e_alg_speedup\": %.2f}\n",
                (ti > 0 ? "," : ""), sp->id, (unsigned long long)sp->q, nt, block_B, (unsigned long long)k_star,
                sg.rel_ms, sg.wied_la_ms, sg.total_ms, g_t1 / sg.total_ms,
                sy.rel_ms, sy.wied_la_ms, sy.total_ms, y_t1 / sy.total_ms,
                sg.total_ms / sy.total_ms
            );
            printf("[SCALE q=%llu t=%d] Gaudry=%7.1f ms (%.2fx) | SymY3=%6.1f ms (%.2fx) | Alg=%.2fx\n",
                   (unsigned long long)sp->q, nt,
                   sg.total_ms, g_t1 / sg.total_ms,
                   sy.total_ms, y_t1 / sy.total_ms,
                   sg.total_ms / sy.total_ms);
            fflush(stdout);
        }
        printf("-----------------------------------------------------------------------------------------------------------------\n");
    }
    fprintf(jf, "  ],\n");

    /* Ana büyük ölçekleme serisi: q = 50,131 -> 80,347 -> 120,091 -> 165,379 */
    fprintf(jf, "  \"sonuclar\": [\n");
    bool first_curve = true;
    for (int ci = 0; ci < N_SUITE; ++ci) {
        const CurveSpec *sp = &SUITE[ci];
        if (only_q > 0 && sp->q != only_q) continue;
        if (sp->q > max_q) continue;

        CurveCtx C; Pt G;
        init_curve_and_G(sp, &C, &G);

        char tag[128], sha_hex[65];
        snprintf(tag, sizeof(tag), "YOL2_G2_MT_BW_UNPLANTED|%s|t=0", sp->id);
        uint64_t k_star = sha256_to_mod(tag, C.r - 2ULL, sha_hex) + 1ULL;
        Pt Q = pt_mul(k_star, G, &C);

        SolveStats sg = solve_g2_ecdlp_mt(false, &C, G, Q, 10000ULL + 31ULL * sp->q, n_threads, block_B, use_par_spmv);
        SolveStats sy = solve_g2_ecdlp_mt(true,  &C, G, Q, 20000ULL + 31ULL * sp->q, n_threads, block_B, use_par_spmv);

        if (!sg.solved || !sg.verified_kG_eq_Q || sg.k_rec != k_star) {
            fprintf(stderr, "KRITIK HATA: Gaudry %s basarisiz! (rec=%llu vs star=%llu)\n",
                    sp->id, (unsigned long long)sg.k_rec, (unsigned long long)k_star);
            return 2;
        }
        if (!sy.solved || !sy.verified_kG_eq_Q || sy.k_rec != k_star) {
            fprintf(stderr, "KRITIK HATA: SymY3 %s basarisiz! (rec=%llu vs star=%llu)\n",
                    sp->id, (unsigned long long)sy.k_rec, (unsigned long long)k_star);
            return 3;
        }

        double fb_comp = (double)sg.n_fb / (double)sy.n_fb;
        double rel_sp  = sg.rel_ms / (sy.rel_ms > 1e-6 ? sy.rel_ms : 1e-6);
        double la_sp   = sg.wied_la_ms / (sy.wied_la_ms > 1e-6 ? sy.wied_la_ms : 1e-6);
        double e2e_sp  = sg.total_ms / (sy.total_ms > 1e-6 ? sy.total_ms : 1e-6);
        double mem_red = (double)sg.mem_total_bytes / (double)(sy.mem_total_bytes ? sy.mem_total_bytes : 1);

        if (!first_curve) fprintf(jf, ",\n");
        first_curve = false;
        fprintf(jf,
            "    {\n"
            "      \"id\": \"%s\", \"family\": \"%s\",\n"
            "      \"q\": %llu, \"r\": %llu, \"c\": %llu, \"ord_E_fq2\": %llu, \"ord_bits\": %d,\n"
            "      \"Bp\": [%llu, %llu],\n"
            "      \"sha256_tag\": \"%s\", \"sha256_hex\": \"%s\", \"k_star\": %llu, \"verified_kG_eq_Q\": true,\n"
            "      \"Gaudry\": {\"n_fb\": %u, \"steps\": %llu, \"rels\": %u, \"P_split\": %.4f, "
            "\"fb_ms\": %.2f, \"rel_ms\": %.2f, \"core_prep_ms\": %.2f, "
            "\"krylov_ms\": %.2f, \"lingen_ms\": %.2f, \"eval_ms\": %.2f, \"wied_la_ms\": %.2f, \"total_ms\": %.2f, "
            "\"core_N\": %u, \"core_M\": %u, \"attempts\": %d, \"block_B\": %d, \"mem_total_bytes\": %zu},\n"
            "      \"SymY3\": {\"n_fb\": %u, \"steps\": %llu, \"rels\": %u, \"P_split\": %.4f, "
            "\"fb_ms\": %.2f, \"rel_ms\": %.2f, \"core_prep_ms\": %.2f, "
            "\"krylov_ms\": %.2f, \"lingen_ms\": %.2f, \"eval_ms\": %.2f, \"wied_la_ms\": %.2f, \"total_ms\": %.2f, "
            "\"core_N\": %u, \"core_M\": %u, \"attempts\": %d, \"block_B\": %d, \"mem_total_bytes\": %zu},\n"
            "      \"ozet\": {\"fb_compression\": %.3f, \"rel_speedup\": %.2f, \"wied_la_speedup\": %.2f, "
            "\"e2e_speedup\": %.2f, \"mem_reduction\": %.2f}\n"
            "    }",
            sp->id, sp->family,
            (unsigned long long)sp->q, (unsigned long long)sp->r, (unsigned long long)sp->c_cof,
            (unsigned long long)(sp->r * sp->c_cof), sp->ord_bits,
            (unsigned long long)sp->Bp0, (unsigned long long)sp->Bp1,
            tag, sha_hex, (unsigned long long)k_star,
            sg.n_fb, (unsigned long long)sg.steps, sg.relations, sg.P_split,
            sg.fb_ms, sg.rel_ms, sg.core_prep_ms,
            sg.krylov_ms, sg.lingen_ms, sg.eval_ms, sg.wied_la_ms, sg.total_ms,
            sg.wied_core_N, sg.wied_core_M, sg.wied_attempts, sg.used_B, sg.mem_total_bytes,
            sy.n_fb, (unsigned long long)sy.steps, sy.relations, sy.P_split,
            sy.fb_ms, sy.rel_ms, sy.core_prep_ms,
            sy.krylov_ms, sy.lingen_ms, sy.eval_ms, sy.wied_la_ms, sy.total_ms,
            sy.wied_core_N, sy.wied_core_M, sy.wied_attempts, sy.used_B, sy.mem_total_bytes,
            fb_comp, rel_sp, la_sp, e2e_sp, mem_red
        );

        printf("%-18s | %6llu | %5u->%-5u| %6.1f/%-6.1f | %7.1f/%-7.1f  | %7.1f/%-7.1f  | %5.2fx  [LA:%5.2fx MEM:%.2fx]\n",
               sp->id, (unsigned long long)sp->q, sg.n_fb, sy.n_fb,
               sg.rel_ms, sy.rel_ms, sg.wied_la_ms, sy.wied_la_ms, sg.total_ms, sy.total_ms,
               e2e_sp, la_sp, mem_red);
        fflush(stdout);
    }

    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    double total_sec = (now_ms() - t_all0) / 1000.0;
    fprintf(jf, "\n  ],\n  \"toplam_sure_sn\": %.3f,\n  \"max_rss_bytes\": %ld\n}\n",
            total_sec, ru.ru_maxrss);
    fclose(jf);

    printf("-----------------------------------------------------------------------------------------------------------------\n");
    printf("[TAMAM] Tüm ekili-olmayan SHA-256 hedefler [k_rec]G == Q ile %%100 doğrulandı! (%.3f sn, MaxRSS=%.2f MB)\n",
           total_sec, (double)ru.ru_maxrss / (1024.0 * 1024.0));
    printf("[JSON] %s\n", json_path);
    return 0;
}
