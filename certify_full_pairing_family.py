#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
Bit-Exact Certification Suite for Standard j = 0 Pairing-Friendly Curves:
Skew-Hermitian / Order-4 Skew-Galois Rank-12 Collapse and Universal Y_3 / Radical-Free Recovery.

Certified curves:
  1. BN254     (Ethereum EIP-196/197, 254-bit p, k=12, F_{p^2}=F_p[u]/(u^2+1), D-type B'=3/(9+u))
  2. BLS12-381 (IETF / Zcash / Eth2, 381-bit p, k=12, F_{p^2}=F_p[u]/(u^2+1), M-type B'=4(1+u))
  3. BLS12-377 (Zexe / Aleo / Arkworks, 377-bit p, p==1 mod 4, k=12, F_{p^2}=F_p[u]/(u^2+5), D-type B'=1/u)
  4. BW6-761   (El Housni-Guillevic Celo/Aleo 2-chain, 761-bit p, k=6 -> native G2 over F_p: y^2=x^3+4
                prime-field n=1 analysis + 761-bit F_{p^2} sextic twist comparison certification)
  5. BLS24-315 (El Housni-Guillevic / gnark, 315-bit p, k=24, G2 \subset E'(F_{p^4}):
                F_{p^4}=F_p[w]/(w^4+13), D-type B'=1/w — dual-layer F_{p^4}/F_{p^2} (involution
                Frob_{p^2}, Rank 52->15->12) AND F_{p^4}/F_p (order-4 Frob_p, 6-pair symmetric-swap
                Skew-Galois Rank 15->12, F_p-coordinate ranks [36,36,36,39]->[36,36,36,36]).

Usage:
  python3 certify_full_pairing_family.py
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import time
from typing import Dict, List, Optional, Tuple

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(OUT_DIR, "full_pairing_family_cert.json")

Fq2 = Tuple[int, int]
PtFq2 = Optional[Tuple[Fq2, Fq2]]
Fq4 = Tuple[int, int, int, int]
PtFq4 = Optional[Tuple[Fq4, Fq4]]


# ==============================================================================
# 1. Temel Sayı Teorisi (Tonelli-Shanks, Deterministik SHA-256, Gauss Rank)
# ==============================================================================
def sha256_int(tag: str, mod_n: int) -> int:
    h1 = hashlib.sha256((tag + "|0").encode("utf-8")).digest()
    h2 = hashlib.sha256((tag + "|1").encode("utf-8")).digest()
    h3 = hashlib.sha256((tag + "|2").encode("utf-8")).digest()
    return int.from_bytes(h1 + h2 + h3, "big") % mod_n


def sqrt_mod_p(a: int, p: int) -> Optional[int]:
    """Hem p == 3 (mod 4) hem p == 1 (mod 4) için genel Tonelli-Shanks karekök."""
    a %= p
    if a == 0:
        return 0
    if (p & 3) == 3:
        r = pow(a, (p + 1) >> 2, p)
        return r if (r * r) % p == a else None
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    q_odd = p - 1
    s = 0
    while (q_odd & 1) == 0:
        q_odd >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q_odd, p)
    t = pow(a, q_odd, p)
    r = pow(a, (q_odd + 1) >> 1, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_cube_root_of_unity_mod_p(p: int) -> int:
    for a in range(2, 200):
        z = pow(a, (p - 1) // 3, p)
        if z != 1:
            assert (z * z + z + 1) % p == 0
            return z
    raise RuntimeError("zeta_3 bulunamadı!")


def matrix_rank_mod_p(mat: List[List[int]], p: int) -> int:
    rows = len(mat)
    cols = len(mat[0])
    m = [[v % p for v in row] for row in mat]
    r_piv = 0
    for c in range(cols):
        piv = -1
        for r in range(r_piv, rows):
            if m[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != r_piv:
            m[r_piv], m[piv] = m[piv], m[r_piv]
        inv_pv = pow(m[r_piv][c], -1, p)
        prow = m[r_piv]
        for j in range(c, cols):
            prow[j] = (prow[j] * inv_pv) % p
        for r in range(r_piv + 1, rows):
            rrow = m[r]
            fac = rrow[c]
            if fac:
                for j in range(c, cols):
                    rrow[j] = (rrow[j] - fac * prow[j]) % p
        r_piv += 1
        if r_piv == rows:
            break
    return r_piv


# ==============================================================================
# 2. Genel F_{p^2} = F_p[u]/(u^2 - delta) ve E'(F_{p^2}) Aritmetiği
# ==============================================================================
class Fp2Ctx:
    def __init__(self, p: int, delta: int):
        self.p = p
        self.delta = delta % p
        self.inv2 = (p + 1) >> 1
        assert pow(self.delta, (p - 1) >> 1, p) == p - 1, "delta kuadratik kalan-olmayan değil!"

    def add(self, a: Fq2, b: Fq2) -> Fq2:
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def sub(self, a: Fq2, b: Fq2) -> Fq2:
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def neg(self, a: Fq2) -> Fq2:
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p)

    def conj(self, a: Fq2) -> Fq2:
        """Frobenius z^p: u^p = (u^2)^((p-1)/2)*u = delta^((p-1)/2)*u = -u."""
        p = self.p
        return (a[0] % p, (-a[1]) % p)

    def scale(self, c: int, a: Fq2) -> Fq2:
        p = self.p
        c %= p
        return ((c * a[0]) % p, (c * a[1]) % p)

    def mul(self, a: Fq2, b: Fq2) -> Fq2:
        p = self.p
        return (
            (a[0] * b[0] + self.delta * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p,
        )

    def sq(self, a: Fq2) -> Fq2:
        p = self.p
        return (
            (a[0] * a[0] + self.delta * a[1] * a[1]) % p,
            (2 * a[0] * a[1]) % p,
        )

    def norm(self, a: Fq2) -> int:
        p = self.p
        return (a[0] * a[0] - self.delta * a[1] * a[1]) % p

    def inv(self, a: Fq2) -> Fq2:
        p = self.p
        inv_n = pow(self.norm(a), -1, p)
        return ((a[0] * inv_n) % p, ((-a[1]) * inv_n) % p)

    def pow(self, a: Fq2, e: int) -> Fq2:
        res: Fq2 = (1, 0)
        b = a
        while e > 0:
            if e & 1:
                res = self.mul(res, b)
            e >>= 1
            if e > 0:
                b = self.sq(b)
        return res

    def sqrt(self, z: Fq2) -> Optional[Fq2]:
        p = self.p
        z0, z1 = z[0] % p, z[1] % p
        if z0 == 0 and z1 == 0:
            return (0, 0)
        if z1 == 0:
            s0 = sqrt_mod_p(z0, p)
            if s0 is not None:
                return (s0, 0)
            s1 = sqrt_mod_p((z0 * pow(self.delta, -1, p)) % p, p)
            return (0, s1) if s1 is not None else None
        sn = sqrt_mod_p(self.norm((z0, z1)), p)
        if sn is None:
            return None
        for sgn in (1, -1):
            u_sq = ((z0 + sgn * sn) * self.inv2) % p
            u_v = sqrt_mod_p(u_sq, p)
            if u_v is not None and u_v != 0:
                v_v = (z1 * pow(2 * u_v, -1, p)) % p
                cand = (u_v, v_v)
                if self.sq(cand) == (z0, z1):
                    return cand
        return None

    def ec_on(self, P: PtFq2, Bp: Fq2) -> bool:
        if P is None:
            return True
        x, y = P
        return self.sq(y) == self.add(self.mul(self.sq(x), x), Bp)

    def ec_neg(self, P: PtFq2) -> PtFq2:
        return None if P is None else (P[0], self.neg(P[1]))

    def ec_add(self, P: PtFq2, Q: PtFq2) -> PtFq2:
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if self.add(y1, y2) == (0, 0):
                return None
            lam = self.mul(self.scale(3, self.sq(x1)), self.inv(self.add(y1, y1)))
        else:
            lam = self.mul(self.sub(y2, y1), self.inv(self.sub(x2, x1)))
        x3 = self.sub(self.sub(self.sq(lam), x1), x2)
        y3 = self.sub(self.mul(lam, self.sub(x1, x3)), y1)
        return (x3, y3)

    def ec_mul(self, k: int, P: PtFq2) -> PtFq2:
        if k == 0 or P is None:
            return None
        if k < 0:
            P = self.ec_neg(P)
            k = -k
        res: PtFq2 = None
        addend: PtFq2 = P
        while k > 0:
            if k & 1:
                res = self.ec_add(res, addend)
            k >>= 1
            if k > 0:
                addend = self.ec_add(addend, addend)
        return res

    def random_pt(self, tag: str, Bp: Fq2) -> Tuple[Fq2, Fq2]:
        ctr = 0
        while True:
            x = (sha256_int(f"{tag}|x0|{ctr}", self.p), sha256_int(f"{tag}|x1|{ctr}", self.p))
            y = self.sqrt(self.add(self.mul(self.sq(x), x), Bp))
            if y is not None and y != (0, 0):
                if ctr & 1:
                    y = self.neg(y)
                return (x, y)
            ctr += 1

    def matrix_rank_fp2(self, mat: List[List[Fq2]]) -> int:
        rows = len(mat)
        cols = len(mat[0])
        m = [list(row) for row in mat]
        r_piv = 0
        for c in range(cols):
            piv = -1
            for r in range(r_piv, rows):
                if m[r][c] != (0, 0):
                    piv = r
                    break
            if piv == -1:
                continue
            if piv != r_piv:
                m[r_piv], m[piv] = m[piv], m[r_piv]
            inv_pv = self.inv(m[r_piv][c])
            prow = m[r_piv]
            for j in range(c, cols):
                prow[j] = self.mul(prow[j], inv_pv)
            for r in range(r_piv + 1, rows):
                rrow = m[r]
                fac = rrow[c]
                if fac != (0, 0):
                    for j in range(c, cols):
                        rrow[j] = self.sub(rrow[j], self.mul(fac, prow[j]))
            r_piv += 1
            if r_piv == rows:
                break
        return r_piv


# ==============================================================================
# 3. Genel F_{p^4} = F_p[w]/(w^4 - gamma) ve Kule F_{p^2} = F_p[u]/(u^2 - gamma)
# ==============================================================================
class Fp4Ctx:
    """F_{p^4} = F_p[w]/(w^4 - gamma), u = w^2 => F_{p^2} = F_p[u]/(u^2 - gamma)."""

    def __init__(self, p: int, gamma: int):
        self.p = p
        self.gamma = gamma % p
        self.fp2 = Fp2Ctx(p, self.gamma)
        # w^p = c_w * w (w^4 = gamma => w^p = gamma^((p-1)/4) * w, p == 1 mod 4!)
        assert p % 4 == 1
        self.wp_coeff = pow(self.gamma, (p - 1) // 4, p)
        self.wp2_coeff = (self.wp_coeff * self.wp_coeff) % p
        self.wp3_coeff = (self.wp2_coeff * self.wp_coeff) % p
        assert self.wp2_coeff == p - 1, "w^2 = u kuadratik kalan-olmayan değil!"

    def add(self, a: Fq4, b: Fq4) -> Fq4:
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2]) % p, (a[3] + b[3]) % p)

    def sub(self, a: Fq4, b: Fq4) -> Fq4:
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p, (a[2] - b[2]) % p, (a[3] - b[3]) % p)

    def neg(self, a: Fq4) -> Fq4:
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p, (-a[2]) % p, (-a[3]) % p)

    def scale(self, c: int, a: Fq4) -> Fq4:
        p = self.p
        c %= p
        return ((c * a[0]) % p, (c * a[1]) % p, (c * a[2]) % p, (c * a[3]) % p)

    def mul(self, a: Fq4, b: Fq4) -> Fq4:
        p, g = self.p, self.gamma
        c0 = (a[0] * b[0] + g * (a[1] * b[3] + a[2] * b[2] + a[3] * b[1])) % p
        c1 = (a[0] * b[1] + a[1] * b[0] + g * (a[2] * b[3] + a[3] * b[2])) % p
        c2 = (a[0] * b[2] + a[1] * b[1] + a[2] * b[0] + g * (a[3] * b[3])) % p
        c3 = (a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0]) % p
        return (c0, c1, c2, c3)

    def sq(self, a: Fq4) -> Fq4:
        return self.mul(a, a)

    def frob1(self, a: Fq4) -> Fq4:
        """p-Frobenius (mertebe 4): w -> wp_coeff * w."""
        p = self.p
        return (
            a[0] % p,
            (a[1] * self.wp_coeff) % p,
            (a[2] * self.wp2_coeff) % p,
            (a[3] * self.wp3_coeff) % p,
        )

    def frob2(self, a: Fq4) -> Fq4:
        """p^2-Frobenius (involüsyon, Fix = F_{p^2}): w -> -w, w^2 -> w^2, w^3 -> -w^3."""
        p = self.p
        return (a[0] % p, (-a[1]) % p, a[2] % p, (-a[3]) % p)

    def to_fp2_pair(self, a: Fq4) -> Tuple[Fq2, Fq2]:
        """a = (a0 + a2*u) + (a1 + a3*u)*w in F_{p^2}[w]/(w^2 - u)."""
        return ((a[0], a[2]), (a[1], a[3]))

    def from_fp2_pair(self, z0: Fq2, z1: Fq2) -> Fq4:
        return (z0[0], z1[0], z0[1], z1[1])

    def inv(self, a: Fq4) -> Fq4:
        # Kule tersi: a = z0 + z1*w, N_{4/2}(a) = z0^2 - u*z1^2 in F_{p^2}
        z0, z1 = self.to_fp2_pair(a)
        u_fp2: Fq2 = (0, 1)
        norm2 = self.fp2.sub(self.fp2.sq(z0), self.fp2.mul(u_fp2, self.fp2.sq(z1)))
        inv_n2 = self.fp2.inv(norm2)
        return self.from_fp2_pair(self.fp2.mul(z0, inv_n2), self.fp2.mul(self.fp2.neg(z1), inv_n2))

    def pow(self, a: Fq4, e: int) -> Fq4:
        res: Fq4 = (1, 0, 0, 0)
        b = a
        while e > 0:
            if e & 1:
                res = self.mul(res, b)
            e >>= 1
            if e > 0:
                b = self.sq(b)
        return res

    def sqrt(self, a: Fq4) -> Optional[Fq4]:
        """Kule karekökü: F_{p^4} = F_{p^2}[w]/(w^2 - u) üzerinde genel kuadratik kök."""
        if a == (0, 0, 0, 0):
            return (0, 0, 0, 0)
        z0, z1 = self.to_fp2_pair(a)
        u_fp2: Fq2 = (0, 1)
        if z1 == (0, 0):
            s0 = self.fp2.sqrt(z0)
            if s0 is not None:
                return self.from_fp2_pair(s0, (0, 0))
            s1 = self.fp2.sqrt(self.fp2.mul(z0, self.fp2.inv(u_fp2)))
            return self.from_fp2_pair((0, 0), s1) if s1 is not None else None
        norm2 = self.fp2.sub(self.fp2.sq(z0), self.fp2.mul(u_fp2, self.fp2.sq(z1)))
        sn = self.fp2.sqrt(norm2)
        if sn is None:
            return None
        inv2_fp2: Fq2 = (self.fp2.inv2, 0)
        for sgn in (1, -1):
            term = self.fp2.add(z0, sn) if sgn == 1 else self.fp2.sub(z0, sn)
            a0_sq = self.fp2.mul(term, inv2_fp2)
            a0 = self.fp2.sqrt(a0_sq)
            if a0 is not None and a0 != (0, 0):
                a1 = self.fp2.mul(z1, self.fp2.inv(self.fp2.add(a0, a0)))
                cand = self.from_fp2_pair(a0, a1)
                if self.sq(cand) == a:
                    return cand
        return None

    def ec_on(self, P: PtFq4, Bp: Fq4) -> bool:
        if P is None:
            return True
        x, y = P
        return self.sq(y) == self.add(self.mul(self.sq(x), x), Bp)

    def ec_neg(self, P: PtFq4) -> PtFq4:
        return None if P is None else (P[0], self.neg(P[1]))

    def ec_add(self, P: PtFq4, Q: PtFq4) -> PtFq4:
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if self.add(y1, y2) == (0, 0, 0, 0):
                return None
            lam = self.mul(self.scale(3, self.sq(x1)), self.inv(self.add(y1, y1)))
        else:
            lam = self.mul(self.sub(y2, y1), self.inv(self.sub(x2, x1)))
        x3 = self.sub(self.sub(self.sq(lam), x1), x2)
        y3 = self.sub(self.mul(lam, self.sub(x1, x3)), y1)
        return (x3, y3)

    def ec_mul(self, k: int, P: PtFq4) -> PtFq4:
        if k == 0 or P is None:
            return None
        if k < 0:
            P = self.ec_neg(P)
            k = -k
        res: PtFq4 = None
        addend: PtFq4 = P
        while k > 0:
            if k & 1:
                res = self.ec_add(res, addend)
            k >>= 1
            if k > 0:
                addend = self.ec_add(addend, addend)
        return res

    def random_pt(self, tag: str, Bp: Fq4) -> Tuple[Fq4, Fq4]:
        ctr = 0
        while True:
            x = tuple(sha256_int(f"{tag}|x{c}|{ctr}", self.p) for c in range(4))
            y = self.sqrt(self.add(self.mul(self.sq(x), x), Bp))
            if y is not None and y != (0, 0, 0, 0):
                if ctr & 1:
                    y = self.neg(y)
                return (x, y)
            ctr += 1

    def matrix_rank_fp4(self, mat: List[List[Fq4]]) -> int:
        rows = len(mat)
        cols = len(mat[0])
        m = [list(row) for row in mat]
        r_piv = 0
        for c in range(cols):
            piv = -1
            for r in range(r_piv, rows):
                if m[r][c] != (0, 0, 0, 0):
                    piv = r
                    break
            if piv == -1:
                continue
            if piv != r_piv:
                m[r_piv], m[piv] = m[piv], m[r_piv]
            inv_pv = self.inv(m[r_piv][c])
            prow = m[r_piv]
            for j in range(c, cols):
                prow[j] = self.mul(prow[j], inv_pv)
            for r in range(r_piv + 1, rows):
                rrow = m[r]
                fac = rrow[c]
                if fac != (0, 0, 0, 0):
                    for j in range(c, cols):
                        rrow[j] = self.sub(rrow[j], self.mul(fac, prow[j]))
            r_piv += 1
            if r_piv == rows:
                break
        return r_piv


# ==============================================================================
# 4. F_p Eğri Aritmetiği (BW6-761 gerçek G2 / F_p için)
# ==============================================================================
def fp_ec_on(P: Optional[Tuple[int, int]], b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - x * x * x - b) % p == 0


def fp_ec_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def fp_ec_mul(k: int, P: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = fp_ec_add(res, addend, p)
        k >>= 1
        if k > 0:
            addend = fp_ec_add(addend, addend, p)
    return res


def fp_random_pt(tag: str, b: int, p: int) -> Tuple[int, int]:
    ctr = 0
    while True:
        x = sha256_int(f"{tag}|x|{ctr}", p)
        y = sqrt_mod_p((x * x * x + b) % p, p)
        if y is not None and y != 0:
            if ctr & 1:
                y = (-y) % p
            return (x, y)
        ctr += 1


# ==============================================================================
# 5. Ortak F_{p^2} Sertifikasyon Motoru (BN254, BLS12-381, BLS12-377, BW6-761 cmp)
# ==============================================================================
def eval_Y3_fp2(F: Fp2Ctx, y1: Fq2, y2: Fq2, y3: Fq2, Bp: Fq2) -> Fq2:
    e1 = F.add(F.add(y1, y2), y3)
    e2 = F.add(F.mul(y1, y2), F.mul(y3, F.add(y1, y2)))
    e3 = F.mul(F.mul(y1, y2), y3)
    t1 = F.mul(e2, F.sq(F.add(e2, F.scale(9, Bp))))
    t2 = F.scale(27, F.sq(F.add(e3, F.mul(Bp, e1))))
    return F.sub(t1, t2)


def recover_x_fp2(F: Fp2Ctx, y1: Fq2, y2: Fq2, xR: Fq2, yR: Fq2, Bp: Fq2) -> Optional[Tuple[Fq2, Fq2]]:
    y3 = F.neg(yR)
    e1 = F.add(F.add(y1, y2), y3)
    e2 = F.add(F.mul(y1, y2), F.mul(y3, F.add(y1, y2)))
    e3 = F.mul(F.mul(y1, y2), y3)
    denom = F.add(e2, F.scale(9, Bp))
    if denom == (0, 0):
        return None
    v = F.mul(F.scale(-3, F.add(e3, F.mul(Bp, e1))), F.inv(denom))
    y3pv = F.add(y3, v)
    if y3pv == (0, 0):
        return None
    a = F.mul(xR, F.inv(y3pv))
    return F.mul(a, F.add(y1, v)), F.mul(a, F.add(y2, v))


def eval_AD_fp2(F: Fp2Ctx, P1: Tuple[Fq2, Fq2], P2: Tuple[Fq2, Fq2], Bp: Fq2, beta: Fq2, beta2: Fq2) -> Tuple[Fq2, Fq2]:
    x1, y1 = P1
    x2, y2 = P2
    x1_sq, x2_sq = F.sq(x1), F.sq(x2)
    A = F.add(
        F.add(F.scale(2, Bp), F.mul(beta2, F.mul(x1, x2_sq))),
        F.add(F.scale(-2, F.mul(y1, y2)), F.mul(beta, F.mul(x1_sq, x2))),
    )
    D = F.add(F.add(F.mul(beta2, x2_sq), F.scale(-2, F.mul(beta, F.mul(x1, x2)))), x1_sq)
    return A, D


def build_skew_hermitian_6_fp2(
    F: Fp2Ctx, P: Tuple[Fq2, Fq2], inv_a: Fq2, inv_a3: Fq2, b0: int, inv4b0: int,
    beta: Fq2, beta2: Fq2, beta_bar: Fq2, beta_bar2: Fq2, bb: Fq2, bb2: Fq2
) -> Tuple[List[Fq2], List[Fq2]]:
    x, y = P
    xt = F.mul(x, inv_a)
    xtb = F.conj(xt)
    xt2, xtb2 = F.sq(xt), F.sq(xtb)
    xt_xtb = F.mul(xt, xtb)
    xt2_xtb2 = F.mul(xt2, xtb2)
    xt_xtb2 = F.mul(xt, xtb2)
    ya3 = F.mul(y, inv_a3)
    two_b0 = ((2 * b0) % F.p, 0)
    four_b0 = (4 * b0) % F.p

    phi = [
        F.add(xt, F.scale(inv4b0, xt2_xtb2)),
        F.add(xt2, F.scale(2, xt_xtb)),
        F.sub(xt_xtb2, two_b0),
        ya3,
        F.mul(ya3, xtb),
        F.mul(ya3, xtb2),
    ]
    psi = [
        F.add(F.mul(bb2, xt2_xtb2), F.scale(four_b0, F.mul(beta, xt))),
        F.sub(F.mul(F.mul(beta, beta_bar2), xt_xtb2), two_b0),
        F.add(F.mul(beta2, xt2), F.scale(2, F.mul(bb, xt_xtb))),
        F.scale(-2, F.mul(beta_bar2, F.mul(y, xtb2))),
        F.scale(4, F.mul(beta_bar, F.mul(y, xtb))),
        F.scale(-2, y),
    ]
    return phi, psi


def certify_fp2_curve(
    name: str, standard: str, twist_type: str, p: int, delta: int,
    r: int, h2: int, xi: Fq2, Bp: Fq2, G2: Optional[Tuple[Fq2, Fq2]],
    n_y3: int = 120, n_hom: int = 20
) -> Dict[str, object]:
    t0 = time.perf_counter()
    F = Fp2Ctx(p, delta)
    assert p % 3 == 1

    # xi sekstik kalan-olmayan doğrulaması
    p2_m1 = p * p - 1
    assert F.pow(xi, p2_m1 // 2) != (1, 0) and F.pow(xi, p2_m1 // 3) != (1, 0)

    # G2 üreteci yoksa [h2]P ile deterministik üret
    if G2 is None:
        ctr = 0
        while True:
            P0 = F.random_pt(f"{name}|GEN|{ctr}", Bp)
            cand = F.ec_mul(h2, P0)
            if cand is not None and F.ec_mul(r, cand) is None:
                G2 = cand
                break
            ctr += 1

    assert F.ec_on(G2, Bp)
    assert F.ec_mul(r, G2) is None
    P_full_test = F.random_pt(f"{name}|FULL_ORD", Bp)
    assert F.ec_mul(r, P_full_test) is not None
    assert F.ec_mul(h2, F.ec_mul(r, P_full_test)) is None

    # (a) alpha_opt = (B')^((p+2)/3), b0 = B' / alpha_opt^3 == N(B')^(-1) in F_p^*
    alpha_opt = F.pow(Bp, (p + 2) // 3)
    a3 = F.mul(F.sq(alpha_opt), alpha_opt)
    b0_fq2 = F.mul(Bp, F.inv(a3))
    assert b0_fq2[1] == 0 and b0_fq2[0] != 0
    b0 = b0_fq2[0]
    assert b0 == pow(F.norm(Bp), -1, p)

    # (b) 24x24 tam F_p rank sertifikası + 6-terimli özdeşlik
    zeta3_p = find_cube_root_of_unity_mod_p(p)
    beta: Fq2 = (zeta3_p, 0)
    beta2 = F.sq(beta)
    beta_bar = F.conj(beta)
    beta_bar2 = F.sq(beta_bar)
    bb = F.mul(beta, beta_bar)
    bb2 = F.sq(bb)

    inv_a = F.inv(alpha_opt)
    inv_a3 = F.inv(a3)
    inv4b0 = pow((4 * b0) % p, -1, p)
    alpha_bar = F.conj(alpha_opt)
    N_a_cube = pow(F.norm(alpha_opt), 3, p)

    N_mat = 24
    g2_pts: List[Tuple[Fq2, Fq2]] = []
    for i in range(N_mat):
        ki = sha256_int(f"{name}|G2_RANK|{i}", r - 2) + 1
        Pi = F.ec_mul(ki, G2)
        assert Pi is not None
        g2_pts.append(Pi)
    full_pts = [F.random_pt(f"{name}|FULL_RANK|{i}", Bp) for i in range(16)]

    phi_g2, psi_g2 = [], []
    for P in g2_pts:
        ph, ps = build_skew_hermitian_6_fp2(F, P, inv_a, inv_a3, b0, inv4b0, beta, beta2, beta_bar, beta_bar2, bb, bb2)
        phi_g2.append(ph)
        psi_g2.append(ps)

    M_A0 = [[0] * N_mat for _ in range(N_mat)]
    M_A1 = [[0] * N_mat for _ in range(N_mat)]
    M_D0 = [[0] * N_mat for _ in range(N_mat)]
    M_D1 = [[0] * N_mat for _ in range(N_mat)]
    M_d1 = [[0] * N_mat for _ in range(N_mat)]
    M_dopt = [[0] * N_mat for _ in range(N_mat)]

    id_g2 = 0
    for i in range(N_mat):
        for j in range(N_mat):
            Aval, Dval = eval_AD_fp2(F, g2_pts[i], g2_pts[j], Bp, beta, beta2)
            Abar, Dbar = F.conj(Aval), F.conj(Dval)
            M_A0[i][j], M_A1[i][j] = Aval[0], Aval[1]
            M_D0[i][j], M_D1[i][j] = Dval[0], Dval[1]
            M_d1[i][j] = F.sub(F.mul(Aval, Dbar), F.mul(Abar, Dval))[1]
            lhs_opt = F.sub(F.mul(alpha_bar, F.mul(Aval, Dbar)), F.mul(alpha_opt, F.mul(Abar, Dval)))
            M_dopt[i][j] = lhs_opt[1]
            acc: Fq2 = (0, 0)
            for s in range(6):
                pr = F.mul(phi_g2[i][s], psi_g2[j][s])
                acc = F.add(acc, F.sub(pr, F.conj(pr)))
            assert lhs_opt == F.scale(N_a_cube, acc)
            id_g2 += 1

    phi_f, psi_f = [], []
    for P in full_pts:
        ph, ps = build_skew_hermitian_6_fp2(F, P, inv_a, inv_a3, b0, inv4b0, beta, beta2, beta_bar, beta_bar2, bb, bb2)
        phi_f.append(ph)
        psi_f.append(ps)
    id_full = 0
    for i in range(16):
        for j in range(16):
            Aval, Dval = eval_AD_fp2(F, full_pts[i], full_pts[j], Bp, beta, beta2)
            Abar, Dbar = F.conj(Aval), F.conj(Dval)
            lhs_opt = F.sub(F.mul(alpha_bar, F.mul(Aval, Dbar)), F.mul(alpha_opt, F.mul(Abar, Dval)))
            acc = (0, 0)
            for s in range(6):
                pr = F.mul(phi_f[i][s], psi_f[j][s])
                acc = F.add(acc, F.sub(pr, F.conj(pr)))
            assert lhs_opt == F.scale(N_a_cube, acc)
            id_full += 1

    rA0, rA1 = matrix_rank_mod_p(M_A0, p), matrix_rank_mod_p(M_A1, p)
    rD0, rD1 = matrix_rank_mod_p(M_D0, p), matrix_rank_mod_p(M_D1, p)
    naif = rA0 * rD1 + rA1 * rD0
    r_d1 = matrix_rank_mod_p(M_d1, p)
    r_dopt = matrix_rank_mod_p(M_dopt, p)
    exp_rA0 = 6 if Bp[0] == 0 else 7
    exp_naif = exp_rA0 * 4 + 7 * 4
    assert (rA0, rA1, rD0, rD1) == (exp_rA0, 7, 4, 4) and naif == exp_naif
    assert r_d1 == 15 and r_dopt == 12

    # (c) Y_3 + radikalsiz apsis kurtarımı
    y3_g2_ok = 0
    for i in range(n_y3):
        P1 = F.ec_mul(sha256_int(f"{name}|Y3G|1|{i}", r - 2) + 1, G2)
        P2 = F.ec_mul(sha256_int(f"{name}|Y3G|2|{i}", r - 2) + 1, G2)
        assert P1 is not None and P2 is not None
        R = F.ec_add(P1, P2)
        assert R is not None
        assert eval_Y3_fp2(F, P1[1], P2[1], F.neg(R[1]), Bp) == (0, 0)
        rx = recover_x_fp2(F, P1[1], P2[1], R[0], R[1], Bp)
        assert rx is not None and rx[0] == P1[0] and rx[1] == P2[0]
        y3_g2_ok += 1

    y3_full_ok = 0
    for i in range(n_y3):
        P1 = F.random_pt(f"{name}|Y3F|1|{i}", Bp)
        P2 = F.random_pt(f"{name}|Y3F|2|{i}", Bp)
        R = F.ec_add(P1, P2)
        assert R is not None
        assert eval_Y3_fp2(F, P1[1], P2[1], F.neg(R[1]), Bp) == (0, 0)
        rx = recover_x_fp2(F, P1[1], P2[1], R[0], R[1], Bp)
        assert rx is not None and rx[0] == P1[0] and rx[1] == P2[0]
        y3_full_ok += 1

    # (d) Kofaktör-bağımsız mu_6 homomorfizması
    phi_G2 = (F.mul(beta, G2[0]), G2[1])
    lam_c = find_cube_root_of_unity_mod_p(r)
    lam = lam_c if F.ec_mul(lam_c, G2) == phi_G2 else (lam_c * lam_c) % r
    assert F.ec_mul(lam, G2) == phi_G2

    hom_ok = 0
    for i in range(n_hom):
        P = F.random_pt(f"{name}|HOM|{i}", Bp)
        phiP = (F.mul(beta, P[0]), P[1])
        assert F.ec_mul(h2, phiP) == F.ec_mul(lam, F.ec_mul(h2, P))
        hom_ok += 1

    dt = round(time.perf_counter() - t0, 3)
    print(
        f"  [{name}] ({p.bit_length()}b p, p%4={p%4}, u^2={delta}, {h2.bit_length()}b h2) OK ({dt}s): "
        f"Rank {naif}->{r_d1}->{r_dopt} | 6-term {id_g2}+{id_full} | Y3 {y3_g2_ok}/{n_y3}+{y3_full_ok}/{n_y3} | mu6 {hom_ok}/{n_hom}"
    )
    return {
        "name": name,
        "standard": standard,
        "extension_degree_G2": 2,
        "field_poly": f"u^2 - ({delta})",
        "p_mod_4": p % 4,
        "twist_type": twist_type,
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "h2_cofactor_bits": h2.bit_length(),
        "p_hex": hex(p),
        "r_hex": hex(r),
        "xi_sextic_nonresidue_verified": True,
        "G2_order_r_and_full_order_verified": True,
        "alpha_opt_formula": "(B')^((p+2)/3)",
        "b0_equals_inv_norm_Bp": True,
        "naive_kronecker_rank": naif,
        "plain_Delta1_rank": r_d1,
        "skew_Delta_alpha_opt_rank": r_dopt,
        "six_term_identity_exact_pairs": {"G2": id_g2, "full_E": id_full},
        "Y3_radical_free_recovery": {"G2": f"{y3_g2_ok}/{n_y3}", "full_E": f"{y3_full_ok}/{n_y3}"},
        "cofactor_independent_mu6_homomorphism": f"{hom_ok}/{n_hom}",
        "elapsed_sec": dt,
    }


# ==============================================================================
# 6. BW6-761 (k=6 -> Gerçek G2 / F_p + 761-bit F_{p^2} Büküm Kıyaslaması)
# ==============================================================================
def certify_bw6_761(p761: int, r761: int) -> Dict[str, object]:
    t0 = time.perf_counter()
    assert p761 % 4 == 3 and p761 % 3 == 1
    # Cornacchia ile 4*p761 = T^2 + 3*Y^2 kesin iz ve kofaktör hesabı
    s3 = sqrt_mod_p((-3) % p761, p761)
    assert s3 is not None
    if s3 % 2 == 0:
        s3 = p761 - s3
    r0, r1 = 2 * p761, s3
    lim = math.isqrt(4 * p761)
    while r1 > lim:
        r0, r1 = r1, r0 % r1
    T = r1
    Y = math.isqrt((4 * p761 - T * T) // 3)
    assert T * T + 3 * Y * Y == 4 * p761

    traces = [T, -T, (T + 3 * Y) // 2, -(T + 3 * Y) // 2, (T - 3 * Y) // 2, -(T - 3 * Y) // 2]
    n_e2 = None
    for tr in traces:
        n = p761 + 1 - tr
        if n % r761 == 0:
            P_t = fp_random_pt("BW6_761|CHECK_E2", 4, p761)
            if fp_ec_mul(n, P_t, p761) is None:
                n_e2 = n
                break
    assert n_e2 is not None
    h2_fp = n_e2 // r761

    # G2 üreteci E_2(F_p): y^2 = x^3 + 4 üzerinde
    G2_fp = None
    ctr = 0
    while G2_fp is None:
        P0 = fp_random_pt(f"BW6_761|G2GEN|{ctr}", 4, p761)
        cand = fp_ec_mul(h2_fp, P0, p761)
        if cand is not None and fp_ec_mul(r761, cand, p761) is None:
            G2_fp = cand
        ctr += 1

    # (a) Gerçek G2 \subset E_2(F_p) üzerinde Y_3 = 0 ve radikalsiz apsis kurtarımı (100+100 çift)
    b2 = 4
    y3_g2, y3_full = 0, 0
    for i in range(100):
        P1 = fp_ec_mul(sha256_int(f"BW6|Y3G|1|{i}", r761 - 2) + 1, G2_fp, p761)
        P2 = fp_ec_mul(sha256_int(f"BW6|Y3G|2|{i}", r761 - 2) + 1, G2_fp, p761)
        assert P1 is not None and P2 is not None
        R = fp_ec_add(P1, P2, p761)
        assert R is not None
        y1, y2, y3 = P1[1], P2[1], (-R[1]) % p761
        e1 = (y1 + y2 + y3) % p761
        e2 = (y1 * y2 + y3 * (y1 + y2)) % p761
        e3 = (y1 * y2 * y3) % p761
        assert (e2 * pow(e2 + 9 * b2, 2, p761) - 27 * pow(e3 + b2 * e1, 2, p761)) % p761 == 0
        v = ((-3 * (e3 + b2 * e1)) * pow((e2 + 9 * b2) % p761, -1, p761)) % p761
        a = (R[0] * pow((y3 + v) % p761, -1, p761)) % p761
        assert (a * (y1 + v)) % p761 == P1[0] and (a * (y2 + v)) % p761 == P2[0]
        y3_g2 += 1

    for i in range(100):
        P1 = fp_random_pt(f"BW6|Y3F|1|{i}", b2, p761)
        P2 = fp_random_pt(f"BW6|Y3F|2|{i}", b2, p761)
        R = fp_ec_add(P1, P2, p761)
        assert R is not None
        y1, y2, y3 = P1[1], P2[1], (-R[1]) % p761
        e1 = (y1 + y2 + y3) % p761
        e2 = (y1 * y2 + y3 * (y1 + y2)) % p761
        e3 = (y1 * y2 * y3) % p761
        assert (e2 * pow(e2 + 9 * b2, 2, p761) - 27 * pow(e3 + b2 * e1, 2, p761)) % p761 == 0
        v = ((-3 * (e3 + b2 * e1)) * pow((e2 + 9 * b2) % p761, -1, p761)) % p761
        a = (R[0] * pow((y3 + v) % p761, -1, p761)) % p761
        assert (a * (y1 + v)) % p761 == P1[0] and (a * (y2 + v)) % p761 == P2[0]
        y3_full += 1

    # (b) Kofaktör-bağımsız mu_6 homomorfizması E_2(F_p) üzerinde
    zeta3 = find_cube_root_of_unity_mod_p(p761)
    phi_G2 = ((zeta3 * G2_fp[0]) % p761, G2_fp[1])
    lam_c = find_cube_root_of_unity_mod_p(r761)
    lam = lam_c if fp_ec_mul(lam_c, G2_fp, p761) == phi_G2 else (lam_c * lam_c) % r761
    assert fp_ec_mul(lam, G2_fp, p761) == phi_G2
    hom_ok = 0
    for i in range(15):
        P = fp_random_pt(f"BW6|HOM|{i}", b2, p761)
        phiP = ((zeta3 * P[0]) % p761, P[1])
        assert fp_ec_mul(h2_fp, phiP, p761) == fp_ec_mul(lam, fp_ec_mul(h2_fp, P, p761), p761)
        hom_ok += 1

    # (c) 761-bit F_{p^2} kıyaslama bükümü: E_cmp(F_{p^2}): y^2 = x^3 + 4*(1+u) (u^2=-1)
    F2 = Fp2Ctx(p761, -1)
    xi_cmp: Fq2 = (1, 1)
    p2_m1 = p761 * p761 - 1
    assert F2.pow(xi_cmp, p2_m1 // 2) != (1, 0) and F2.pow(xi_cmp, p2_m1 // 3) != (1, 0)
    Bp_cmp: Fq2 = (4, 4)
    alpha_opt = F2.pow(Bp_cmp, (p761 + 2) // 3)
    a3 = F2.mul(F2.sq(alpha_opt), alpha_opt)
    b0_fq2 = F2.mul(Bp_cmp, F2.inv(a3))
    assert b0_fq2[1] == 0 and b0_fq2[0] == pow(F2.norm(Bp_cmp), -1, p761)
    b0 = b0_fq2[0]

    beta: Fq2 = (zeta3, 0)
    beta2 = F2.sq(beta)
    beta_bar, beta_bar2 = F2.conj(beta), F2.sq(F2.conj(beta))
    bb, bb2 = F2.mul(beta, beta_bar), F2.sq(F2.mul(beta, beta_bar))
    inv_a, inv_a3 = F2.inv(alpha_opt), F2.inv(a3)
    inv4b0 = pow((4 * b0) % p761, -1, p761)
    alpha_bar = F2.conj(alpha_opt)
    N_a_cube = pow(F2.norm(alpha_opt), 3, p761)

    N_mat = 24
    cmp_pts = [F2.random_pt(f"BW6_CMP_FP2|{i}", Bp_cmp) for i in range(N_mat)]
    ph_c, ps_c = [], []
    for P in cmp_pts:
        ph, ps = build_skew_hermitian_6_fp2(F2, P, inv_a, inv_a3, b0, inv4b0, beta, beta2, beta_bar, beta_bar2, bb, bb2)
        ph_c.append(ph)
        ps_c.append(ps)
    M_A0 = [[0] * N_mat for _ in range(N_mat)]
    M_A1 = [[0] * N_mat for _ in range(N_mat)]
    M_D0 = [[0] * N_mat for _ in range(N_mat)]
    M_D1 = [[0] * N_mat for _ in range(N_mat)]
    M_d1 = [[0] * N_mat for _ in range(N_mat)]
    M_dopt = [[0] * N_mat for _ in range(N_mat)]
    id_cmp = 0
    for i in range(N_mat):
        for j in range(N_mat):
            Aval, Dval = eval_AD_fp2(F2, cmp_pts[i], cmp_pts[j], Bp_cmp, beta, beta2)
            Abar, Dbar = F2.conj(Aval), F2.conj(Dval)
            M_A0[i][j], M_A1[i][j] = Aval[0], Aval[1]
            M_D0[i][j], M_D1[i][j] = Dval[0], Dval[1]
            M_d1[i][j] = F2.sub(F2.mul(Aval, Dbar), F2.mul(Abar, Dval))[1]
            lhs = F2.sub(F2.mul(alpha_bar, F2.mul(Aval, Dbar)), F2.mul(alpha_opt, F2.mul(Abar, Dval)))
            M_dopt[i][j] = lhs[1]
            acc: Fq2 = (0, 0)
            for s in range(6):
                pr = F2.mul(ph_c[i][s], ps_c[j][s])
                acc = F2.add(acc, F2.sub(pr, F2.conj(pr)))
            assert lhs == F2.scale(N_a_cube, acc)
            id_cmp += 1

    rA0, rA1 = matrix_rank_mod_p(M_A0, p761), matrix_rank_mod_p(M_A1, p761)
    rD0, rD1 = matrix_rank_mod_p(M_D0, p761), matrix_rank_mod_p(M_D1, p761)
    naif = rA0 * rD1 + rA1 * rD0
    r_d1 = matrix_rank_mod_p(M_d1, p761)
    r_dopt = matrix_rank_mod_p(M_dopt, p761)
    assert naif == 56 and r_d1 == 15 and r_dopt == 12

    dt = round(time.perf_counter() - t0, 3)
    print(
        f"  [BW6-761] ({p761.bit_length()}b p, k=6 => G2/F_p, {h2_fp.bit_length()}b h2) OK ({dt}s): "
        f"G2/F_p (n=1, Weil inişi yok; Y3 {y3_g2}/100+{y3_full}/100, mu6 {hom_ok}/15) | "
        f"761b F_p^2 kıyaslama Rank {naif}->{r_d1}->{r_dopt} (6-term {id_cmp}/576)"
    )
    return {
        "name": "BW6-761",
        "standard": "El Housni-Guillevic 2020 (Celo / Aleo / Arkworks 2-chain over BLS12-377)",
        "embedding_degree_k": 6,
        "extension_degree_G2": 1,
        "p_bits": p761.bit_length(),
        "r_bits": r761.bit_length(),
        "h2_cofactor_bits": h2_fp.bit_length(),
        "p_hex": hex(p761),
        "r_hex": hex(r761),
        "native_G2_over_Fp": {
            "curve_E1": "y^2 = x^3 - 1 / F_p",
            "curve_E2_M_twist": "y^2 = x^3 + 4 / F_p",
            "why_prime_field_case": (
                "k=6 ve sekstik büküm d=6 olduğundan k/d = 1; dolayısıyla G_2 bükümü bizzat "
                "asal taban cisim F_p üzerinde tanımlıdır (Weil inişi derecesi n=1, Delta_1 == 0 "
                "aşikar). Bu nedenle F_{p^2} Weil inişi uygulanmaz; ancak evrensel Y_3 = 0, "
                "radikalsiz apsis kurtarımı ve kofaktör-bağımsız mu_6 homomorfizması F_p üzerinde %100 geçerlidir."
            ),
            "G2_order_r_and_full_order_verified": True,
            "Y3_radical_free_recovery": {"G2": f"{y3_g2}/100", "full_E": f"{y3_full}/100"},
            "cofactor_independent_mu6_homomorphism": f"{hom_ok}/15",
        },
        "comparison_761bit_Fp2_sextic_twist": {
            "field_poly": "u^2 + 1",
            "Bp": "4*(1 + u)",
            "xi_sextic_nonresidue_verified": True,
            "b0_equals_inv_norm_Bp": True,
            "naive_kronecker_rank": naif,
            "plain_Delta1_rank": r_d1,
            "skew_Delta_alpha_opt_rank": r_dopt,
            "six_term_identity_exact_pairs": id_cmp,
        },
        "elapsed_sec": dt,
    }


# ==============================================================================
# 7. BLS24-315 (k=24, G2 \subset E'(F_{p^4}) — Derece-4 İki Katmanlı Genelleme!)
# ==============================================================================
def build_skew_galois_6_fp4(
    F: Fp4Ctx, xt: Fq4, xtb: Fq4, y_scaled: Fq4, y_raw: Fq4,
    b0: Fq4, inv4b0: Fq4, bet: Fq4, bet_b: Fq4
) -> Tuple[List[Fq4], List[Fq4]]:
    xt2, xtb2 = F.sq(xt), F.sq(xtb)
    xt_xtb = F.mul(xt, xtb)
    xt2_xtb2 = F.mul(xt2, xtb2)
    xt_xtb2 = F.mul(xt, xtb2)
    bb = F.mul(bet, bet_b)
    bb2 = F.sq(bb)
    two_b0 = F.scale(2, b0)
    four_b0 = F.scale(4, b0)

    phi = [
        F.add(xt, F.mul(inv4b0, xt2_xtb2)),
        F.add(xt2, F.scale(2, xt_xtb)),
        F.sub(xt_xtb2, two_b0),
        y_scaled,
        F.mul(y_scaled, xtb),
        F.mul(y_scaled, xtb2),
    ]
    psi = [
        F.add(F.mul(bb2, xt2_xtb2), F.mul(four_b0, F.mul(bet, xt))),
        F.sub(F.mul(F.mul(bet, F.sq(bet_b)), xt_xtb2), two_b0),
        F.add(F.mul(F.sq(bet), xt2), F.scale(2, F.mul(bb, xt_xtb))),
        F.scale(-2, F.mul(F.sq(bet_b), F.mul(y_raw, xtb2))),
        F.scale(4, F.mul(bet_b, F.mul(y_raw, xtb))),
        F.scale(-2, y_raw),
    ]
    return phi, psi


def eval_Y3_fp4(F: Fp4Ctx, y1: Fq4, y2: Fq4, y3: Fq4, Bp: Fq4) -> Fq4:
    e1 = F.add(F.add(y1, y2), y3)
    e2 = F.add(F.mul(y1, y2), F.mul(y3, F.add(y1, y2)))
    e3 = F.mul(F.mul(y1, y2), y3)
    t1 = F.mul(e2, F.sq(F.add(e2, F.scale(9, Bp))))
    t2 = F.scale(27, F.sq(F.add(e3, F.mul(Bp, e1))))
    return F.sub(t1, t2)


def recover_x_fp4(F: Fp4Ctx, y1: Fq4, y2: Fq4, xR: Fq4, yR: Fq4, Bp: Fq4) -> Optional[Tuple[Fq4, Fq4]]:
    y3 = F.neg(yR)
    e1 = F.add(F.add(y1, y2), y3)
    e2 = F.add(F.mul(y1, y2), F.mul(y3, F.add(y1, y2)))
    e3 = F.mul(F.mul(y1, y2), y3)
    denom = F.add(e2, F.scale(9, Bp))
    if denom == (0, 0, 0, 0):
        return None
    v = F.mul(F.scale(-3, F.add(e3, F.mul(Bp, e1))), F.inv(denom))
    y3pv = F.add(y3, v)
    if y3pv == (0, 0, 0, 0):
        return None
    a = F.mul(xR, F.inv(y3pv))
    return F.mul(a, F.add(y1, v)), F.mul(a, F.add(y2, v))


def certify_bls24_315() -> Dict[str, object]:
    t0 = time.perf_counter()
    u24 = -0xBFCFFFFF
    r = u24**8 - u24**4 + 1
    p = ((u24 - 1) ** 2 * r) // 3 + u24
    t_tr = u24 + 1
    assert p.bit_length() == 315 and r.bit_length() == 253 and p % 12 == 1

    # F_{p^4} = F_p[w]/(w^4 + 13), D-type büküm E_2: y^2 = x^3 + 1/w
    F = Fp4Ctx(p, -13)
    w_elem: Fq4 = (0, 1, 0, 0)
    Bp = F.inv(w_elem)  # 1/w

    # w sekstik kalan-olmayan mı?
    p4_m1 = p**4 - 1
    assert F.pow(w_elem, p4_m1 // 2) != (1, 0, 0, 0)
    assert F.pow(w_elem, p4_m1 // 3) != (1, 0, 0, 0)

    # Kesin #E_2(F_{p^4}) ve 1005-bit h2 kofaktörü
    Y = math.isqrt((4 * p - t_tr * t_tr) // 3)
    assert 3 * Y * Y == 4 * p - t_tr * t_tr
    t2 = t_tr * t_tr - 2 * p
    Y2 = t_tr * Y
    t4 = t2 * t2 - 2 * p * p
    Y4 = t2 * Y2
    cands = [
        p**4 + 1 - (t4 + 3 * Y4) // 2,
        p**4 + 1 - (t4 - 3 * Y4) // 2,
        p**4 + 1 + (t4 + 3 * Y4) // 2,
        p**4 + 1 + (t4 - 3 * Y4) // 2,
    ]
    ord4 = [c for c in cands if c % r == 0][0]
    h2 = ord4 // r

    # Tam eğri düzeni ve G2 üreteci doğrulaması
    P_test = F.random_pt("BLS24_315|ORD_TEST", Bp)
    assert F.ec_on(P_test, Bp)
    P_r = F.ec_mul(r, P_test)
    assert P_r is not None
    assert F.ec_mul(h2, P_r) is None  # [r*h2]P == O!

    G2 = None
    ctr = 0
    while G2 is None:
        P0 = F.random_pt(f"BLS24_315|G2GEN|{ctr}", Bp)
        cand = F.ec_mul(h2, P0)
        if cand is not None and F.ec_mul(r, cand) is None:
            G2 = cand
        ctr += 1

    # (a) İki optimal çarpık ölçekleme faktörü:
    #     Katman A (F_{p^4}/F_{p^2}, involüsyon Frob_{p^2}): a42 = (B')^((p^2+2)/3), b0_42 = N_{4/2}(B')^{-1} in F_{p^2}^*
    #     Katman B (F_{p^4}/F_p, mertebe-4 Frob_p):          a41 = (B')^((p^4-1-(p^3+p^2+p))/3), b0_41 = N_{4/1}(B') in F_p^*
    a42 = F.pow(Bp, (p * p + 2) // 3)
    b0_42 = F.mul(Bp, F.inv(F.mul(F.sq(a42), a42)))
    assert F.frob2(b0_42) == b0_42 and b0_42[1] == 0 and b0_42[3] == 0
    N42_inv = F.inv(F.mul(Bp, F.frob2(Bp)))
    assert b0_42 == N42_inv

    e41 = (p**4 - 1 - (p**3 + p**2 + p)) // 3
    a41 = F.pow(Bp, e41)
    b0_41 = F.mul(Bp, F.inv(F.mul(F.sq(a41), a41)))
    assert F.frob1(b0_41) == b0_41 and b0_41[1] == 0 and b0_41[2] == 0 and b0_41[3] == 0
    N41 = F.mul(F.mul(Bp, F.frob1(Bp)), F.mul(F.frob2(Bp), F.frob1(F.frob2(Bp))))
    assert b0_41 == N41

    # (b) 24 gerçek G2 noktasında F_{p^2}-rank (Katman A) & F_{p^4}-rank (Katman B) + 6-terimli / 6-çiftli özdeşlikler!
    zeta3 = find_cube_root_of_unity_mod_p(p)
    beta: Fq4 = (zeta3, 0, 0, 0)
    beta2 = F.sq(beta)

    N_mat = 24
    g2_pts = []
    for i in range(N_mat):
        Pi = F.ec_mul(sha256_int(f"BLS24|G2_RANK|{i}", r - 2) + 1, G2)
        assert Pi is not None
        g2_pts.append(Pi)

    # Katman A (Frob_{p^2}) hazırlığı
    a42_b = F.frob2(a42)
    inv_a42 = F.inv(a42)
    inv_a42_3 = F.mul(F.sq(inv_a42), inv_a42)
    inv4b0_42 = F.inv(F.scale(4, b0_42))
    scale42 = F.pow(F.mul(a42, a42_b), 3)

    # Katman B (Frob_p) hazırlığı
    a41_p = F.frob1(a41)
    inv_a41 = F.inv(a41)
    inv_a41_3 = F.mul(F.sq(inv_a41), inv_a41)
    inv_a41p = F.frob1(inv_a41)
    inv_a41p_3 = F.frob1(inv_a41_3)
    inv4b0_41 = F.inv(F.scale(4, b0_41))
    scale41 = F.pow(F.mul(a41, a41_p), 3)

    ph42, ps42 = [], []
    ph41_f, ps41_f, ph41_s, ps41_s = [], [], [], []
    for P in g2_pts:
        x, y = P
        # Katman A (involüsyon)
        xt = F.mul(x, inv_a42)
        xtb = F.frob2(xt)
        ph, ps = build_skew_galois_6_fp4(F, xt, xtb, F.mul(y, inv_a42_3), y, b0_42, inv4b0_42, beta, beta)
        ph42.append(ph)
        ps42.append(ps)
        # Katman B (mertebe-4 Frob_p, ileri + simetrik-takaslı!)
        xt1 = F.mul(x, inv_a41)
        xt1p = F.mul(F.frob1(x), inv_a41p)
        yp = F.frob1(y)
        pf, qf = build_skew_galois_6_fp4(F, xt1, xt1p, F.mul(y, inv_a41_3), y, b0_41, inv4b0_41, beta, beta)
        ps_sw, qs_sw = build_skew_galois_6_fp4(F, xt1p, xt1, F.mul(yp, inv_a41p_3), yp, b0_41, inv4b0_41, beta, beta)
        ph41_f.append(pf)
        ps41_f.append(qf)
        ph41_s.append(ps_sw)
        ps41_s.append(qs_sw)

    M_A0_f2 = [[(0, 0)] * N_mat for _ in range(N_mat)]
    M_A1_f2 = [[(0, 0)] * N_mat for _ in range(N_mat)]
    M_D0_f2 = [[(0, 0)] * N_mat for _ in range(N_mat)]
    M_D1_f2 = [[(0, 0)] * N_mat for _ in range(N_mat)]
    M_H2_plain_f2 = [[(0, 0)] * N_mat for _ in range(N_mat)]
    M_H2_skew42_f2 = [[(0, 0)] * N_mat for _ in range(N_mat)]
    M_H2_skew41_f2 = [[(0, 0)] * N_mat for _ in range(N_mat)]

    M_H1_plain_f4 = [[(0, 0, 0, 0)] * N_mat for _ in range(N_mat)]
    M_H1_skew41_f4 = [[(0, 0, 0, 0)] * N_mat for _ in range(N_mat)]

    a41_f2 = F.frob2(a41)
    id_42_ok, id_41_ok = 0, 0
    for i in range(N_mat):
        x1, y1 = g2_pts[i]
        x1_sq = F.sq(x1)
        for j in range(N_mat):
            x2, y2 = g2_pts[j]
            x2_sq = F.sq(x2)
            A = F.add(
                F.add(F.scale(2, Bp), F.mul(beta2, F.mul(x1, x2_sq))),
                F.add(F.scale(-2, F.mul(y1, y2)), F.mul(beta, F.mul(x1_sq, x2))),
            )
            D = F.add(F.add(F.mul(beta2, x2_sq), F.scale(-2, F.mul(beta, F.mul(x1, x2)))), x1_sq)
            Ap, Dp = F.frob1(A), F.frob1(D)
            A2, D2 = F.frob2(A), F.frob2(D)

            Ap0, Ap1 = F.to_fp2_pair(A)
            Dp0, Dp1 = F.to_fp2_pair(D)
            M_A0_f2[i][j], M_A1_f2[i][j] = Ap0, Ap1
            M_D0_f2[i][j], M_D1_f2[i][j] = Dp0, Dp1

            h2_pl = F.sub(F.mul(A, D2), F.mul(A2, D))
            h2_s42 = F.sub(F.mul(a42_b, F.mul(A, D2)), F.mul(a42, F.mul(A2, D)))
            h2_s41 = F.sub(F.mul(a41_f2, F.mul(A, D2)), F.mul(a41, F.mul(A2, D)))
            M_H2_plain_f2[i][j] = F.to_fp2_pair(h2_pl)[1]
            M_H2_skew42_f2[i][j] = F.to_fp2_pair(h2_s42)[1]
            M_H2_skew41_f2[i][j] = F.to_fp2_pair(h2_s41)[1]

            # 6-terimli Katman A özdeşliği (Frob_{p^2})
            acc42: Fq4 = (0, 0, 0, 0)
            for s in range(6):
                pr = F.mul(ph42[i][s], ps42[j][s])
                acc42 = F.add(acc42, F.sub(pr, F.frob2(pr)))
            assert h2_s42 == F.mul(scale42, acc42)
            id_42_ok += 1

            # Katman B (Frob_p, mertebe 4)
            h1_pl = F.sub(F.mul(A, Dp), F.mul(Ap, D))
            h1_s41 = F.sub(F.mul(a41_p, F.mul(A, Dp)), F.mul(a41, F.mul(Ap, D)))
            M_H1_plain_f4[i][j] = h1_pl
            M_H1_skew41_f4[i][j] = h1_s41

            # 6-çiftli simetrik-takaslı Katman B özdeşliği (Frob_p)
            acc41: Fq4 = (0, 0, 0, 0)
            for s in range(6):
                t_f = F.mul(ph41_f[i][s], ps41_f[j][s])
                t_s = F.mul(ph41_s[i][s], ps41_s[j][s])
                acc41 = F.add(acc41, F.sub(t_f, t_s))
            assert h1_s41 == F.mul(scale41, acc41)
            id_41_ok += 1

    rA0_f2 = F.fp2.matrix_rank_fp2(M_A0_f2)
    rA1_f2 = F.fp2.matrix_rank_fp2(M_A1_f2)
    rD0_f2 = F.fp2.matrix_rank_fp2(M_D0_f2)
    rD1_f2 = F.fp2.matrix_rank_fp2(M_D1_f2)
    naif_42 = rA0_f2 * rD1_f2 + rA1_f2 * rD0_f2
    r_h2_pl = F.fp2.matrix_rank_fp2(M_H2_plain_f2)
    r_h2_s42 = F.fp2.matrix_rank_fp2(M_H2_skew42_f2)
    r_h2_s41 = F.fp2.matrix_rank_fp2(M_H2_skew41_f2)
    exp_rA0_f2 = 6 if F.to_fp2_pair(Bp)[0] == (0, 0) else 7
    assert (rA0_f2, rA1_f2, rD0_f2, rD1_f2) == (exp_rA0_f2, 7, 4, 4)
    assert naif_42 == (exp_rA0_f2 * 4 + 7 * 4) and r_h2_pl == 15 and r_h2_s42 == 12 and r_h2_s41 == 12

    r_h1_pl_f4 = F.matrix_rank_fp4(M_H1_plain_f4)
    r_h1_s41_f4 = F.matrix_rank_fp4(M_H1_skew41_f4)
    assert r_h1_pl_f4 == 15 and r_h1_s41_f4 == 12

    # (b2) 44x44 gerçek G2 noktalarında F_p-koordinat rank spektrumu (Katman A ve Katman B!)
    N_fp = 44
    pts_fp = list(g2_pts)
    for i in range(N_mat, N_fp):
        Pi = F.ec_mul(sha256_int(f"BLS24|G2_RANK|{i}", r - 2) + 1, G2)
        assert Pi is not None
        pts_fp.append(Pi)

    M_h2_pl_c = [[[0] * N_fp for _ in range(N_fp)] for _ in range(4)]
    M_h2_sk_c = [[[0] * N_fp for _ in range(N_fp)] for _ in range(4)]
    M_h1_pl_c = [[[0] * N_fp for _ in range(N_fp)] for _ in range(4)]
    M_h1_sk_c = [[[0] * N_fp for _ in range(N_fp)] for _ in range(4)]
    for i in range(N_fp):
        x1, y1 = pts_fp[i]
        x1_sq = F.sq(x1)
        for j in range(N_fp):
            x2, y2 = pts_fp[j]
            x2_sq = F.sq(x2)
            A = F.add(
                F.add(F.scale(2, Bp), F.mul(beta2, F.mul(x1, x2_sq))),
                F.add(F.scale(-2, F.mul(y1, y2)), F.mul(beta, F.mul(x1_sq, x2))),
            )
            D = F.add(F.add(F.mul(beta2, x2_sq), F.scale(-2, F.mul(beta, F.mul(x1, x2)))), x1_sq)
            Ap, Dp = F.frob1(A), F.frob1(D)
            A2, D2 = F.frob2(A), F.frob2(D)
            v_h2p = F.sub(F.mul(A, D2), F.mul(A2, D))
            v_h2s = F.sub(F.mul(a42_b, F.mul(A, D2)), F.mul(a42, F.mul(A2, D)))
            v_h1p = F.sub(F.mul(A, Dp), F.mul(Ap, D))
            v_h1s = F.sub(F.mul(a41_p, F.mul(A, Dp)), F.mul(a41, F.mul(Ap, D)))
            for c in range(4):
                M_h2_pl_c[c][i][j] = v_h2p[c]
                M_h2_sk_c[c][i][j] = v_h2s[c]
                M_h1_pl_c[c][i][j] = v_h1p[c]
                M_h1_sk_c[c][i][j] = v_h1s[c]

    fp_ranks_h2_pl = [matrix_rank_mod_p(m, p) for m in M_h2_pl_c]
    fp_ranks_h2_sk = [matrix_rank_mod_p(m, p) for m in M_h2_sk_c]
    fp_ranks_h1_pl = [matrix_rank_mod_p(m, p) for m in M_h1_pl_c]
    fp_ranks_h1_sk = [matrix_rank_mod_p(m, p) for m in M_h1_sk_c]
    assert fp_ranks_h2_pl == [0, 28, 0, 28] and fp_ranks_h2_sk == [0, 24, 0, 24]
    assert max(fp_ranks_h1_pl) == 39 and fp_ranks_h1_sk == [36, 36, 36, 36]

    # (c) Y_3 = 0 ve radikalsiz apsis kurtarımı (100 G2 + 100 tam E'(F_{p^4}))
    y3_g2, y3_full = 0, 0
    for i in range(100):
        P1 = F.ec_mul(sha256_int(f"BLS24|Y3G|1|{i}", r - 2) + 1, G2)
        P2 = F.ec_mul(sha256_int(f"BLS24|Y3G|2|{i}", r - 2) + 1, G2)
        assert P1 is not None and P2 is not None
        R = F.ec_add(P1, P2)
        assert R is not None
        assert eval_Y3_fp4(F, P1[1], P2[1], F.neg(R[1]), Bp) == (0, 0, 0, 0)
        rx = recover_x_fp4(F, P1[1], P2[1], R[0], R[1], Bp)
        assert rx is not None and rx[0] == P1[0] and rx[1] == P2[0]
        y3_g2 += 1

    for i in range(100):
        P1 = F.random_pt(f"BLS24|Y3F|1|{i}", Bp)
        P2 = F.random_pt(f"BLS24|Y3F|2|{i}", Bp)
        R = F.ec_add(P1, P2)
        assert R is not None
        assert eval_Y3_fp4(F, P1[1], P2[1], F.neg(R[1]), Bp) == (0, 0, 0, 0)
        rx = recover_x_fp4(F, P1[1], P2[1], R[0], R[1], Bp)
        assert rx is not None and rx[0] == P1[0] and rx[1] == P2[0]
        y3_full += 1

    # (d) Kofaktör-bağımsız mu_6 homomorfizması (1005-bit h2 ile 10 nokta!)
    phi_G2 = (F.mul(beta, G2[0]), G2[1])
    lam_c = find_cube_root_of_unity_mod_p(r)
    lam = lam_c if F.ec_mul(lam_c, G2) == phi_G2 else (lam_c * lam_c) % r
    assert F.ec_mul(lam, G2) == phi_G2
    hom_ok = 0
    for i in range(10):
        P = F.random_pt(f"BLS24|HOM|{i}", Bp)
        phiP = (F.mul(beta, P[0]), P[1])
        assert F.ec_mul(h2, phiP) == F.ec_mul(lam, F.ec_mul(h2, P))
        hom_ok += 1

    dt = round(time.perf_counter() - t0, 3)
    print(
        f"  [BLS24-315] ({p.bit_length()}b p, k=24, G2/F_{{p^4}}, {h2.bit_length()}b h2) OK ({dt}s):\n"
        f"     Katman A (F_{{p^4}}/F_{{p^2}}, Frob_{{p^2}}): F_{{p^2}}-Rank {naif_42}->{r_h2_pl}->{r_h2_s42} "
        f"| F_p-coords {fp_ranks_h2_pl}->{fp_ranks_h2_sk} | 6-term {id_42_ok}/576\n"
        f"     Katman B (F_{{p^4}}/F_p,    Frob_p    ): F_{{p^4}}-Rank 15->{r_h1_s41_f4} "
        f"| F_p-coords {fp_ranks_h1_pl}->{fp_ranks_h1_sk} | 6-cift {id_41_ok}/576\n"
        f"     Y3 {y3_g2}/100+{y3_full}/100 | mu6 {hom_ok}/10 (1005-bit h2)"
    )
    return {
        "name": "BLS24-315",
        "standard": "El Housni-Guillevic 2021 / gnark (k=24 SNARK-friendly inner curve)",
        "embedding_degree_k": 24,
        "extension_degree_G2": 4,
        "field_tower": "F_{p^4} = F_p[w]/(w^4 + 13), F_{p^2} = F_p[u]/(u^2 + 13), u = w^2",
        "twist_type": "D-type sextic twist over F_{p^4}: y^2 = x^3 + 1/w",
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "h2_cofactor_bits": h2.bit_length(),
        "p_hex": hex(p),
        "r_hex": hex(r),
        "w_sextic_nonresidue_verified": True,
        "G2_order_r_and_full_order_verified": True,
        "layer_A_Fp4_over_Fp2_Frob_p2": {
            "alpha_opt_formula": "(B')^((p^2+2)/3)",
            "b0_in_Fp2_equals_inv_norm_4_2": True,
            "naive_kronecker_rank_Fp2": naif_42,
            "plain_Delta1_rank_Fp2": r_h2_pl,
            "skew_Delta_a42_rank_Fp2": r_h2_s42,
            "skew_Delta_a41_simultaneous_rank_Fp2": r_h2_s41,
            "Fp_coordinate_ranks_plain": fp_ranks_h2_pl,
            "Fp_coordinate_ranks_skew": fp_ranks_h2_sk,
            "six_term_skew_hermitian_exact_pairs_G2": id_42_ok,
        },
        "layer_B_Fp4_over_Fp_Frob_p": {
            "alpha_opt_formula": "(B')^((p^4 - 1 - (p^3 + p^2 + p))/3)",
            "b0_in_Fp_equals_norm_4_1": True,
            "plain_H1_rank_Fp4": r_h1_pl_f4,
            "skew_H1_a41_rank_Fp4": r_h1_s41_f4,
            "Fp_coordinate_ranks_plain_44x44": fp_ranks_h1_pl,
            "Fp_coordinate_ranks_skew_44x44": fp_ranks_h1_sk,
            "six_pair_symmetric_swap_skew_galois_exact_pairs_G2": id_41_ok,
            "discovery_note": (
                "Frob_p mertebe-4 otomorfizma (involüsyon değil) olduğundan klasik z - z^sigma yerine "
                "(x, y) <-> (x^p, y^p) simetrik-takaslı 6-çiftli Çarpık-Galois özdeşliği EXACT == 0 verir; "
                "aynı alpha_{4/1} tek başına hem Frob_p (Rank 15->12, F_p: 39->36) hem Frob_{p^2} "
                "(Rank 15->12, F_p: 28->24) katmanlarında eşzamanlı rank çöküşü sağlar."
            ),
        },
        "Y3_radical_free_recovery": {"G2": f"{y3_g2}/100", "full_E": f"{y3_full}/100"},
        "cofactor_independent_mu6_homomorphism": f"{hom_ok}/10",
        "elapsed_sec": dt,
    }


def main() -> None:
    t_all = time.perf_counter()
    print("=" * 96)
    print("YOL 2 — TESLİMAT 2: TAM STANDART j = 0 PAIRING AİLESİ SERTİFİKASYONU (5 STANDART EĞRİ)")
    print("=" * 96)

    certs: List[Dict[str, object]] = []

    # 1) BN254
    u_bn = 4965661367192848881
    p_bn = 36 * u_bn**4 + 36 * u_bn**3 + 24 * u_bn**2 + 6 * u_bn + 1
    r_bn = 36 * u_bn**4 + 36 * u_bn**3 + 18 * u_bn**2 + 6 * u_bn + 1
    h2_bn = 2 * p_bn - r_bn
    F_bn = Fp2Ctx(p_bn, -1)
    Bp_bn = F_bn.mul((3, 0), F_bn.inv((9, 1)))
    G2_bn = (
        (
            10857046999023057135944570762232829481370756359578518086990519993285655852781,
            11559732032986387107991004021392285783925812861821192530917403151452391805634,
        ),
        (
            8495653923123431417604973247489272438418190587263600148770280649306958101930,
            4082367875863433681332203403145435568316851327593401208105741076214120093531,
        ),
    )
    certs.append(certify_fp2_curve(
        "BN254", "Ethereum EIP-196/197 (alt_bn128)", "D-type (B' = 3 / (9 + u))",
        p_bn, -1, r_bn, h2_bn, (9, 1), Bp_bn, G2_bn
    ))

    # 2) BLS12-381
    z_bls = -0xD201000000010000
    p_bls = ((z_bls - 1) ** 2 * (z_bls**4 - z_bls**2 + 1)) // 3 + z_bls
    r_bls = z_bls**4 - z_bls**2 + 1
    h2_bls = 0x5D543A95414E7F1091D50792876A202CD91DE4547085ABAA68A205B2E5A7DDFA628F1CB4D9E82EF21537E293A6691AE1616EC6E786F0C70CF1C38E31C7238E5
    G2_bls = (
        (
            0x024AA2B2F08F0A91260805272DC51051C6E47AD4FA403B02B4510B647AE3D1770BAC0326A805BBEFD48056C8C121BDB8,
            0x13E02B6052719F607DACD3A088274F65596BD0D09920B61AB5DA61BBDC7F5049334CF11213945D57E5AC7D055D042B7E,
        ),
        (
            0x0CE5D527727D6E118CC9CDC6DA2E351AADFD9BAA8CBDD3A76D429A695160D12C923AC9CC3BACA289E193548608B82801,
            0x0606C4A02EA734CC32ACD2B02BC28B99CB3E287E85A763AF267492AB572E99AB3F370D275CEC1DA1AAA9075FF05F79BE,
        ),
    )
    certs.append(certify_fp2_curve(
        "BLS12-381", "IETF / Zcash / Ethereum 2.0", "M-type (B' = 4 * (1 + u))",
        p_bls, -1, r_bls, h2_bls, (1, 1), (4, 4), G2_bls
    ))

    # 3) BLS12-377 (Zexe / Aleo / Arkworks, p == 1 mod 4, F_{p^2} = F_p[u]/(u^2 + 5), D-type B' = 1/u)
    x377 = 0x8508C00000000001
    r377 = x377**4 - x377**2 + 1
    p377 = ((x377 - 1) ** 2 * r377) // 3 + x377
    t377 = x377 + 1
    Y377 = math.isqrt((4 * p377 - t377 * t377) // 3)
    assert 3 * Y377 * Y377 == 4 * p377 - t377 * t377
    t2_377 = t377 * t377 - 2 * p377
    Y2_377 = t377 * Y377
    cands377 = [
        p377**2 + 1 - (t2_377 + 3 * Y2_377) // 2,
        p377**2 + 1 - (t2_377 - 3 * Y2_377) // 2,
        p377**2 + 1 + (t2_377 + 3 * Y2_377) // 2,
        p377**2 + 1 + (t2_377 - 3 * Y2_377) // 2,
    ]
    ord377 = [c for c in cands377 if c % r377 == 0][0]
    h2_377 = ord377 // r377
    F377 = Fp2Ctx(p377, -5)
    Bp_377 = F377.inv((0, 1))  # 1/u = (-1/5)*u mod p377
    assert Bp_377 == (0, 155198655607781456406391640216936120121836107652948796323930557600032281009004493664981332883744016074664192874906)
    certs.append(certify_fp2_curve(
        "BLS12-377", "Zexe / Aleo / Arkworks (p == 1 mod 4)", "D-type (B' = 1 / u, u^2 = -5)",
        p377, -5, r377, h2_377, (0, 1), Bp_377, None
    ))

    # 4) BW6-761 (El Housni-Guillevic 2020, k=6 -> G2 / F_p + 761-bit F_{p^2} kıyaslaması)
    p761 = 0x122E824FB83CE0AD187C94004FAFF3EB926186A81D14688528275EF8087BE41707BA638E584E91903CEBAFF25B423048689C8ED12F9FD9071DCD3DC73EBFF2E98A116C25667A8F8160CF8AEEAF0A437E6913E6870000082F49D00000000008B
    r761 = p377
    certs.append(certify_bw6_761(p761, r761))

    # 5) BLS24-315 (k=24, G2 \subset E'(F_{p^4}) — Derece-4 İki Katmanlı Genelleme!)
    certs.append(certify_bls24_315())

    payload = {
        "baslik": "Tam Standart j=0 Pairing Ailesi Çarpık-Hermitiyen / Çarpık-Galois Rank-12 ve Y_3 Sertifikası",
        "egriler": ["BN254", "BLS12-381", "BLS12-377", "BW6-761", "BLS24-315"],
        "toplam_sure_sn": round(time.perf_counter() - t_all, 3),
        "sertifikalar": certs,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
    print("=" * 96)
    print(f"[TAMAM] 5 Standart j=0 Pairing Eğrisi %100 Sertifikalandı! ({payload['toplam_sure_sn']} sn)")
    print(f"[JSON]  {OUT_JSON}")


if __name__ == "__main__":
    main()
