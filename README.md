# Skew-Hermitian Rank-12 Matrix Pencils, Order-4 Galois Collapse, and $H_c$-Masked `Ordinate-SymY_3` Artifact

[![CI](https://github.com/enessubass/pairing-g2-skew-hermitian-symy3/actions/workflows/ci.yml/badge.svg)](https://github.com/enessubass/pairing-g2-skew-hermitian-symy3/actions/workflows/ci.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25451536.svg)](https://doi.org/10.5281/zenodo.25451536) ![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg) ![C11](https://img.shields.io/badge/C11-pthreads%20%2B%20NTT-orange.svg) ![Python](https://img.shields.io/badge/Python-3.11%2B-3776AB.svg) ![Curves](https://img.shields.io/badge/Curves-BN254%20%7C%20BLS12--381%20%7C%20BLS24--315-green.svg)

**Author:** [Enes Subas](https://github.com/enessubass) · **DOI:** [`10.5281/zenodo.25451536`](https://doi.org/10.5281/zenodo.25451536) · **Paper:** [`paper.pdf`](paper/paper.pdf) / [`paper.tex`](paper/paper.tex) · **License:** [MIT](LICENSE)


This standalone, zero-dependency artifact accompanies the paper:
> **Skew-Hermitian Rank-12 Matrix Pencils, Order-4 Galois Collapse, and $H_c$-Masked `Ordinate-SymY_3` on Pairing-Friendly $\mathbb{G}_2$ Sextic Twists**

It provides two self-contained, reproducible components:
1. **`g2_symy3_mt_engine.c`** — Pure C11 multi-threaded (`pthreads`) $\mathbb{G}_2$ sextic-twist ECDLP engine comparing classical `Gaudry-SymS_3` against $H_c$-masked `Ordinate-SymY_3` (radical-free abscissa recovery, $\mu_6$ orbit folding, lock-free deterministic Teske walks, 2-core peeling, and Coppersmith Block-Wiedemann with Giorgi–Jeannerod–Villard `PM-Basis` and adaptive 1-prime 62-bit / 2-prime 55/57-bit Montgomery NTT).
2. **`certify_full_pairing_family.py`** — Exact multi-precision Python 3 (standard library only) bit-exact certification script verifying the Skew-Hermitian / Order-4 Skew-Galois Rank-12 collapse (`56/52 -> 15 -> 12`), universal $Y_3 = 0$, radical-free abscissa recovery, and cofactor-independent $\mu_6$ homomorphism across **five** standardized $j=0$ pairing curves: **BN254**, **BLS12-381**, **BLS12-377**, **BW6-761** (native $n=1$ $\mathbb{F}_p$ analysis + 761-bit $\mathbb{F}_{p^2}$ comparison), and **BLS24-315** (dual-layer $\mathbb{F}_{p^4}/\mathbb{F}_{p^2}$ and order-4 $\operatorname{Frob}_p$ $\mathbb{F}_{p^4}/\mathbb{F}_p$).

---

## Requirements

- **C11 compiler with POSIX threads:** `clang` or `gcc` (tested with Apple Silicon `/usr/bin/clang -O3 -mcpu=apple-m1 -pthread -Wall -Wextra -Werror`, zero warnings).
- **Python 3.9+:** Standard library only (`hashlib`, `json`, `math`, `time`); zero third-party packages required.

---

## Quick Start

```bash
# 1. Build the C11 multi-threaded Block-Wiedemann engine (zero warnings)
make

# 2. Run a quick ~1.6 s smoke test on BLS381type_q50131 (unplanted SHA-256 target)
make smoke

# 3. Run the bit-exact 5-curve standard pairing certification (~58 s)
make certify

# 4. Run the full 8-core BW(B=4) benchmark up to q = 230,683 (36-bit #E', ~75 s)
make bench
```

### Additional Targets

- `make profile`: Reproduces the `par_spmv(B=1)` vs. `BW(B=2, 4, 8)` architectural profile on `q = 50,131`.
- `make bench-bw8`: Reproduces the 8-core `BW(B=8)` comparison up to `q = 165,379`.
- `make clean`: Removes compiled binary and generated JSON outputs.

---

## Verification Protocol

Every ECDLP benchmark target is generated **unplanted** from FIPS 180-4 SHA-256 (`k* = (SHA256(tag) mod (r - 2)) + 1`). The solver receives only `(G, Q = [k*]G)` and verifies every recovered discrete logarithm `k_rec` by full elliptic-curve scalar multiplication `[k_rec]G == Q`.

## Honest Cryptographic Scope

As detailed in Section 9 of the paper, $k=2$ Weil descent has $\Theta(q^2)$ sparse linear algebra cost, whereas $\mu_6$-accelerated Pollard-$\rho$ runs in $O(\sqrt{r}) \le O(q^{1/2})$. Consequently, this work does **not** break cryptographic 254-bit BN254 or 381-bit BLS12-381 security ($2^{504.8}$--$2^{759.0}$ vs.\ $2^{125.8}$--$2^{126.5}$); it establishes exact algebraic rank-collapse theorems and optimal constant-factor improvements ($3\times$ RAM, $9\times$--$13.5\times$ Krylov/LA) within the Weil-descent and matrix-pencil cryptanalysis classes.

## License

Released under the [MIT License](LICENSE).

---

## Citation

If you use this artifact or build upon these results, please cite:

```bibtex
@misc{subas2026g2skewhermitian,
  author       = {Enes Subas},
  title        = {Skew-{Hermitian} Rank-12 Matrix Pencils, Order-4 {Galois} Collapse, and {$H_c$}-Masked {Ordinate-SymY\_3} on Pairing-Friendly {$\mathbb{G}_2$} Sextic Twists},
  year         = {2026},
  howpublished = {GitHub Repository and Preprint},
  url          = {https://github.com/enessubass/pairing-g2-skew-hermitian-symy3}
}
```
