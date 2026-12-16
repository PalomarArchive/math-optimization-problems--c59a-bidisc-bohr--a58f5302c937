# Degree-12 Matrix-Cube Lower Bound for the Bidisc Bohr Radius

We prove in Lean 4 that the Bohr radius $K_2$ of the open unit bidisc $\mathbb{D}^2$ (entry `59a`, denoted $C_{59}$ in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/59a.html)) satisfies

$$K_2 \ge \frac{2101}{6938} = 0.3028250216200634\ldots$$

The main theorem `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound` in `Solution.lean` also establishes boundedness above (`BddAbove`) of the admissible radius set and `IsBohrAdmissible (2101 / 6938)`.

## Method and Prior Bounds

This formalization extends the truncated matrix-cube relaxation of Abi-Farah (`[AF2026]`, degree 5) and Kirschenman (`[Kir2026]`, degree 10) to degree 12. At degree 12 there are $\binom{14}{2} = 91$ monomials; removing the constant term and the two linear terms handled by phase normalization leaves 88 coupled matrix-cube blocks, which variable-swap symmetry reduces to 6 self-swap blocks and 41 swap pairs.

Following Andô (1963), we prove an operator positivity theorem (`Optim.BohrRadius.ando_poly_re_nonneg`): if a polynomial $p(z, w)$ has nonnegative real part on the distinguished boundary $|z| = |w| = 1$, then $\operatorname{Re}\, p(T_1, T_2) \succeq 0$ for any commuting finite-dimensional contractions $T_1, T_2$. The proof uses finitely supported dilation sequences and Cesàro averages, avoiding a formalization of Agler's decomposition theorem. For homogeneous degrees $n \ge 13$, the proof uses the Carathéodory–Parseval slice bound $\|H_n\|_1 \le 2\sqrt{n}$ on $n$-th roots of unity (as used in `[Kir2026]`).

Prior bounds (asterisks `*` mark limited independent verification under `teorth/optimizationproblems` conventions; this repository is currently unreviewed):

- **G. Knese (2025)** (`[Kne2025]`, *Three radii associated to Schur functions on the polydisk*, Proc. Amer. Math. Soc. Ser. B 12 (2025), no. 5, 48–63, [doi:10.1090/bproc/262](https://doi.org/10.1090/bproc/262)): $K_2 \ge 0.3006$.
- **B. Abi-Farah (2026)** (`[AF2026]`, Zenodo, 25 Nov 2026, [doi:10.5281/zenodo.24530633](https://doi.org/10.5281/zenodo.24530633)): degree-5 matrix-cube lower bound $K_2 \ge 0.3024$.
- **W. Kirschenman (2026)** (`[Kir2026]`, 26 Nov 2026, [pinned source](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c59-bohr-lower)): degree-10 lower bound $K_2 \ge 4192/13843 = 0.302824532254\ldots^*$.
- **Stronger unrefereed catalog candidates** (listed on [`teorth/optimizationproblems` entry `59a`](https://teorth.github.io/optimizationproblems/constants/59a.html), not independently checked here): Kawane (15 Dec 2026, $7471/24671 = 0.302825179360\ldots^*$) and Wright (16 Dec 2026, $0.302825198405^*$).

The degree-12 bound $2101/6938$ improves `[Kir2026]` by $47/96042734 \approx 4.89 \times 10^{-7}$ and `[AF2026]` by $1843/4336250 \approx 4.25 \times 10^{-4}$. With truncated degree-12 budget $B = 4294959058 / 2^{32}$ and tail budget $T = 18928376164 / 10^{16}$, Lean proves $B + T \le 1$, with exact rational margin $1 - B - T = 8264491342423 / 327680000000000000000 \approx 2.522 \times 10^{-8}$.

## Proof Overview

1. **Reduction and slice $\ell^1$ bound (`Defs`, `RootsOfUnity`, `SliceCaratheodory`, `BohrReduction`, `BohrMasterBridge`)**:
   Evaluating at $f(z, w) = z$ gives `bddAbove_admissibleSet` ($K_2 \le 1$). After separating unimodular constant functions and applying phase normalization, coefficient bounds on the normalized Carathéodory-class function $H = (1 - g)/(1 - a)$ ($a = g(0) < 1$, $\operatorname{Re} H \ge 0$) establish $\|H_n\|_1 \le 2\sqrt{n}$ (`Optim.BohrRadius.newman_l1_le_two_sqrt`, `Optim.BohrRadius.herglotz_l1_le_two_sqrt`).
2. **Commuting-contraction positivity and matrix-cube duality (`FiniteAndo`, `AndoInequality`, `MatrixCubeDuality`, `BohrMasterBridge`)**:
   These modules prove `Optim.BohrRadius.ando_poly_re_nonneg` and derive the degree-12 matrix-cube duality reduction. The integer certificate verifies a phase-independent strictly diagonally dominant residual matrix together with factorization error bounds, which imply the required matrix inequalities for every unit phase assignment; combined with the tail estimate and $B + T \le 1$, this proves `IsBohrAdmissible (2101/6938)`.
3. **Tail upper bound for $n \ge 13$ (`NewmanTailCert`)**:
   Certifies 28 integer square-root upper bounds ($13 \le n \le 40$) at scale $10^8$ via `decide`. For $n \ge 41$, combines $\sqrt{n} \le n$ with $\sum_{n \ge 41} n r^n = r^{41}(41 - 40r)/(1 - r)^2$ to prove $\sum_{n=13}^{L} 2\sqrt{n}\,r^n \le T$ for every finite $L$.
4. **Integer certificate, matrix bridge, and assembly (`MatrixCubeBridge`, `KroneckerMatMul`, `CertParams`, `CertGeometry`, `CertSoundness`, `CertFinalBridge`, `BidiscBohr/Cert/*`, `CertAssembly`, `Solution`, `AxiomAudit`)**:
   - The 47 generated shard modules (`Pair00`–`Pair40` for 41 swap pairs and `Self00`–`Self05` for 6 self-swap blocks, with base-$2^{76}$ Kronecker-packed columns) store one representative $H_k$ per swap orbit (as `private` definitions, obtaining the partner via `swapMat91`) and check the factorization identities via `decide +kernel`.
   - `MainData.lean` and `AssemblyCheck.lean` verify the main matrix, residual bounds, and assembly; `CertGeometry.lean` and `CertFinalBridge.lean` lift the integer checks to exact rational weights at $r = 2101/6938$.
   - `CertFinalBridge.lean` (`global_Res_diagDom`) proves strict diagonal dominance after exact weight replacement. The stored integer certificate gives a conservative margin of $25195569474 / 2^{62} \approx 5.46 \times 10^{-9}$ (not separately stated as a theorem in Lean).
   - `CertAssembly.lean` proves `Optim.BohrRadius.bohrRadius_c59a_certified`, which `Solution.lean` combines with `bddAbove_admissibleSet`.

## Verification, Scope, and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0. Build `Solution` to check the main theorem and full certificate (`BidiscBohr.lean` imports `CertAssembly` privately solely to throttle parallel build DAG width and bound peak memory; `Solution.lean` is the Comparator entry point).

- `Solution.lean` and its 65 transitively imported proof modules contain no `sorry` or `native_decide`; `Solution.lean` does not import `Challenge.lean`. `AxiomAudit.lean` prints the axioms of `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound` (`propext`, `Classical.choice`, `Quot.sound`).
- **Modeling scope**: `HasBidiscCoefficients` supplies a local Taylor expansion as an explicit hypothesis. By multivariable Taylor theory this holds for every Schur function, so the Lean statement is equivalent to the informal definition; that existence theorem is not formalized in Lean (see `formalization.yaml` `fidelity`).
- **Certificate verification vs. generation**: This repository contains the integer certificate and its Lean verifier; offline SDP and factorization search scripts are not included.
- **Review status**: This repository has not undergone independent review (`formalization.yaml` `review.status: unreviewed`). The exact value of $K_2$ remains open.
- **Checksums and external checking**: `SHA256SUMS.txt` covers all 75 other files in `lower-bound-lean/` (69 `.lean` files plus 6 configuration/documentation files). `comparator.json` configures external checking via Comparator; running `lake build` alone does not execute Comparator.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Solution AxiomAudit
```

Running plain `lake build` (default targets) also builds `Challenge.lean`, producing an expected warning for its single intentional Comparator `sorry` placeholder.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Portions copyright Shivam Patel (Apache-2.0). Licensed under the [Apache License, Version 2.0](../LICENSE) (`Apache-2.0`); see [`../NOTICE`](../NOTICE).
