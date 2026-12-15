# Degree-12 Matrix-Cube Lower Bound for the Bidisc Bohr Radius

We prove in Lean 4 that the Bohr radius $K_2$ of the open unit bidisc $\mathbb{D}^2$ (denoted $C_{59}$ in [`teorth/optimizationproblems` entry `59a`](https://teorth.github.io/optimizationproblems/constants/59a.html)) satisfies

$$K_2 \ge \frac{2101}{6938} = 0.3028250216200634\ldots$$

Specifically, `Solution.lean` proves `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound`: boundedness above (`BddAbove`) of the admissible radius set, `IsBohrAdmissible (2101 / 6938)`, and `2101 / 6938 ≤ bohrRadius`.

## Method and Prior Bounds

This formalization extends the truncated matrix-cube relaxation of Abi-Farah (`[AF2026]`, degree 5) and Kirschenman (`[Kir2026]`, degree 10) to degree 12. At degree 12 there are $\binom{14}{2} = 91$ monomials; removing the constant term and the two linear terms handled by phase normalization leaves 88 coupled matrix-cube blocks, which variable-swap symmetry reduces to 6 self-swap blocks and 41 swap pairs (47 distinct representative matrices stored explicitly).

Using Andô's dilation argument (1963; background on Schur kernel decompositions: Knese 2009), the proof establishes an Andô-type real-part positivity theorem (`Optim.BohrRadius.ando_poly_re_nonneg`): if a polynomial has nonnegative real part on the distinguished boundary $|z| = |w| = 1$, then its evaluation at any two commuting finite-dimensional contractions has nonnegative real part. This finite-dimensional argument avoids formalizing the infinite-dimensional Agler decomposition theorem. For homogeneous degrees $n \ge 13$, the proof derives the slice $\ell^1$ bound $\|H_n\|_1 \le 2\sqrt{n}$ via Carathéodory bounds and discrete Parseval on $n$-th roots of unity (identifier prefix `newman_` is an internal module/lemma naming convention for this Carathéodory–Parseval slice bound).

Prior bounds (an asterisk `*` indicates limited independent verification under `teorth/optimizationproblems` conventions; review status of this entry: unreviewed):

- **G. Knese (2025)** (`[Kne2025]`, *Three radii associated to Schur functions on the polydisk*, Proc. Amer. Math. Soc. Ser. B 12 (2025), no. 5, 48–63, [doi:10.1090/bproc/262](https://doi.org/10.1090/bproc/262)): $K_2 \ge 0.3006$.
- **B. Abi-Farah (2026)** (`[AF2026]`, Zenodo, 25 Nov 2026, [doi:10.5281/zenodo.24530633](https://doi.org/10.5281/zenodo.24530633)): degree-5 matrix-cube lower bound $K_2 \ge 0.3024$.
- **W. Kirschenman (2026)** (`[Kir2026]`, 26 Nov 2026, [pinned source](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c59-bohr-lower)): degree-10 lower bound $K_2 \ge 4192/13843 = 0.302824532254\ldots^*$.

The degree-12 bound $2101/6938$ improves `[Kir2026]` by $47/96042734 \approx 4.89 \times 10^{-7}$. With truncated degree-12 budget $B = 4294959058 / 2^{32}$ and tail budget $T = 18928376164 / 10^{16}$, Lean proves $B + T \le 1$, where the exact rational margin is $1 - B - T = 8264491342423 / 327680000000000000000 \approx 2.522 \times 10^{-8}$.

## Proof Overview

1. **Schur-to-Herglotz reduction and slice $\ell^1$ bound (`Defs`, `RootsOfUnity`, `SliceCaratheodory`, `BohrReduction`, `BohrMasterBridge`)**:
   Evaluating at $f(z, w) = z$ gives `bddAbove_admissibleSet` ($K_2 \le 1$). After phase normalization (treating unimodular constant functions separately), coefficient estimates on the Herglotz transform $H = (1 - g)/(1 - a)$ ($a = g(0) < 1$, $\operatorname{Re} H \ge 0$) establish the Carathéodory–Parseval slice bound $\|H_n\|_1 \le 2\sqrt{n}$ (`Optim.BohrRadius.newman_l1_le_two_sqrt`, `Optim.BohrRadius.herglotz_l1_le_two_sqrt`).
2. **Commuting-contraction positivity and matrix-cube duality (`FiniteAndo`, `AndoInequality`, `MatrixCubeDuality`, `BohrMasterBridge`)**:
   Proves `Optim.BohrRadius.ando_poly_re_nonneg` for polynomials with $\operatorname{Re} p(z, w) \ge 0$ on $|z| = |w| = 1$ evaluated at commuting finite-dimensional contractions, deriving the degree-12 matrix-cube dual inequality reducing `IsBohrAdmissible (2101/6938)` to strictly diagonally dominant residual matrices across all unit complex phase assignments and $B + T \le 1$.
3. **Tail upper bound for $n \ge 13$ (`NewmanTailCert`)**:
   Certifies 28 integer square-root upper bounds ($13 \le n \le 40$) at scale $10^8$ via `decide` and combines them with $\sqrt{n} \le n$ and the arithmetico-geometric sum $\sum_{n \ge 41} n r^n = r^{41}(41 - 40r)/(1 - r)^2$ to define a rational tail upper bound $U$ satisfying $T - U \approx 2.22 \times 10^{-17}$, proving $\sum_{n=13}^{L} 2\sqrt{n}\,r^n \le T$ for every finite $L$.
4. **Integer certificate and matrix inequalities (`MatrixCubeBridge`, `KroneckerMatMul`, `CertParams`, `CertGeometry`, `CertSoundness`, `CertFinalBridge`, `BidiscBohr/Cert/*`, `CertAssembly`, `Solution`, `AxiomAudit`)**:
   - The 22 shard modules (`Shard00`–`Shard21`, 4 blocks each, using base-$2^{76}$ Kronecker-packed columns; 47 representative $H_k$ matrices stored explicitly and the remaining 41 obtained by variable swap via `swapMat91`) check the cube weights and factorization identities.
   - `MainData.lean` checks the main matrix and residual bounds, and `AssemblyCheck.lean` verifies their assembly. `CertGeometry.lean` and `CertFinalBridge.lean` establish the weight approximation bounds.
   - `CertFinalBridge.lean` (`mkZ0`, `mkH`, `cubeCert_E_entry`, `global_Res_diagDom`) lifts the integer checks to real-matrix inequalities, replaces the rounded weights by exact rational values at $r = 2101/6938$, and proves that the residual diagonal-dominance margin after exact weight replacement is at least $25195569474 / 2^{62} \approx 5.46 \times 10^{-9}$.
   - `CertAssembly.lean` proves admissibility (`Optim.BohrRadius.bohrRadius_c59a_certified`), and `Solution.lean` adds boundedness of the admissible set to prove `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound`.

## Verification, Scope, and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0 (44 `.lean` files total; use `Solution.lean` to check the full certificate, as `BidiscBohr.lean` does not import `CertAssembly`).

- `Solution.lean` and its 40 transitively imported proof modules contain no `sorry` or `native_decide`; `Solution.lean` does not import `Challenge.lean`. The main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound` (printed by `AxiomAudit.lean`).
- **Modeling scope**: The formal statement takes a local Taylor expansion (`HasBidiscCoefficients`) as explicit input; a general existence theorem for bidisc Taylor expansions of Schur functions is outside the scope of this repository (see `formalization.yaml` `fidelity`).
- **Certificate verification vs. generation**: This repository contains the integer certificate and its Lean verifier; offline SDP and factorization search scripts are not included.
- The exact value of $K_2$ remains open.
- `SHA256SUMS.txt` covers the 50 files in `lower-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Solution AxiomAudit
```

Running `lake build` also builds `Challenge.lean`, whose single intentional Comparator `sorry` placeholder produces one expected warning.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
