# Certified Lower Bound for the Bidisc Bohr Radius (`C_59a >= 2101 / 6938`)

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound` for [`teorth/optimizationproblems` constant `59a`](https://teorth.github.io/optimizationproblems/constants/59a.html) (the Bohr radius $K_2$ of the open unit bidisc $\mathbb{D}^2$):

$$K_2 \ge \frac{2101}{6938} = 0.3028250216200634\ldots,$$

verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proofs and zero `native_decide`.

## Provenance & Comparison Benchmarks

- **Adapted mathematical framework**: Extends the truncated Agler–Herglotz SDP / matrix-cube relaxation line of `[AF2026]` (degree 5) and `[Kir2026]` (degree 10) to degree 12, formalizing in Lean 4.36.0 the finite-dimensional commuting-contraction Ando inequality (`Ando 1963`) and real-part nonnegativity for polynomials of commuting contractions (motivated by the bidisc Agler–Herglotz framework of `Knese 2009`, [arXiv:0909.1828](https://arxiv.org/abs/0909.1828), without formalizing an existence theorem for positive Agler kernels), together with the discrete-Parseval homogeneous slice bound $\|H_n\|_1 \le 2\sqrt{n}$ (as used in `[Kir2026]`, proved here via `BidiscBohr.RootsOfUnity.newman_l1_le_two_sqrt` and `BidiscBohr.BohrReduction.herglotz_l1_le_two_sqrt`).
- **Newly certified contribution**: Constructs and formally certifies a degree-12 ($n = 91$ monomials, $88$ matrix-cube blocks reduced via bidisc variable-swap symmetry to $41$ swap pairs plus $6$ self-swap blocks) matrix-cube dual SDP upper bound $\sum_{n=1}^{12} r^n \|H_n\|_1 \le B = 4294959058 / 2^{32}$ for the truncated majorant (yielding the Bohr radius lower bound $K_2 \ge 2101 / 6938$), combined with the certified Newman tail bound $\sum_{n \ge 13} r^n \|H_n\|_1 \le T = 18928376164 / 10^{16}$ satisfying $B + T < 1$, verified inside the Lean 4.36.0 kernel via sharded base-$2^{76}$ Kronecker-packed integer checks (`decide +kernel`) together with exact rational first-row/column replacement and certified rounding margins.
- **Prior benchmarks** (an asterisk `*` denotes an unrefereed candidate entry on `teorth/optimizationproblems`):
  - **`[Kne2025]`** (Greg Knese, *Three radii associated to Schur functions on the polydisk*, Proc. Amer. Math. Soc. Ser. B 12 (2025), 48–63, [doi:10.1090/bproc/262](https://doi.org/10.1090/bproc/262)): $K_2 \ge 0.3006$.
  - **`[AF2026]`** (Bassem Abi-Farah, *Certified lower bound $K_2 \ge 0.3024$ for the Bohr radius of the bidisc*, Zenodo, 25 November 2026, [doi:10.5281/zenodo.24530633](https://doi.org/10.5281/zenodo.24530633)): degree-5 Agler–Herglotz SDP lower bound $K_2 \ge 0.3024$.
  - **`[Kir2026]`** (Will Kirschenman, *Certified degree-10 lower bound for the bidisc Bohr radius*, 26 November 2026, [pinned source](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c59-bohr-lower)): degree-10 Agler–Herglotz SDP lower bound $K_2 \ge 4192 / 13843 = 0.302824532254\ldots^*$.

## Proof Architecture

1. **Schur-to-Herglotz Reduction & Newman's Slice Bound (`BidiscBohr/Defs.lean`, `RootsOfUnity.lean`, `SliceCaratheodory.lean`)**:
   - Reduces universal Bohr admissibility for Schur functions $f : \mathbb{D}^2 \to \overline{\mathbb{D}}$ to bounding $\sum_{n \ge 1} r^n \|H_n\|_1 \le 1$ for normalized Herglotz functions $\operatorname{Re} H > 0$, $H(0) = 1$, and establishes `bddAbove_admissibleSet`.
   - Proves discrete Parseval on $n$-th roots of unity, Carathéodory coefficient bounds on univariate slices, and Newman's homogeneous polynomial bound $\|H_n\|_1 \le 2\sqrt{n}$ for all $n \ge 1$.
2. **Commuting-Contraction Ando Inequality & Finite-Dimensional Matrix-Cube Duality (`BidiscBohr/FiniteAndo.lean`, `AndoInequality.lean`, `MatrixCubeDuality.lean`, `BohrReduction.lean`, `BohrMasterBridge.lean`)**:
   - Proves the finite-dimensional commuting-contraction Ando inequality and applies real-part positivity for polynomials evaluated at commuting contractions to derive a finite-dimensional dual inequality for the $91$-monomial degree-12 coefficient truncation (inspired by the Agler–Herglotz relaxation of `Knese 2009`, without requiring an Agler kernel existence theorem).
   - Reduces `IsBohrAdmissible (2101 / 6938)` to exhibiting degree-12 dual matrices $(Z_0, H_k, A_k, B_k, L)$ with strict Gershgorin diagonal dominance of the residual matrix and exact closure against the degree-13 Newman tail.
3. **Exact Newman Tail Certification (`BidiscBohr/NewmanTailCert.lean`)**:
   - Certifies $28$ integer square-root upper bounds for $13 \le n \le 40$ at scale $10^8$ via `decide` and combines them with the geometric majorant $\sum_{n \ge 41} 2 n r^n \le 2 r^{41} (41 - 40r)/(1 - r)^2$ to prove $\sum_{n=13}^{N} 2\sqrt{n}\,r^n \le 18928376164 / 10^{16}$ for all $N$.
4. **Sharded Base-$2^{76}$ Kronecker-Packed Matrix-Cube Kernel Certificate (`BidiscBohr/MatrixCubeBridge.lean`, `KroneckerMatMul.lean`, `CertParams.lean`, `CertGeometry.lean`, `CertSoundness.lean`, `CertFinalBridge.lean`, `BidiscBohr/Cert/*.lean`, `CertAssembly.lean`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Encodes every $91 \times R$ factor product $A_k B_k^\top$, $A_k A_k^\top$, $B_k B_k^\top$, and $L L^\top$ as an exact single-row linear combination of base-$2^{76}$ packed columns, verified by Mathlib-free `decide +kernel` leaves across `22` parallel shards (`Shard00..Shard21`, `4` cubes per shard), exploiting block-reversal variable-swap symmetry (`swapMat91`) so only $47$ distinct $H_k$ matrices are stored.
   - `MainData.lean` and `AssemblyCheck.lean` run the packed integer checks on rounded first-row/column target weights (`rHalfInt_approx` in `CertGeometry.lean`), verifying $Z_0$ symmetry/borders, $L$ bounds, packed error/residual checks, and the base-$2^{76}$ global assembly identity across all `91` rows. `CertFinalBridge.lean` (`mkZ0`, `mkH`, `cubeCert_E_entry`, `global_Res_diagDom`) then replaces those rounded first-row and first-column entries with their exact rational values at `r = 2101/6938` and uses certified rounding margins to preserve the row/column error bounds and strict Gershgorin diagonal dominance of the global $91 \times 91$ residual; `CertAssembly.lean` closes `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound`.

## Scope & Limitations

- The Lean theorem `Optim.BohrRadius.c59a_bidisc_bohr_lower_bound` proves `BddAbove` of the admissible radius set, universal admissibility `IsBohrAdmissible (2101 / 6938)` for every Schur function on the open unit bidisc $\mathbb{D}^2$, and `(2101 : ℝ) / 6938 ≤ bohrRadius`.
- This formalization establishes an unconditional lower bound on $K_2$ and does not formalize an upper bound on $K_2$ or determine the exact value of the bidisc Bohr radius.

## Building

```bash
lake build
```

## Automation & AI Assistance

Offline numerical semidefinite programming and integer factorization scripts constructed the degree-12 certificate data and sharded base-$2^{76}$ integer tables under `BidiscBohr/Cert/*.lean` (outside the trusted base). Inside Lean 4.36.0, `decide +kernel` verifies the packed integer tables (with rounded first-row/column weights), and `CertFinalBridge.lean` replaces those weights with their exact rational values at `2101/6938` using certified rounding margins to preserve the matrix error bounds and strict residual dominance. AI assistance drafted and structured the Lean 4.36.0 analytic formalization and tactic proof scripts; see `formalization.yaml` for structured automation metadata.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
