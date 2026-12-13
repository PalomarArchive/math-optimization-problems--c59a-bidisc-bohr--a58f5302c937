# Certified Lower Bound for the Bidisc Bohr Radius (`C_59a >= 2101 / 6938`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization establishing the unconditional lower bound

$$K_2 \ge \frac{2101}{6938} = 0.3028250216200634\ldots$$

for the bidisc Bohr radius $C_{59a}$ ([`teorth/optimizationproblems` constant `59a`](https://teorth.github.io/optimizationproblems/constants/59a.html)), certifying `BddAbove` of the admissible radius set, universal Bohr admissibility `IsBohrAdmissible (2101 / 6938)` for every Schur function $f : \mathbb{D}^2 \to \overline{\mathbb{D}}$, and `(2101 : ℝ) / 6938 ≤ bohrRadius`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proofs and zero `native_decide`.

## Provenance & Comparison Benchmarks

- **Adapted mathematical framework**: Formalizes in Lean 4.36.0 the finite-dimensional commuting-contraction Ando inequality (`Ando 1963`) and its real-part positivity consequence for polynomials of commuting contractions, yielding a finite-dimensional matrix-cube dual inequality for degree-12 coefficient truncations (motivated by the bidisc Agler–Herglotz relaxation literature of `Knese 2009`, [arXiv:0909.1828](https://arxiv.org/abs/0909.1828), without formalizing an infinite-dimensional Agler kernel existence theorem), together with Newman's $2\sqrt{n}$ homogeneous slice $\ell_1$ estimate (`BidiscBohr/RootsOfUnity.lean`, `SliceCaratheodory.lean`, `FiniteAndo.lean`, `AndoInequality.lean`, `MatrixCubeDuality.lean`, `BohrReduction.lean`, `BohrMasterBridge.lean`).
- **Newly certified contribution**: Constructs and formally certifies a complete degree-12 ($91$ monomials, $88$ matrix-cube blocks reduced to $41$ variable-swap pairs and $6$ self-swap blocks) dual SDP certificate together with the exact Newman tail bound $\sum_{n \ge 13} 2\sqrt{n}\,r^n \le 18928376164 / 10^{16}$ closing $B + T < 1$ at $B = 4294959058 / 2^{32}$, verified inside the Lean 4.36.0 kernel via sharded base-$2^{76}$ Kronecker-packed integer arithmetic (`decide +kernel`) combined with exact rational replacement of rounded first-row/column entries and certified rounding margins.
- **Prior benchmarks** (an asterisk `*` denotes an unrefereed candidate entry on `teorth/optimizationproblems`):
  - **`[Kne2025]`** (Greg Knese, *Three radii associated to Schur functions on the polydisk*, Proc. Amer. Math. Soc. Ser. B 12 (2025), 48–63, [doi:10.1090/bproc/262](https://doi.org/10.1090/bproc/262)): $K_2 \ge 0.3006$.
  - **`[AF2026]`** (Bassem Abi-Farah, *Certified lower bound $K_2 \ge 0.3024$ for the Bohr radius of the bidisc*, Zenodo, 25 November 2026, [doi:10.5281/zenodo.24530633](https://doi.org/10.5281/zenodo.24530633)): degree-5 Agler–Herglotz SDP lower bound $K_2 \ge 0.3024$.
  - **`[Kir2026]`** (Will Kirschenman, *Certified degree-10 lower bound for the bidisc Bohr radius*, 26 November 2026, [pinned source](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c59-bohr-lower)): degree-10 Agler–Herglotz SDP lower bound $K_2 \ge 4192 / 13843 = 0.302824532254\ldots^*$. The unconditional Lean 4.36.0 bound $2101 / 6938$ improves these prior lower bounds strictly.

## Repository Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Complete Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `BidiscBohr/*.lean` analytic theory and certificate bridge, `BidiscBohr/Cert/*.lean` 22 parallel Mathlib-free kernel certificate shards plus global assembly, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`). See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the proof architecture and scope/limitations.
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).

## Building

```bash
cd lower-bound-lean
lake build
```

## Automation & AI Assistance

Offline numerical semidefinite programming and integer factorization scripts synthesized the degree-12 dual certificate factors ($Z_0$, $H_k$, $A_k$, $B_k$, $L$, and residual matrices) and emitted the sharded base-$2^{76}$ integer tables under `lower-bound-lean/BidiscBohr/Cert/*.lean` (outside the trusted base). Inside Lean 4.36.0, `decide +kernel` checks the packed integer factor identities, symmetry, and bounds using rounded integer entries for the prescribed first-row and first-column weights (`rHalfInt_approx`), and `CertFinalBridge.lean` replaces those entries with their exact rational values at `r = 2101/6938`, using certified rounding margins to preserve the row/column error bounds and strict residual diagonal dominance. AI assistance drafted and structured the Lean 4.36.0 analytic formalization and tactic proof scripts. See [`lower-bound-lean/formalization.yaml`](lower-bound-lean/formalization.yaml) for structured metadata.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
