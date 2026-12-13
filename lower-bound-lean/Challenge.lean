module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Basic.Real.Basic

/-!
# Certified Lower Bound for the Bidisc Bohr Radius (`C_59a`)

Challenge specification for `teorth/optimizationproblems` constant `59a` (the Bohr
radius `K_2` of the open unit bidisc `𝔻²`). Defines `unitBidisc`, `IsSchur`,
`HasBidiscCoefficients`, `finiteMajorant`, `IsBohrAdmissible`, and `bohrRadius`
matching the standard `Optim.BohrRadius` formulation, and states the unconditional
lower bound `2101 / 6938 ≤ bohrRadius` together with boundedness above of the
admissible radius set and universal admissibility `IsBohrAdmissible (2101 / 6938)`.
-/

@[expose] public section

namespace Optim.BohrRadius

/-- The open unit bidisc `𝔻² = {(z, w) ∈ ℂ × ℂ : ‖z‖ < 1 ∧ ‖w‖ < 1}`. -/
def unitBidisc : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

/-- Analytic functions from the open unit bidisc to the closed unit disc. -/
def IsSchur (f : ℂ × ℂ → ℂ) : Prop :=
  AnalyticOn ℂ f unitBidisc ∧
    ∀ p ∈ unitBidisc, ‖f p‖ ≤ 1

/-- Locally convergent bidisc Taylor expansion of `f` around `(0, 0)`. -/
def HasBidiscCoefficients (f : ℂ × ℂ → ℂ)
    (coeff : ℕ → ℕ → ℂ) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
    ∀ z w : ℂ, ‖z‖ < radius → ‖w‖ < radius →
      HasSum (fun i : ℕ × ℕ =>
        coeff i.1 i.2 * z ^ i.1 * w ^ i.2) (f (z, w))

/-- Finite rectangular partial sum of the absolute Bohr majorant at `radius`. -/
noncomputable def finiteMajorant
    (coeff : ℕ → ℕ → ℂ) (radius : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    ∑ k ∈ Finset.range (N + 1),
      ‖coeff j k‖ * radius ^ (j + k)

/-- Universal Bohr admissibility of a radius `radius` over all Schur functions on `𝔻²`. -/
def IsBohrAdmissible (radius : ℝ) : Prop :=
  ∀ (f : ℂ × ℂ → ℂ) (coeff : ℕ → ℕ → ℂ),
    IsSchur f → HasBidiscCoefficients f coeff →
      ∀ N : ℕ, finiteMajorant coeff radius N ≤ 1

/-- The bidisc Bohr radius `K_2`, defined as the supremum of admissible positive radii. -/
noncomputable def bohrRadius : ℝ :=
  sSup (insert 0 {radius : ℝ | 0 < radius ∧ IsBohrAdmissible radius})

/-- Unconditional lower bound `K_2 ≥ 2101 / 6938 = 0.30282502162...` for the
bidisc Bohr radius `C_59a`, together with `BddAbove` of the admissible set and
universal Bohr admissibility `IsBohrAdmissible (2101 / 6938)`. -/
theorem c59a_bidisc_bohr_lower_bound :
    BddAbove (insert 0 {radius : ℝ | 0 < radius ∧ IsBohrAdmissible radius}) ∧
    IsBohrAdmissible ((2101 : ℝ) / 6938) ∧
    (2101 : ℝ) / 6938 ≤ bohrRadius := by
  sorry

end Optim.BohrRadius
