module

/-
The six shared interface definitions (`unitBidisc`, `IsSchur`, `HasBidiscCoefficients`,
`finiteMajorant`, `IsBohrAdmissible`, `bohrRadius`) follow Shivam Patel's formulation in
`Shivamshaiv/bidisc-bohr-certificate` (commit 27464dce, Apache License, Version 2.0).
Modified and adapted by G. Du, 2026, for Lean 4.36.0; see NOTICE and LICENSE.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Basic.Real.Basic

/-!
# Bidisc Bohr Radius (`C_59`, entry `59a`): Lower-Bound Challenge

Comparator specification for `teorth/optimizationproblems` entry `59a` (the Bohr
radius `K_2` of the open unit bidisc `𝔻²`).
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

/-- Finite square partial sum of the absolute Bohr majorant at `radius`. -/
noncomputable def finiteMajorant
    (coeff : ℕ → ℕ → ℂ) (radius : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    ∑ k ∈ Finset.range (N + 1),
      ‖coeff j k‖ * radius ^ (j + k)

/-- Bohr inequality at `radius` for every Schur function with the specified local expansion. -/
def IsBohrAdmissible (radius : ℝ) : Prop :=
  ∀ (f : ℂ × ℂ → ℂ) (coeff : ℕ → ℕ → ℂ),
    IsSchur f → HasBidiscCoefficients f coeff →
      ∀ N : ℕ, finiteMajorant coeff radius N ≤ 1

/-- The bidisc Bohr radius `K_2`, defined as the supremum of admissible positive radii. -/
noncomputable def bohrRadius : ℝ :=
  sSup (insert 0 {radius : ℝ | 0 < radius ∧ IsBohrAdmissible radius})

/-- Target bound: the admissible radius set is bounded above, `2101 / 6938` is admissible,
and `2101 / 6938 ≤ bohrRadius`. -/
theorem c59a_bidisc_bohr_lower_bound :
    BddAbove (insert 0 {radius : ℝ | 0 < radius ∧ IsBohrAdmissible radius}) ∧
    IsBohrAdmissible ((2101 : ℝ) / 6938) ∧
    (2101 : ℝ) / 6938 ≤ bohrRadius := by
  sorry

end Optim.BohrRadius
