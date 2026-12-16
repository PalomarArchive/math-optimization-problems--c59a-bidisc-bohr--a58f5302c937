module

/-
The six shared interface definitions (`unitBidisc`, `IsSchur`, `HasBidiscCoefficients`,
`finiteMajorant`, `IsBohrAdmissible`, `bohrRadius`) follow Shivam Patel's formulation in
`Shivamshaiv/bidisc-bohr-certificate` (commit 27464dce, Apache License, Version 2.0).
Modified and extended with lower-bound lemmas by G. Du, 2026, for Lean 4.36.0;
see NOTICE and LICENSE.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Basic.Real.Basic
import BidiscBohr.KroneckerMatMul

@[expose] public section

namespace Optim.BohrRadius

def unitBidisc : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

def IsSchur (f : ℂ × ℂ → ℂ) : Prop :=
  AnalyticOn ℂ f unitBidisc ∧
    ∀ p ∈ unitBidisc, ‖f p‖ ≤ 1

def HasBidiscCoefficients (f : ℂ × ℂ → ℂ)
    (coeff : ℕ → ℕ → ℂ) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
    ∀ z w : ℂ, ‖z‖ < radius → ‖w‖ < radius →
      HasSum (fun i : ℕ × ℕ =>
        coeff i.1 i.2 * z ^ i.1 * w ^ i.2) (f (z, w))

noncomputable def finiteMajorant
    (coeff : ℕ → ℕ → ℂ) (radius : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    ∑ k ∈ Finset.range (N + 1),
      ‖coeff j k‖ * radius ^ (j + k)

def IsBohrAdmissible (radius : ℝ) : Prop :=
  ∀ (f : ℂ × ℂ → ℂ) (coeff : ℕ → ℕ → ℂ),
    IsSchur f → HasBidiscCoefficients f coeff →
      ∀ N : ℕ, finiteMajorant coeff radius N ≤ 1

noncomputable def bohrRadius : ℝ :=
  sSup (insert 0 {radius : ℝ | 0 < radius ∧ IsBohrAdmissible radius})

theorem bddAbove_admissibleSet :
    BddAbove (insert 0 {radius : ℝ | 0 < radius ∧ IsBohrAdmissible radius}) := by
  refine ⟨1, ?_⟩
  intro r hr
  rcases hr with rfl | ⟨hr_pos, hr_adm⟩
  · norm_num
  · let f : ℂ × ℂ → ℂ := fun p => p.1
    let coeff : ℕ → ℕ → ℂ := fun j k => if j = 1 ∧ k = 0 then 1 else 0
    have hf : IsSchur f := by
      refine ⟨?_, ?_⟩
      · exact (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticOn _
      · intro p hp
        exact le_of_lt hp.1
    have hcoeff : HasBidiscCoefficients f coeff := by
      refine ⟨1, zero_lt_one, le_rfl, fun z w _ _ => ?_⟩
      have hsub : (fun i : ℕ × ℕ => coeff i.1 i.2 * z ^ i.1 * w ^ i.2) =
          fun i : ℕ × ℕ => if i = (1, 0) then z else 0 := by
        ext ⟨j, k⟩
        by_cases h : j = 1 ∧ k = 0
        · rcases h with ⟨rfl, rfl⟩
          simp [coeff]
        · have hne : (j, k) ≠ (1, 0) := by
            intro heq
            exact h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          simp [coeff, h, hne]
      rw [hsub]
      exact hasSum_ite_eq (1, 0) z
    have h1 : finiteMajorant coeff r 1 ≤ 1 := hr_adm f coeff hf hcoeff 1
    have hval : finiteMajorant coeff r 1 = r := by
      unfold finiteMajorant
      simp [Finset.sum_range_succ, coeff]
    linarith

theorem le_bohrRadius_of_admissible {r : ℝ} (hr : 0 < r) (hadm : IsBohrAdmissible r) :
    r ≤ bohrRadius := by
  exact le_csSup bddAbove_admissibleSet (Set.mem_insert_of_mem 0 ⟨hr, hadm⟩)

lemma finiteMajorant_le_diagSum {coeff : ℕ → ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    finiteMajorant coeff r N ≤
      ∑ n ∈ Finset.range (2 * N + 1),
        (∑ j ∈ Finset.range (n + 1), ‖coeff j (n - j)‖) * r ^ n := by
  unfold finiteMajorant
  rw [← Finset.sum_product']
  have hsub : Finset.range (N + 1) ×ˢ Finset.range (N + 1) ⊆
      ((Finset.range (2 * N + 1)).sigma (fun n => Finset.range (n + 1))).image
        (fun p => (p.2, p.1 - p.2)) := by
    intro ⟨j, k⟩ hjk
    simp only [Finset.mem_product, Finset.mem_range] at hjk
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
    refine ⟨⟨j + k, j⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
    exact Prod.ext rfl (Nat.add_sub_cancel_left j k)
  have hle : ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖coeff x.1 x.2‖ * r ^ (x.1 + x.2) ≤
      ∑ x ∈ ((Finset.range (2 * N + 1)).sigma (fun n => Finset.range (n + 1))).image
          (fun p => (p.2, p.1 - p.2)),
        ‖coeff x.1 x.2‖ * r ^ (x.1 + x.2) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ?_
    positivity
  refine hle.trans_eq ?_
  rw [Finset.sum_image]
  · rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hadd : j + (n - j) = n := Nat.add_sub_of_le hjn
    rw [hadd]
  · intro ⟨n₁, j₁⟩ h₁ ⟨n₂, j₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    have hj : j₁ = j₂ := congrArg Prod.fst heq
    have hk : n₁ - j₁ = n₂ - j₂ := congrArg Prod.snd heq
    have hn : n₁ = n₂ := by omega
    subst hn hj
    rfl

end Optim.BohrRadius
