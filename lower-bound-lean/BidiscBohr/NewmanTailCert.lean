module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
import BidiscBohr.RootsOfUnity

@[expose] public section

namespace Optim.BohrRadius

def newmanRNum : ℕ := 2101
def newmanRDen : ℕ := 6938
def newmanS8 : ℕ := 100000000
def newmanTailNum : ℕ := 18928376164
def newmanTailDen : ℕ := 10000000000000000

def newmanSqrtUpper : ℕ → ℕ
  | 13 => 360555128
  | 14 => 374165739
  | 15 => 387298335
  | 16 => 400000000
  | 17 => 412310563
  | 18 => 424264069
  | 19 => 435889895
  | 20 => 447213596
  | 21 => 458257570
  | 22 => 469041576
  | 23 => 479583153
  | 24 => 489897949
  | 25 => 500000000
  | 26 => 509901952
  | 27 => 519615243
  | 28 => 529150263
  | 29 => 538516481
  | 30 => 547722558
  | 31 => 556776437
  | 32 => 565685425
  | 33 => 574456265
  | 34 => 583095190
  | 35 => 591607979
  | 36 => 600000000
  | 37 => 608276254
  | 38 => 616441401
  | 39 => 624499800
  | 40 => 632455533
  | _ => 0

private def checkSqrtUpperAll : Bool :=
  (List.range 28).all fun k =>
    let n := k + 13
    let sq := newmanSqrtUpper n
    n * newmanS8 * newmanS8 ≤ sq * sq

private lemma checkSqrtUpperAll_true : checkSqrtUpperAll = true := by decide

private lemma sqrt_le_newmanSqrtUpper (n : ℕ) (h1 : 13 ≤ n) (h2 : n ≤ 40) :
    Real.sqrt (n : ℝ) ≤ (newmanSqrtUpper n : ℝ) / (newmanS8 : ℝ) := by
  have hmem : n - 13 ∈ List.range 28 := List.mem_range.mpr (by omega)
  have hchk := List.all_eq_true.mp checkSqrtUpperAll_true (n - 13) hmem
  have heq : n - 13 + 13 = n := by omega
  rw [heq] at hchk
  have hnat : n * newmanS8 * newmanS8 ≤ newmanSqrtUpper n * newmanSqrtUpper n :=
    of_decide_eq_true hchk
  have hR : (n : ℝ) * (newmanS8 : ℝ) ^ 2 ≤ (newmanSqrtUpper n : ℝ) ^ 2 := by
    have : ((n * newmanS8 * newmanS8 : ℕ) : ℝ) ≤ ((newmanSqrtUpper n * newmanSqrtUpper n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at this
    nlinarith
  have hS8 : (0 : ℝ) < newmanS8 := by norm_num [newmanS8]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, le_div_iff₀ (pow_pos hS8 2)]
  exact hR

private lemma sum_nat_mul_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (M L : ℕ) :
    ∑ n ∈ Finset.Icc M L, (n : ℝ) * r ^ n ≤
      r ^ M * ((M : ℝ) - ((M : ℝ) - 1) * r) / (1 - r) ^ 2 := by
  have h1mr : 0 < 1 - r := by linarith
  have htele : ∀ m : ℕ,
      (1 - r) ^ 2 * (∑ k ∈ Finset.range m, ((M + k : ℕ) : ℝ) * r ^ k) +
        r ^ m * (((M + m : ℕ) : ℝ) * (1 - r) + r) =
      (M : ℝ) - ((M : ℝ) - 1) * r := by
    intro m
    induction m with
    | zero => simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hcast1 : ((M + (m + 1) : ℕ) : ℝ) = ((M + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast1, pow_succ]
      linear_combination ih
  have hbase : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ((M + k : ℕ) : ℝ) * r ^ k ≤
        ((M : ℝ) - ((M : ℝ) - 1) * r) / (1 - r) ^ 2 := by
    intro m
    have hrem : 0 ≤ r ^ m * (((M + m : ℕ) : ℝ) * (1 - r) + r) := by positivity
    have h1 := htele m
    rw [le_div_iff₀ (pow_pos h1mr 2)]
    nlinarith
  by_cases hML : M ≤ L
  · have hbij : Finset.Icc M L = (Finset.range (L + 1 - M)).image (fun k => M + k) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨n - M, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
    have hpull : ∑ k ∈ Finset.range (L + 1 - M), ((M + k : ℕ) : ℝ) * r ^ (M + k) =
        r ^ M * ∑ k ∈ Finset.range (L + 1 - M), ((M + k : ℕ) : ℝ) * r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]; ring
    rw [hpull, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hbase (L + 1 - M)) (pow_nonneg hr0.le _)
  · have hemp : Finset.Icc M L = ∅ := Finset.Icc_eq_empty hML
    rw [hemp, Finset.sum_empty]
    have hnum : 0 ≤ (M : ℝ) - ((M : ℝ) - 1) * r := by
      have : (M : ℝ) - ((M : ℝ) - 1) * r = (M : ℝ) * (1 - r) + r := by ring
      rw [this]; positivity
    exact div_nonneg (mul_nonneg (pow_nonneg hr0.le _) hnum) (pow_nonneg h1mr.le 2)

private def newmanHeadSumNat : ℕ :=
  (List.range 28).foldl
    (fun acc k => acc * newmanRDen + 2 * newmanSqrtUpper (k + 13) * newmanRNum ^ (k + 13) *
      newmanRDen ^ (27 - k))
    0

private def newmanHeadExactNat : ℕ :=
  (List.range 28).foldl
    (fun acc k => acc + 2 * newmanSqrtUpper (k + 13) * newmanRNum ^ (k + 13) * newmanRDen ^ (28 - k))
    0

private lemma newman_budget_nat :
    (newmanHeadExactNat * (newmanRDen - newmanRNum) ^ 2 +
      2 * newmanS8 * newmanRNum ^ 41 * (41 * newmanRDen - 40 * newmanRNum) * newmanRDen) *
      newmanTailDen ≤
    newmanTailNum * newmanS8 * newmanRDen ^ 41 * (newmanRDen - newmanRNum) ^ 2 := by
  decide

private lemma newmanHeadExactNat_eq_sum :
    (newmanHeadExactNat : ℝ) =
      ∑ k ∈ Finset.range 28,
        (2 * (newmanSqrtUpper (k + 13) : ℝ) * (newmanRNum : ℝ) ^ (k + 13) *
          (newmanRDen : ℝ) ^ (28 - k)) := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      ((l.foldl (fun acc k => acc + 2 * newmanSqrtUpper (k + 13) * newmanRNum ^ (k + 13) *
        newmanRDen ^ (28 - k)) init : ℕ) : ℝ) =
      (init : ℝ) + (l.map fun k => (2 * (newmanSqrtUpper (k + 13) : ℝ) *
        (newmanRNum : ℝ) ^ (k + 13) * (newmanRDen : ℝ) ^ (28 - k))).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      push_cast
      ring
  unfold newmanHeadExactNat
  rw [hfold, Nat.cast_zero, zero_add]
  have hrange : ∀ m : ℕ,
      ((List.range m).map fun k => (2 * (newmanSqrtUpper (k + 13) : ℝ) *
        (newmanRNum : ℝ) ^ (k + 13) * (newmanRDen : ℝ) ^ (28 - k))).sum =
      ∑ k ∈ Finset.range m, (2 * (newmanSqrtUpper (k + 13) : ℝ) *
        (newmanRNum : ℝ) ^ (k + 13) * (newmanRDen : ℝ) ^ (28 - k)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Finset.sum_range_succ]
  exact hrange 28

theorem newman_tail_le_c59a :
    ∀ L : ℕ, ∑ n ∈ Finset.Icc 13 L, 2 * Real.sqrt (n : ℝ) * ((2101 / 6938 : ℝ)) ^ n ≤
      (18928376164 / 10000000000000000 : ℝ) := by
  intro L
  let r : ℝ := (newmanRNum : ℝ) / (newmanRDen : ℝ)
  have hr_eq : (2101 / 6938 : ℝ) = r := by norm_num [r, newmanRNum, newmanRDen]
  rw [hr_eq]
  have hr0 : 0 < r := by norm_num [r, newmanRNum, newmanRDen]
  have hr1 : r < 1 := by norm_num [r, newmanRNum, newmanRDen]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 13 L) (· ≤ 40)]
  have hpart1 : ∑ n ∈ (Finset.Icc 13 L).filter (· ≤ 40), 2 * Real.sqrt (n : ℝ) * r ^ n ≤
      ∑ k ∈ Finset.range 28, 2 * ((newmanSqrtUpper (k + 13) : ℝ) / (newmanS8 : ℝ)) * r ^ (k + 13) := by
    have hsub : (Finset.Icc 13 L).filter (· ≤ 40) ⊆ Finset.Icc 13 40 := by
      intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 2 * Real.sqrt (n : ℝ) * r ^ n) hsub
      fun n _ _ => mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (n : ℝ))) (pow_nonneg hr0.le n)
    have h2 : ∑ n ∈ Finset.Icc (13 : ℕ) 40, 2 * Real.sqrt (n : ℝ) * r ^ n ≤
        ∑ n ∈ Finset.Icc (13 : ℕ) 40, 2 * ((newmanSqrtUpper n : ℝ) / (newmanS8 : ℝ)) * r ^ n := by
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hsq := sqrt_le_newmanSqrtUpper n hn.1 hn.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (pow_nonneg hr0.le _)
    have hbij : Finset.Icc 13 40 = (Finset.range 28).image (fun k => k + 13) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨ha, hb⟩; exact ⟨n - 13, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)] at h2
    exact h1.trans h2
  have hpart2 : ∑ n ∈ (Finset.Icc 13 L).filter (fun n => ¬ n ≤ 40), 2 * Real.sqrt (n : ℝ) * r ^ n ≤
      2 * (r ^ 41 * ((41 : ℝ) - 40 * r) / (1 - r) ^ 2) := by
    have hsub : (Finset.Icc 13 L).filter (fun n => ¬ n ≤ 40) ⊆ Finset.Icc 41 L := by
      intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 2 * Real.sqrt (n : ℝ) * r ^ n) hsub
      fun n _ _ => mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (n : ℝ))) (pow_nonneg hr0.le n)
    have h2 : ∑ n ∈ Finset.Icc 41 L, 2 * Real.sqrt (n : ℝ) * r ^ n ≤
        2 * ∑ n ∈ Finset.Icc 41 L, (n : ℝ) * r ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have := (Finset.mem_Icc.mp hn).1
        exact_mod_cast (by omega : 1 ≤ n)
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      have hrp : 0 ≤ r ^ n := pow_nonneg hr0.le _
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left (sum_nat_mul_pow_le hr0 hr1 41 L) (by norm_num : (0 : ℝ) ≤ 2)
    have h41 : ((41 : ℕ) : ℝ) - (((41 : ℕ) : ℝ) - 1) * r = (41 : ℝ) - 40 * r := by norm_num
    rw [h41] at h3
    exact h1.trans (h2.trans h3)
  have hhead_id : ∑ k ∈ Finset.range 28,
      2 * ((newmanSqrtUpper (k + 13) : ℝ) / (newmanS8 : ℝ)) * r ^ (k + 13) =
      (newmanHeadExactNat : ℝ) / ((newmanS8 : ℝ) * (newmanRDen : ℝ) ^ 41) := by
    rw [newmanHeadExactNat_eq_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk28 : k < 28 := Finset.mem_range.mp hk
    have hden_ne : (newmanRDen : ℝ) ≠ 0 := by norm_num [newmanRDen]
    have hS8_ne : (newmanS8 : ℝ) ≠ 0 := by norm_num [newmanS8]
    have hexp : (newmanRDen : ℝ) ^ 41 = (newmanRDen : ℝ) ^ (k + 13) * (newmanRDen : ℝ) ^ (28 - k) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [r]
    rw [div_pow, hexp]
    field_simp [hden_ne, hS8_ne]
  have htail_id : 2 * (r ^ 41 * ((41 : ℝ) - 40 * r) / (1 - r) ^ 2) =
      (2 * (newmanRNum : ℝ) ^ 41 * (41 * (newmanRDen : ℝ) - 40 * (newmanRNum : ℝ)) * (newmanRDen : ℝ)) /
        ((newmanRDen : ℝ) ^ 41 * ((newmanRDen : ℝ) - (newmanRNum : ℝ)) ^ 2) := by
    have hden_ne : (newmanRDen : ℝ) ≠ 0 := by norm_num [newmanRDen]
    have hdiff_ne : (newmanRDen : ℝ) - (newmanRNum : ℝ) ≠ 0 := by norm_num [newmanRDen, newmanRNum]
    have h1mr_ne : 1 - r ≠ 0 := by linarith
    dsimp only [r] at h1mr_ne ⊢
    rw [div_pow]
    field_simp [hden_ne, hdiff_ne, h1mr_ne]
  have hcomb : (newmanHeadExactNat : ℝ) / ((newmanS8 : ℝ) * (newmanRDen : ℝ) ^ 41) +
      (2 * (newmanRNum : ℝ) ^ 41 * (41 * (newmanRDen : ℝ) - 40 * (newmanRNum : ℝ)) * (newmanRDen : ℝ)) /
        ((newmanRDen : ℝ) ^ 41 * ((newmanRDen : ℝ) - (newmanRNum : ℝ)) ^ 2) ≤
      (newmanTailNum : ℝ) / (newmanTailDen : ℝ) := by
    have hnatR : (((newmanHeadExactNat * (newmanRDen - newmanRNum) ^ 2 +
        2 * newmanS8 * newmanRNum ^ 41 * (41 * newmanRDen - 40 * newmanRNum) * newmanRDen) *
        newmanTailDen : ℕ) : ℝ) ≤
      ((newmanTailNum * newmanS8 * newmanRDen ^ 41 * (newmanRDen - newmanRNum) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr newman_budget_nat
    have hsub1 : ((newmanRDen - newmanRNum : ℕ) : ℝ) = (newmanRDen : ℝ) - (newmanRNum : ℝ) := by
      rw [Nat.cast_sub (by decide : newmanRNum ≤ newmanRDen)]
    have hsub2 : ((41 * newmanRDen - 40 * newmanRNum : ℕ) : ℝ) =
        41 * (newmanRDen : ℝ) - 40 * (newmanRNum : ℝ) := by
      rw [Nat.cast_sub (by decide : 40 * newmanRNum ≤ 41 * newmanRDen)]
      push_cast; rfl
    push_cast at hnatR
    rw [hsub1, hsub2] at hnatR
    have hden_pos : (0 : ℝ) < newmanRDen := by norm_num [newmanRDen]
    have hS8_pos : (0 : ℝ) < newmanS8 := by norm_num [newmanS8]
    have hdiff_pos : (0 : ℝ) < (newmanRDen : ℝ) - (newmanRNum : ℝ) := by norm_num [newmanRDen, newmanRNum]
    have htden_pos : (0 : ℝ) < newmanTailDen := by norm_num [newmanTailDen]
    have hD1 : (0 : ℝ) < (newmanS8 : ℝ) * (newmanRDen : ℝ) ^ 41 := by positivity
    have hD2 : (0 : ℝ) < (newmanRDen : ℝ) ^ 41 * ((newmanRDen : ℝ) - (newmanRNum : ℝ)) ^ 2 := by positivity
    rw [div_add_div _ _ hD1.ne' hD2.ne', div_le_div_iff₀ (mul_pos hD1 hD2) htden_pos]
    nlinarith [pow_pos hden_pos 41]
  have hRHS_eq : (newmanTailNum : ℝ) / (newmanTailDen : ℝ) = (18928376164 / 10000000000000000 : ℝ) := by
    norm_num [newmanTailNum, newmanTailDen]
  rw [hhead_id] at hpart1
  rw [htail_id] at hpart2
  linarith

end Optim.BohrRadius
