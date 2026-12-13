module

public import BidiscBohr.CertParams
public import BidiscBohr.MatrixCubeBridge
public import BidiscBohr.NewmanTailCert

@[expose] public section

namespace Optim.BohrRadius

open scoped Matrix ComplexOrder

def mons91 (i : Fin 91) : ℕ × ℕ :=
  mons91List.getD i.val (0, 0)

def swap91Fn (i : Fin 91) : Fin 91 :=
  ⟨(swap91List.getD i.val 0) % 91, Nat.mod_lt _ (by decide)⟩

private lemma swap91_invol_bool :
    (List.finRange 91).all (fun i => swap91Fn (swap91Fn i) == i) = true := by
  decide

lemma swap91Fn_invol (i : Fin 91) : swap91Fn (swap91Fn i) = i := by
  have h := List.all_eq_true.mp swap91_invol_bool i (List.mem_finRange i)
  exact beq_iff_eq.mp h

def swap91 : Fin 91 ≃ Fin 91 :=
  { toFun := swap91Fn
    invFun := swap91Fn
    left_inv := swap91Fn_invol
    right_inv := swap91Fn_invol }

lemma swap91_invol (i : Fin 91) : swap91 (swap91 i) = i := swap91Fn_invol i
lemma swap91_0 : swap91 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by decide
lemma swap91_1 : swap91 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by decide
lemma swap91_2 : swap91 ⟨2, by omega⟩ = ⟨1, by omega⟩ := by decide

lemma mons91_0 : mons91 ⟨0, by omega⟩ = (0, 0) := by decide
lemma mons91_1 : mons91 ⟨1, by omega⟩ = (1, 0) := by decide
lemma mons91_2 : mons91 ⟨2, by omega⟩ = (0, 1) := by decide

private lemma mons91_deg_le_bool :
    (List.finRange 91).all (fun i => (mons91 i).1 + (mons91 i).2 ≤ 12) = true := by
  decide

private lemma mons91_inj_bool :
    (List.finRange 91).all (fun i =>
      (List.finRange 91).all (fun j => !(mons91 i == mons91 j) || (i == j))) = true := by
  decide

private lemma mons91_surj_bool :
    (List.range 13).all (fun a =>
      (List.range 13).all (fun b =>
        !(a + b ≤ 12) || (List.finRange 91).any (fun i => mons91 i == (a, b)))) = true := by
  decide

lemma mons91_inj : Function.Injective mons91 := by
  intro i j hij
  have h1 := List.all_eq_true.mp mons91_inj_bool i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  have hbeq : (mons91 i == mons91 j) = true := beq_iff_eq.mpr hij
  rw [hbeq] at h2
  exact beq_iff_eq.mp (by simpa using h2)

lemma mons91_bij (a b : ℕ) : a + b ≤ 12 ↔ ∃ i : Fin 91, mons91 i = (a, b) := by
  constructor
  · intro hab
    have ha : a ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hb : b ∈ List.range 13 := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp mons91_surj_bool a ha
    have h2 := List.all_eq_true.mp h1 b hb
    have hle : (decide (a + b ≤ 12)) = true := decide_eq_true hab
    simp only [hle, Bool.not_true, Bool.false_or, List.any_eq_true] at h2
    rcases h2 with ⟨i, _, hi⟩
    exact ⟨i, beq_iff_eq.mp hi⟩
  · rintro ⟨i, hi⟩
    have h := List.all_eq_true.mp mons91_deg_le_bool i (List.mem_finRange i)
    rw [hi] at h
    exact of_decide_eq_true h

def smap0Fin (i : Fin 91) : Option (Fin 91) :=
  match smap0List.getD i.val none with
  | none => none
  | some k => if hk : k < 91 then some ⟨k, hk⟩ else none

def smap1Fin (i : Fin 91) : Option (Fin 91) :=
  match smap1List.getD i.val none with
  | none => none
  | some k => if hk : k < 91 then some ⟨k, hk⟩ else none

def J0Real : Matrix (Fin 91) (Fin 91) ℝ :=
  Matrix.of fun r c => if smap0Fin c = some r then 1 else 0

def J1Real : Matrix (Fin 91) (Fin 91) ℝ :=
  Matrix.of fun r c => if smap1Fin c = some r then 1 else 0

private lemma smap_swap_bool :
    (List.finRange 91).all (fun c =>
      match smap1Fin c, smap0Fin (swap91 c) with
      | none, none => true
      | some r1, some r0 => swap91 r1 == r0
      | _, _ => false) = true := by
  decide

lemma J1Real_eq_swap (i j : Fin 91) : J1Real i j = J0Real (swap91 i) (swap91 j) := by
  have h := List.all_eq_true.mp smap_swap_bool j (List.mem_finRange j)
  dsimp only [J1Real, J0Real, Matrix.of_apply]
  cases h1 : smap1Fin j with
  | none =>
    rw [h1] at h
    cases h0 : smap0Fin (swap91 j) with
    | none => simp
    | some r0 => rw [h0] at h; simp at h
  | some r1 =>
    rw [h1] at h
    cases h0 : smap0Fin (swap91 j) with
    | none => rw [h0] at h; simp at h
    | some r0 =>
      rw [h0] at h
      have heq : swap91 r1 = r0 := beq_iff_eq.mp h
      by_cases hir : r1 = i
      · subst hir; simp [heq]
      · have hne : r0 ≠ swap91 i := by
          intro hc
          apply hir
          have := congrArg swap91 (heq.trans hc)
          simpa [swap91_invol] using this
        simp [hir, hne]

private lemma smap0_mons_bool :
    (List.finRange 91).all (fun c =>
      match smap0Fin c with
      | none => (mons91 c).1 + (mons91 c).2 == 12
      | some r => mons91 r == ((mons91 c).1 + 1, (mons91 c).2)) = true := by
  decide

private lemma smap1_mons_bool :
    (List.finRange 91).all (fun c =>
      match smap1Fin c with
      | none => (mons91 c).1 + (mons91 c).2 == 12
      | some r => mons91 r == ((mons91 c).1, (mons91 c).2 + 1)) = true := by
  decide

lemma J0_mulVec_single (c : Fin 91) :
    (J0Real.map Complex.ofReal) *ᵥ (Pi.single c (1 : ℂ)) =
      match smap0Fin c with
      | none => 0
      | some r => Pi.single r (1 : ℂ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, J0Real, Matrix.of_apply]
  rw [Finset.sum_eq_single c]
  · simp only [Pi.single_eq_same, mul_one]
    cases h : smap0Fin c with
    | none => simp
    | some r =>
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma J1_mulVec_single (c : Fin 91) :
    (J1Real.map Complex.ofReal) *ᵥ (Pi.single c (1 : ℂ)) =
      match smap1Fin c with
      | none => 0
      | some r => Pi.single r (1 : ℂ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, J1Real, Matrix.of_apply]
  rw [Finset.sum_eq_single c]
  · simp only [Pi.single_eq_same, mul_one]
    cases h : smap1Fin c with
    | none => simp
    | some r =>
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma J0_pow_mulVec_single (p : ℕ) (c : Fin 91) :
    ((J0Real.map Complex.ofReal) ^ p) *ᵥ (Pi.single c (1 : ℂ)) =
      if h : (mons91 c).1 + p + (mons91 c).2 ≤ 12 then
        Pi.single (Classical.choose ((mons91_bij ((mons91 c).1 + p) (mons91 c).2).mp h)) (1 : ℂ)
      else 0 := by
  induction p generalizing c with
  | zero =>
    have hle : (mons91 c).1 + 0 + (mons91 c).2 ≤ 12 := by
      have := (mons91_bij (mons91 c).1 (mons91 c).2).mpr ⟨c, rfl⟩; omega
    simp only [pow_zero, Matrix.one_mulVec, hle, ↓reduceDIte]
    have hch := Classical.choose_spec ((mons91_bij ((mons91 c).1 + 0) (mons91 c).2).mp hle)
    have heq : Classical.choose ((mons91_bij ((mons91 c).1 + 0) (mons91 c).2).mp hle) = c :=
      mons91_inj (by simpa using hch)
    rw [heq]
  | succ p ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, J0_mulVec_single]
    have hm := List.all_eq_true.mp smap0_mons_bool c (List.mem_finRange c)
    cases hs : smap0Fin c with
    | none =>
      rw [hs] at hm
      have hdeg : (mons91 c).1 + (mons91 c).2 = 12 := beq_iff_eq.mp hm
      have hnot : ¬ ((mons91 c).1 + (p + 1) + (mons91 c).2 ≤ 12) := by omega
      simp [Matrix.mulVec_zero, hnot]
    | some r =>
      rw [hs] at hm
      have hmr : mons91 r = ((mons91 c).1 + 1, (mons91 c).2) := beq_iff_eq.mp hm
      rw [ih r]
      have hsum : (mons91 r).1 + p + (mons91 r).2 = (mons91 c).1 + (p + 1) + (mons91 c).2 := by
        rw [hmr]; dsimp; omega
      by_cases hle : (mons91 c).1 + (p + 1) + (mons91 c).2 ≤ 12
      · have hle' : (mons91 r).1 + p + (mons91 r).2 ≤ 12 := by omega
        simp only [hle, hle', ↓reduceDIte]
        have hc1 := Classical.choose_spec ((mons91_bij ((mons91 r).1 + p) (mons91 r).2).mp hle')
        have hc2 := Classical.choose_spec ((mons91_bij ((mons91 c).1 + (p + 1)) (mons91 c).2).mp hle)
        have heq : Classical.choose ((mons91_bij ((mons91 r).1 + p) (mons91 r).2).mp hle') =
            Classical.choose ((mons91_bij ((mons91 c).1 + (p + 1)) (mons91 c).2).mp hle) := by
          apply mons91_inj
          rw [hc1, hc2, hmr]
          exact Prod.ext (by dsimp; omega) rfl
        rw [heq]
      · have hle' : ¬ ((mons91 r).1 + p + (mons91 r).2 ≤ 12) := by omega
        simp [hle, hle']

lemma J1_pow_mulVec_single (q : ℕ) (c : Fin 91) :
    ((J1Real.map Complex.ofReal) ^ q) *ᵥ (Pi.single c (1 : ℂ)) =
      if h : (mons91 c).1 + ((mons91 c).2 + q) ≤ 12 then
        Pi.single (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + q)).mp h)) (1 : ℂ)
      else 0 := by
  induction q generalizing c with
  | zero =>
    have hle : (mons91 c).1 + ((mons91 c).2 + 0) ≤ 12 := by
      have := (mons91_bij (mons91 c).1 (mons91 c).2).mpr ⟨c, rfl⟩; omega
    simp only [pow_zero, Matrix.one_mulVec, hle, ↓reduceDIte]
    have hch := Classical.choose_spec ((mons91_bij (mons91 c).1 ((mons91 c).2 + 0)).mp hle)
    have heq : Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + 0)).mp hle) = c :=
      mons91_inj (by simpa using hch)
    rw [heq]
  | succ q ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, J1_mulVec_single]
    have hm := List.all_eq_true.mp smap1_mons_bool c (List.mem_finRange c)
    cases hs : smap1Fin c with
    | none =>
      rw [hs] at hm
      have hdeg : (mons91 c).1 + (mons91 c).2 = 12 := beq_iff_eq.mp hm
      have hnot : ¬ ((mons91 c).1 + ((mons91 c).2 + (q + 1)) ≤ 12) := by omega
      simp [Matrix.mulVec_zero, hnot]
    | some r =>
      rw [hs] at hm
      have hmr : mons91 r = ((mons91 c).1, (mons91 c).2 + 1) := beq_iff_eq.mp hm
      rw [ih r]
      by_cases hle : (mons91 c).1 + ((mons91 c).2 + (q + 1)) ≤ 12
      · have hle' : (mons91 r).1 + ((mons91 r).2 + q) ≤ 12 := by rw [hmr]; dsimp; omega
        simp only [hle, hle', ↓reduceDIte]
        have hc1 := Classical.choose_spec ((mons91_bij (mons91 r).1 ((mons91 r).2 + q)).mp hle')
        have hc2 := Classical.choose_spec ((mons91_bij (mons91 c).1 ((mons91 c).2 + (q + 1))).mp hle)
        have heq : Classical.choose ((mons91_bij (mons91 r).1 ((mons91 r).2 + q)).mp hle') =
            Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + (q + 1))).mp hle) := by
          apply mons91_inj
          rw [hc1, hc2, hmr]
          exact Prod.ext rfl (by dsimp; omega)
        rw [heq]
      · have hle' : ¬ ((mons91 r).1 + ((mons91 r).2 + q) ≤ 12) := by rw [hmr]; dsimp; omega
        simp [hle, hle']

private lemma matrix_eq_of_mulVec_single {A B : Matrix (Fin 91) (Fin 91) ℂ}
    (h : ∀ c : Fin 91, A *ᵥ (Pi.single c (1 : ℂ)) = B *ᵥ (Pi.single c (1 : ℂ))) : A = B := by
  ext i j
  have hij := congrFun (h j) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

lemma J0_J1_comm :
    J0Real.map Complex.ofReal * J1Real.map Complex.ofReal =
      J1Real.map Complex.ofReal * J0Real.map Complex.ofReal := by
  apply matrix_eq_of_mulVec_single
  intro c
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 := J1_pow_mulVec_single 1 c
  have h0 := J0_pow_mulVec_single 1 c
  simp only [pow_one] at h1 h0
  rw [h1, h0]
  by_cases hc : (mons91 c).1 + (mons91 c).2 + 2 ≤ 12
  · have h1c : (mons91 c).1 + ((mons91 c).2 + 1) ≤ 12 := by omega
    have h0c : (mons91 c).1 + 1 + (mons91 c).2 ≤ 12 := by omega
    simp only [h1c, h0c, ↓reduceDIte]
    have hL := J0_pow_mulVec_single 1 (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + 1)).mp h1c))
    have hR := J1_pow_mulVec_single 1 (Classical.choose ((mons91_bij ((mons91 c).1 + 1) (mons91 c).2).mp h0c))
    simp only [pow_one] at hL hR
    rw [hL, hR]
    have hm1 := Classical.choose_spec ((mons91_bij (mons91 c).1 ((mons91 c).2 + 1)).mp h1c)
    have hm0 := Classical.choose_spec ((mons91_bij ((mons91 c).1 + 1) (mons91 c).2).mp h0c)
    have hLle : (mons91 (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + 1)).mp h1c))).1 + 1 +
        (mons91 (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + 1)).mp h1c))).2 ≤ 12 := by
      rw [hm1]; dsimp; omega
    have hRle : (mons91 (Classical.choose ((mons91_bij ((mons91 c).1 + 1) (mons91 c).2).mp h0c))).1 +
        ((mons91 (Classical.choose ((mons91_bij ((mons91 c).1 + 1) (mons91 c).2).mp h0c))).2 + 1) ≤ 12 := by
      rw [hm0]; dsimp; omega
    simp only [hLle, hRle, ↓reduceDIte]
    congr 1
    apply mons91_inj
    rw [Classical.choose_spec ((mons91_bij _ _).mp hLle),
        Classical.choose_spec ((mons91_bij _ _).mp hRle), hm1, hm0]
  · by_cases h1c : (mons91 c).1 + ((mons91 c).2 + 1) ≤ 12
    · have h0c : (mons91 c).1 + 1 + (mons91 c).2 ≤ 12 := by omega
      simp only [h1c, h0c, ↓reduceDIte]
      have hL := J0_pow_mulVec_single 1 (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + 1)).mp h1c))
      have hR := J1_pow_mulVec_single 1 (Classical.choose ((mons91_bij ((mons91 c).1 + 1) (mons91 c).2).mp h0c))
      simp only [pow_one] at hL hR
      rw [hL, hR]
      have hm1 := Classical.choose_spec ((mons91_bij (mons91 c).1 ((mons91 c).2 + 1)).mp h1c)
      have hm0 := Classical.choose_spec ((mons91_bij ((mons91 c).1 + 1) (mons91 c).2).mp h0c)
      have hLnot : ¬ ((mons91 (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + 1)).mp h1c))).1 + 1 +
          (mons91 (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + 1)).mp h1c))).2 ≤ 12) := by
        rw [hm1]; dsimp; omega
      have hRnot : ¬ ((mons91 (Classical.choose ((mons91_bij ((mons91 c).1 + 1) (mons91 c).2).mp h0c))).1 +
          ((mons91 (Classical.choose ((mons91_bij ((mons91 c).1 + 1) (mons91 c).2).mp h0c))).2 + 1) ≤ 12) := by
        rw [hm0]; dsimp; omega
      simp [hLnot, hRnot]
    · have h0c : ¬ ((mons91 c).1 + 1 + (mons91 c).2 ≤ 12) := by omega
      simp [h1c, h0c, Matrix.mulVec_zero]

lemma J0_nil13 : (J0Real.map Complex.ofReal) ^ 13 = 0 := by
  apply matrix_eq_of_mulVec_single
  intro c
  rw [J0_pow_mulVec_single]
  have hnot : ¬ ((mons91 c).1 + 13 + (mons91 c).2 ≤ 12) := by omega
  simp [hnot]

lemma J0_J1_deg_zero (p q : ℕ) (hpq : 12 < p + q) :
    (J0Real.map Complex.ofReal) ^ p * (J1Real.map Complex.ofReal) ^ q = 0 := by
  apply matrix_eq_of_mulVec_single
  intro c
  rw [← Matrix.mulVec_mulVec, J1_pow_mulVec_single, Matrix.zero_mulVec]
  by_cases hq : (mons91 c).1 + ((mons91 c).2 + q) ≤ 12
  · simp only [hq, ↓reduceDIte]
    rw [J0_pow_mulVec_single]
    have hm := Classical.choose_spec ((mons91_bij (mons91 c).1 ((mons91 c).2 + q)).mp hq)
    have hnot : ¬ ((mons91 (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + q)).mp hq))).1 + p +
        (mons91 (Classical.choose ((mons91_bij (mons91 c).1 ((mons91 c).2 + q)).mp hq))).2 ≤ 12) := by
      rw [hm]; dsimp; omega
    simp [hnot]
  · simp [hq, Matrix.mulVec_zero]

lemma J0_J1_e0 (i : Fin 91) :
    ((J0Real.map Complex.ofReal) ^ (mons91 i).1 * (J1Real.map Complex.ofReal) ^ (mons91 i).2) *ᵥ
      (Pi.single ⟨0, by omega⟩ (1 : ℂ)) = Pi.single i (1 : ℂ) := by
  have hdeg : (mons91 i).1 + (mons91 i).2 ≤ 12 := (mons91_bij _ _).mpr ⟨i, rfl⟩
  rw [← Matrix.mulVec_mulVec, J1_pow_mulVec_single]
  have h1 : (mons91 ⟨0, by omega⟩).1 + ((mons91 ⟨0, by omega⟩).2 + (mons91 i).2) ≤ 12 := by
    rw [mons91_0]; dsimp; omega
  simp only [h1, ↓reduceDIte]
  rw [J0_pow_mulVec_single]
  have hm1 := Classical.choose_spec ((mons91_bij (mons91 ⟨0, by omega⟩).1 ((mons91 ⟨0, by omega⟩).2 + (mons91 i).2)).mp h1)
  have h2 : (mons91 (Classical.choose ((mons91_bij _ _).mp h1))).1 + (mons91 i).1 +
      (mons91 (Classical.choose ((mons91_bij _ _).mp h1))).2 ≤ 12 := by
    rw [hm1, mons91_0]; dsimp; omega
  simp only [h2, ↓reduceDIte]
  congr 1
  apply mons91_inj
  rw [Classical.choose_spec ((mons91_bij _ _).mp h2), hm1, mons91_0]
  ext <;> dsimp <;> omega

lemma certB_add_tail_le_one :
    ((certBNum : ℝ) / (certBDen : ℝ)) + (18928376164 / 10000000000000000 : ℝ) ≤ 1 := by
  norm_num [certBNum, certBDen]

private lemma rHalfInt_approx_bool :
    (List.range 13).all (fun d =>
      let q := rHalfIntList.getD d 0
      let num := 2101 ^ d * certS2
      let den := 2 * 6938 ^ d
      (q * den ≤ num + den) && (num ≤ q * den + den)) = true := by
  decide

lemma rHalfInt_approx (d : ℕ) (hd : d ≤ 12) :
    |((rHalfIntList.getD d 0 : ℝ) / (certS2 : ℝ)) - ((2101 / 6938 : ℝ) ^ d / 2)| ≤ 1 / (certS2 : ℝ) := by
  have hmem : d ∈ List.range 13 := List.mem_range.mpr (by omega)
  have hchk := List.all_eq_true.mp rHalfInt_approx_bool d hmem
  have h1 : (rHalfIntList.getD d 0) * (2 * 6938 ^ d) ≤ 2101 ^ d * certS2 + 2 * 6938 ^ d :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hchk).1
  have h2 : 2101 ^ d * certS2 ≤ (rHalfIntList.getD d 0) * (2 * 6938 ^ d) + 2 * 6938 ^ d :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hchk).2
  have h1R : ((rHalfIntList.getD d 0 : ℝ)) * (2 * (6938 : ℝ) ^ d) ≤
      (2101 : ℝ) ^ d * (certS2 : ℝ) + 2 * (6938 : ℝ) ^ d := by exact_mod_cast h1
  have h2R : (2101 : ℝ) ^ d * (certS2 : ℝ) ≤
      ((rHalfIntList.getD d 0 : ℝ)) * (2 * (6938 : ℝ) ^ d) + 2 * (6938 : ℝ) ^ d := by exact_mod_cast h2
  have hS2 : (0 : ℝ) < (certS2 : ℝ) := by norm_num [certS2]
  have h6938 : (0 : ℝ) < (6938 : ℝ) ^ d := by positivity
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, div_pow, div_div]
    have hden : (0 : ℝ) < (certS2 : ℝ) * ((6938 : ℝ) ^ d * 2) := by positivity
    rw [← sub_nonneg]
    have heq : (rHalfIntList.getD d 0 : ℝ) / (certS2 : ℝ) -
        (-(1 / (certS2 : ℝ)) + (2101 : ℝ) ^ d / ((6938 : ℝ) ^ d * 2)) =
        ((rHalfIntList.getD d 0 : ℝ) * (2 * (6938 : ℝ) ^ d) + 2 * (6938 : ℝ) ^ d -
          (2101 : ℝ) ^ d * (certS2 : ℝ)) / ((certS2 : ℝ) * ((6938 : ℝ) ^ d * 2)) := by
      field_simp [hS2.ne', h6938.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hden.le
  · rw [sub_le_iff_le_add, div_pow, div_div]
    have hden : (0 : ℝ) < (certS2 : ℝ) * ((6938 : ℝ) ^ d * 2) := by positivity
    rw [← sub_nonneg]
    have heq : (1 / (certS2 : ℝ) + (2101 : ℝ) ^ d / ((6938 : ℝ) ^ d * 2)) -
        (rHalfIntList.getD d 0 : ℝ) / (certS2 : ℝ) =
        ((2101 : ℝ) ^ d * (certS2 : ℝ) + 2 * (6938 : ℝ) ^ d -
          (rHalfIntList.getD d 0 : ℝ) * (2 * (6938 : ℝ) ^ d)) / ((certS2 : ℝ) * ((6938 : ℝ) ^ d * 2)) := by
      field_simp [hS2.ne', h6938.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hden.le

end Optim.BohrRadius
