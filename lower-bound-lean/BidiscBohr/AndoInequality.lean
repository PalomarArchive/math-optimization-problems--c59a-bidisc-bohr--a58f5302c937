module

public import BidiscBohr.FiniteAndo
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Optim.BohrRadius

open scoped Matrix ComplexOrder

structure Seq2 (N : ℕ) where
  head : Vec N
  tail : ℕ → PairVec N
  supp : ℕ
  hsupp : ∀ m, supp ≤ m → tail m = 0

namespace Seq2

variable {N : ℕ}

def zero : Seq2 N := ⟨0, fun _ => 0, 0, fun _ _ => rfl⟩

def add (x y : Seq2 N) : Seq2 N :=
  ⟨x.head + y.head, fun m => x.tail m + y.tail m, max x.supp y.supp, fun m hm => by
    have hx : x.supp ≤ m := le_trans (le_max_left _ _) hm
    have hy : y.supp ≤ m := le_trans (le_max_right _ _) hm
    simp [x.hsupp m hx, y.hsupp m hy]⟩

def smul (c : ℂ) (x : Seq2 N) : Seq2 N :=
  ⟨c • x.head, fun m => c • x.tail m, x.supp, fun m hm => by
    simp [x.hsupp m hm]⟩

def embed (h : Vec N) : Seq2 N := ⟨h, fun _ => 0, 0, fun _ _ => rfl⟩

def inner (x y : Seq2 N) : ℂ :=
  vecInner x.head y.head + ∑ m ∈ Finset.range (max x.supp y.supp), pairInner (x.tail m) (y.tail m)

lemma inner_eq_of_ge {x y : Seq2 N} {B : ℕ} (hx : x.supp ≤ B) (hy : y.supp ≤ B) :
    inner x y = vecInner x.head y.head + ∑ m ∈ Finset.range B, pairInner (x.tail m) (y.tail m) := by
  unfold inner
  congr 1
  have hle : max x.supp y.supp ≤ B := max_le hx hy
  refine Finset.sum_subset (Finset.range_mono hle) fun m _ hnot => ?_
  have hm : max x.supp y.supp ≤ m := by
    rw [Finset.mem_range] at hnot
    omega
  have hxm : x.supp ≤ m := le_trans (le_max_left _ _) hm
  simp [x.hsupp m hxm, pairInner, vecInner]

lemma inner_self_re_nonneg (x : Seq2 N) : 0 ≤ (inner x x).re ∧ (inner x x).im = 0 := by
  unfold inner
  have hvec : ∀ u : Vec N, 0 ≤ (vecInner u u).re ∧ (vecInner u u).im = 0 := by
    intro u
    unfold vecInner
    rw [Complex.re_sum, Complex.im_sum]
    refine ⟨Finset.sum_nonneg fun i _ => ?_, Finset.sum_eq_zero fun i _ => ?_⟩
    · rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      positivity
    · rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_im]
  have hpair : ∀ p : PairVec N, 0 ≤ (pairInner p p).re ∧ (pairInner p p).im = 0 := by
    intro p
    unfold pairInner
    exact ⟨by rw [Complex.add_re]; linarith [(hvec p.1).1, (hvec p.2).1],
           by rw [Complex.add_im, (hvec p.1).2, (hvec p.2).2, add_zero]⟩
  rw [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum]
  refine ⟨add_nonneg (hvec x.head).1 (Finset.sum_nonneg fun m _ => (hpair (x.tail m)).1), ?_⟩
  rw [(hvec x.head).2, Finset.sum_eq_zero fun m _ => (hpair (x.tail m)).2, add_zero]

lemma inner_add_left (x y z : Seq2 N) : inner (add x y) z = inner x z + inner y z := by
  let B := max (max x.supp y.supp) z.supp
  rw [inner_eq_of_ge (B := B) (le_max_left _ _) (le_max_right _ _),
      inner_eq_of_ge (B := B) (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _),
      inner_eq_of_ge (B := B) (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)]
  have hv : ∀ a b c : Vec N, vecInner (a + b) c = vecInner a c + vecInner b c := by
    intro a b c
    unfold vecInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_add, add_mul]
  have hp : ∀ a b c : PairVec N, pairInner (a + b) c = pairInner a c + pairInner b c := by
    intro a b c
    unfold pairInner
    rw [Prod.fst_add, Prod.snd_add, hv, hv]; ring
  dsimp [add]
  rw [hv]
  simp_rw [hp, Finset.sum_add_distrib]
  ring

lemma inner_add_right (x y z : Seq2 N) : inner x (add y z) = inner x y + inner x z := by
  let B := max x.supp (max y.supp z.supp)
  rw [inner_eq_of_ge (B := B) (le_max_left _ _) (le_max_right _ _),
      inner_eq_of_ge (B := B) (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      inner_eq_of_ge (B := B) (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))]
  have hv : ∀ a b c : Vec N, vecInner a (b + c) = vecInner a b + vecInner a c := by
    intro a b c
    unfold vecInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_add]
  have hp : ∀ a b c : PairVec N, pairInner a (b + c) = pairInner a b + pairInner a c := by
    intro a b c
    unfold pairInner
    rw [Prod.fst_add, Prod.snd_add, hv, hv]; ring
  dsimp [add]
  rw [hv]
  simp_rw [hp, Finset.sum_add_distrib]
  ring

lemma inner_smul_left (c : ℂ) (x y : Seq2 N) : inner (smul c x) y = starRingEnd ℂ c * inner x y := by
  rw [inner_eq_of_ge (B := max x.supp y.supp) (le_max_left _ _) (le_max_right _ _)]
  unfold inner
  have hv : ∀ a b : Vec N, vecInner (c • a) b = starRingEnd ℂ c * vecInner a b := by
    intro a b
    unfold vecInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_mul, mul_assoc]
  have hp : ∀ a b : PairVec N, pairInner (c • a) b = starRingEnd ℂ c * pairInner a b := by
    intro a b
    unfold pairInner
    rw [Prod.smul_fst, Prod.smul_snd, hv, hv]; ring
  dsimp [smul]
  rw [hv]
  simp_rw [hp, ← Finset.mul_sum]
  ring

lemma inner_smul_right (c : ℂ) (x y : Seq2 N) : inner x (smul c y) = c * inner x y := by
  rw [inner_eq_of_ge (B := max x.supp y.supp) (le_max_left _ _) (le_max_right _ _)]
  unfold inner
  have hv : ∀ a b : Vec N, vecInner a (c • b) = c * vecInner a b := by
    intro a b
    unfold vecInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  have hp : ∀ a b : PairVec N, pairInner a (c • b) = c * pairInner a b := by
    intro a b
    unfold pairInner
    rw [Prod.smul_fst, Prod.smul_snd, hv, hv]; ring
  dsimp [smul]
  rw [hv]
  simp_rw [hp, ← Finset.mul_sum]
  ring

lemma inner_zero_left (y : Seq2 N) : inner zero y = 0 := by
  unfold inner zero
  simp [vecInner, pairInner]

lemma inner_zero_right (x : Seq2 N) : inner x zero = 0 := by
  unfold inner zero
  simp [vecInner, pairInner]

noncomputable def finSum (s : Finset ℕ) (f : ℕ → Seq2 N) : Seq2 N :=
  s.toList.foldr (fun k acc => add (f k) acc) zero

lemma inner_finSum_left (s : Finset ℕ) (f : ℕ → Seq2 N) (y : Seq2 N) :
    inner (finSum s f) y = ∑ k ∈ s, inner (f k) y := by
  unfold finSum
  have hlist : ∀ l : List ℕ, inner (l.foldr (fun k acc => add (f k) acc) zero) y =
      (l.map fun k => inner (f k) y).sum := by
    intro l
    induction l with
    | nil => simp [inner_zero_left]
    | cons a t ih => simp [inner_add_left, ih]
  rw [hlist]
  have hms : (s.toList.map fun k => inner (f k) y).sum =
      ((s.toList.map fun k => inner (f k) y : List ℂ) : Multiset ℂ).sum :=
    (Multiset.sum_coe _).symm
  rw [hms, ← Multiset.map_coe, Finset.coe_toList]
  rfl

lemma inner_finSum_right (x : Seq2 N) (s : Finset ℕ) (f : ℕ → Seq2 N) :
    inner x (finSum s f) = ∑ k ∈ s, inner x (f k) := by
  unfold finSum
  have hlist : ∀ l : List ℕ, inner x (l.foldr (fun k acc => add (f k) acc) zero) =
      (l.map fun k => inner x (f k)).sum := by
    intro l
    induction l with
    | nil => simp [inner_zero_right]
    | cons a t ih => simp [inner_add_right, ih]
  rw [hlist]
  have hms : (s.toList.map fun k => inner x (f k)).sum =
      ((s.toList.map fun k => inner x (f k) : List ℂ) : Multiset ℂ).sum :=
    (Multiset.sum_coe _).symm
  rw [hms, ← Multiset.map_coe, Finset.coe_toList]
  rfl

def shiftOp (T D : Matrix (Fin N) (Fin N) ℂ) (x : Seq2 N) : Seq2 N :=
  ⟨T *ᵥ x.head, fun m => match m with | 0 => (D *ᵥ x.head, 0) | k + 1 => x.tail k,
   x.supp + 1, fun m hm => by
     cases m with
     | zero => omega
     | succ k => exact x.hsupp k (by omega)⟩

lemma inner_shiftOp {T : Matrix (Fin N) (Fin N) ℂ} (hT : (1 - Tᴴ * T).PosSemidef) (x y : Seq2 N) :
    inner (shiftOp T (psdSqrt hT) x) (shiftOp T (psdSqrt hT) y) = inner x y := by
  let B := max x.supp y.supp
  rw [inner_eq_of_ge (B := B + 1) (by dsimp [shiftOp]; omega) (by dsimp [shiftOp]; omega),
      inner_eq_of_ge (B := B) (le_max_left _ _) (le_max_right _ _)]
  rw [Finset.sum_range_succ']
  dsimp [shiftOp]
  have hsq : (psdSqrt hT)ᴴ * psdSqrt hT = 1 - Tᴴ * T := by
    rw [(psdSqrt_isHermitian hT).eq, psdSqrt_mul_self hT]
  have hhead : vecInner (T *ᵥ x.head) (T *ᵥ y.head) + pairInner (psdSqrt hT *ᵥ x.head, 0) (psdSqrt hT *ᵥ y.head, 0) =
      vecInner x.head y.head := by
    unfold pairInner
    rw [vecInner_mulVec_conjTranspose, vecInner_mulVec_conjTranspose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsq]
    simp only [vecInner, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    ring
  linear_combination hhead

def blockMap (W : QuadVec N ≃ₗ[ℂ] QuadVec N) (x : Seq2 N) : Seq2 N :=
  ⟨x.head,
   fun m =>
     if m % 2 = 0 then (W (x.tail m, x.tail (m + 1))).1
     else (W (x.tail (m - 1), x.tail m)).2,
   2 * ((x.supp + 1) / 2 + 1),
   fun m hm => by
     have hge : x.supp ≤ 2 * (m / 2) := by omega
     by_cases he : m % 2 = 0
     · have h1 : x.supp ≤ m := by omega
       have h2 : x.supp ≤ m + 1 := by omega
       simp only [he, ↓reduceIte, x.hsupp m h1, x.hsupp (m + 1) h2]
       change (W 0).1 = 0
       simp
     · have h1 : x.supp ≤ m - 1 := by omega
       have h2 : x.supp ≤ m := by omega
       simp only [he, ↓reduceIte, x.hsupp (m - 1) h1, x.hsupp m h2]
       change (W 0).2 = 0
       simp⟩

lemma blockMap_symm_cancel (W : QuadVec N ≃ₗ[ℂ] QuadVec N) (x : Seq2 N) :
    (blockMap W (blockMap W.symm x)).head = x.head ∧
    ∀ m, (blockMap W (blockMap W.symm x)).tail m = x.tail m := by
  refine ⟨rfl, fun m => ?_⟩
  by_cases he : m % 2 = 0
  · have hodd : (m + 1) % 2 ≠ 0 := by omega
    simp [blockMap, he, hodd]
  · have heven : (m - 1) % 2 = 0 := by omega
    have hadd : m - 1 + 1 = m := by omega
    simp [blockMap, he, heven, hadd]

lemma inner_blockMap (W : QuadVec N ≃ₗ[ℂ] QuadVec N)
    (hW : ∀ a b : QuadVec N, quadInner (W a) (W b) = quadInner a b)
    (x y : Seq2 N) :
    inner (blockMap W x) (blockMap W y) = inner x y := by
  let K := max ((x.supp + 1) / 2 + 1) ((y.supp + 1) / 2 + 1)
  have hx1 : (blockMap W x).supp ≤ 2 * K := by dsimp [blockMap, K]; omega
  have hy1 : (blockMap W y).supp ≤ 2 * K := by dsimp [blockMap, K]; omega
  have hx2 : x.supp ≤ 2 * K := by dsimp [K]; omega
  have hy2 : y.supp ≤ 2 * K := by dsimp [K]; omega
  rw [inner_eq_of_ge hx1 hy1, inner_eq_of_ge hx2 hy2]
  dsimp [blockMap]
  congr 1
  have hpair_sum : ∀ f : ℕ → ℂ, ∑ m ∈ Finset.range (2 * K), f m =
      ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)) := by
    intro f
    induction K with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  rw [hpair_sum, hpair_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (2 * k) % 2 = 0 := by omega
  have ho : (2 * k + 1) % 2 ≠ 0 := by omega
  have hs : 2 * k + 1 - 1 = 2 * k := by omega
  simp only [he, ho, hs, ↓reduceIte]
  exact hW (x.tail (2 * k), x.tail (2 * k + 1)) (y.tail (2 * k), y.tail (2 * k + 1))

end Seq2

theorem ando_poly_re_nonneg {N : ℕ} (T₁ T₂ : Matrix (Fin N) (Fin N) ℂ)
    (hcomm : T₁ * T₂ = T₂ * T₁)
    (h1 : (1 - T₁ᴴ * T₁).PosSemidef) (h2 : (1 - T₂ᴴ * T₂).PosSemidef)
    (D : ℕ) (c : ℕ → ℕ → ℂ)
    (hpos : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      0 ≤ (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1), c a b * z ^ a * w ^ b).re)
    (h₀ : Vec N) :
    0 ≤ (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
      c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)).re := by
  rcases exists_ando_unitary T₁ T₂ hcomm h1 h2 with ⟨W, hW_iso, hW_map⟩
  let V₁ : Seq2 N → Seq2 N := fun x => Seq2.blockMap W (Seq2.shiftOp T₁ (psdSqrt h1) x)
  let V₂ : Seq2 N → Seq2 N := fun x => Seq2.shiftOp T₂ (psdSqrt h2) (Seq2.blockMap W.symm x)
  have hV₁_iso : ∀ x y, Seq2.inner (V₁ x) (V₁ y) = Seq2.inner x y := fun x y => by
    dsimp [V₁]
    rw [Seq2.inner_blockMap W hW_iso, Seq2.inner_shiftOp h1]
  have hWsymm_iso : ∀ a b : QuadVec N, quadInner (W.symm a) (W.symm b) = quadInner a b := by
    intro a b
    have := hW_iso (W.symm a) (W.symm b)
    simpa using this.symm
  have hV₂_iso : ∀ x y, Seq2.inner (V₂ x) (V₂ y) = Seq2.inner x y := fun x y => by
    dsimp [V₂]
    rw [Seq2.inner_shiftOp h2, Seq2.inner_blockMap W.symm hWsymm_iso]
  have hV_comm_val : ∀ x : Seq2 N,
      (V₁ (V₂ x)).head = (V₂ (V₁ x)).head ∧ ∀ m, (V₁ (V₂ x)).tail m = (V₂ (V₁ x)).tail m := by
    intro x
    have hcancel := Seq2.blockMap_symm_cancel W (Seq2.shiftOp T₁ (psdSqrt h1) x)
    constructor
    · dsimp [V₁, V₂, Seq2.blockMap, Seq2.shiftOp]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]
    · intro m
      dsimp [V₁, V₂]
      cases m with
      | zero =>
        simp only [Seq2.blockMap, Seq2.shiftOp, Nat.zero_mod, ↓reduceIte]
        have hpair := congrArg Prod.fst (hW_map x.head)
        simpa [hcancel.1] using hpair
      | succ m1 =>
        cases m1 with
        | zero =>
          simp only [Seq2.blockMap, Seq2.shiftOp, ↓reduceIte, Nat.sub_self]
          have hpair := congrArg Prod.snd (hW_map x.head)
          have h0 : (Seq2.blockMap W.symm (Seq2.blockMap W (Seq2.shiftOp T₁ (psdSqrt h1) x))).tail 0 =
              (psdSqrt h1 *ᵥ x.head, 0) := by
            have := Seq2.blockMap_symm_cancel W.symm (Seq2.shiftOp T₁ (psdSqrt h1) x)
            simpa [Seq2.shiftOp] using this.2 0
          simpa [h0] using hpair
        | succ k =>
          have hstep : (Seq2.blockMap W.symm (Seq2.blockMap W (Seq2.shiftOp T₁ (psdSqrt h1) x))).tail (k + 1) =
              x.tail k := by
            have := Seq2.blockMap_symm_cancel W.symm (Seq2.shiftOp T₁ (psdSqrt h1) x)
            simpa [Seq2.shiftOp] using this.2 (k + 1)
          have hstep2 : (Seq2.shiftOp T₂ (psdSqrt h2) (Seq2.blockMap W.symm (Seq2.blockMap W (Seq2.shiftOp T₁ (psdSqrt h1) x)))).tail (k + 2) =
              x.tail k := by
            simpa [Seq2.shiftOp] using hstep
          rw [hstep2]
          by_cases hk : k % 2 = 0
          · have hk2 : (k + 2) % 2 = 0 := by omega
            simp only [Seq2.blockMap, Seq2.shiftOp, hk2, ↓reduceIte]
            have := (Seq2.blockMap_symm_cancel W x).2 k
            simpa [Seq2.blockMap, hk] using this
          · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
            have hk2 : (k' + 1 + 2) % 2 ≠ 0 := by omega
            have hsub : k' + 1 + 2 - 1 = k' + 2 := by omega
            simp only [Seq2.blockMap, Seq2.shiftOp, hk2, hsub, ↓reduceIte]
            have := (Seq2.blockMap_symm_cancel W x).2 (k' + 1)
            simpa [Seq2.blockMap, hk] using this
  have hV_eq_inner : ∀ x y : Seq2 N,
      (x.head = y.head ∧ ∀ m, x.tail m = y.tail m) →
      ∀ z, Seq2.inner x z = Seq2.inner y z ∧ Seq2.inner z x = Seq2.inner z y := by
    intro x y ⟨hh, ht⟩ z
    let B := max (max x.supp y.supp) z.supp
    constructor
    · rw [Seq2.inner_eq_of_ge (B := B) (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _),
          Seq2.inner_eq_of_ge (B := B) (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _),
          hh]
      congr 1; exact Finset.sum_congr rfl fun m _ => by rw [ht m]
    · rw [Seq2.inner_eq_of_ge (B := B) (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
          Seq2.inner_eq_of_ge (B := B) (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
          hh]
      congr 1; exact Finset.sum_congr rfl fun m _ => by rw [ht m]
  have hV_congr : ∀ x y : Seq2 N, (x.head = y.head ∧ ∀ m, x.tail m = y.tail m) →
      ((V₁ x).head = (V₁ y).head ∧ ∀ m, (V₁ x).tail m = (V₁ y).tail m) ∧
      ((V₂ x).head = (V₂ y).head ∧ ∀ m, (V₂ x).tail m = (V₂ y).tail m) := by
    intro x y ⟨hh, ht⟩
    constructor
    · refine ⟨by simp [V₁, Seq2.blockMap, Seq2.shiftOp, hh], fun m => ?_⟩
      dsimp [V₁, Seq2.blockMap, Seq2.shiftOp]
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte]
        cases m <;> simp [hh, ht]
      · simp only [hm, ↓reduceIte]
        cases m with
        | zero => omega
        | succ k => cases k <;> simp [hh, ht]
    · refine ⟨by simp [V₂, Seq2.blockMap, Seq2.shiftOp, hh], fun m => ?_⟩
      cases m with
      | zero => simp [V₂, Seq2.blockMap, Seq2.shiftOp, hh]
      | succ k =>
        dsimp [V₂, Seq2.blockMap, Seq2.shiftOp]
        by_cases hk : k % 2 = 0
        · simp [hk, ht]
        · simp [hk, ht]
  have hV_iter_comm : ∀ (a b : ℕ) (x : Seq2 N),
      ((V₁^[a] (V₂^[b] x)).head = (V₂^[b] (V₁^[a] x)).head ∧
       ∀ m, (V₁^[a] (V₂^[b] x)).tail m = (V₂^[b] (V₁^[a] x)).tail m) := by
    intro a b x
    have hV1_iter : ∀ n (y z : Seq2 N), (y.head = z.head ∧ ∀ m, y.tail m = z.tail m) →
        ((V₁^[n] y).head = (V₁^[n] z).head ∧ ∀ m, (V₁^[n] y).tail m = (V₁^[n] z).tail m) := by
      intro n
      induction n with
      | zero => intro y z h; exact h
      | succ k ih => intro y z h; exact ih _ _ (hV_congr y z h).1
    have hV2_iter : ∀ n (y z : Seq2 N), (y.head = z.head ∧ ∀ m, y.tail m = z.tail m) →
        ((V₂^[n] y).head = (V₂^[n] z).head ∧ ∀ m, (V₂^[n] y).tail m = (V₂^[n] z).tail m) := by
      intro n
      induction n with
      | zero => intro y z h; exact h
      | succ k ih => intro y z h; exact ih _ _ (hV_congr y z h).2
    have hstep1 : ∀ (k : ℕ) (y : Seq2 N),
        ((V₁ (V₂^[k] y)).head = (V₂^[k] (V₁ y)).head ∧
         ∀ m, (V₁ (V₂^[k] y)).tail m = (V₂^[k] (V₁ y)).tail m) := by
      intro k
      induction k with
      | zero => intro y; exact ⟨rfl, fun _ => rfl⟩
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hc1 := hV_comm_val (V₂^[k] y)
        have hc2 := (hV_congr _ _ (ih y)).2
        exact ⟨hc1.1.trans hc2.1, fun m => (hc1.2 m).trans (hc2.2 m)⟩
    induction a generalizing x with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ a ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1' := (hV_congr _ _ (ih x)).1
      have h2' := hstep1 b (V₁^[a] x)
      exact ⟨h1'.1.trans h2'.1, fun m => (h1'.2 m).trans (h2'.2 m)⟩
  let x₀ : Seq2 N := Seq2.embed h₀
  have hhead_iter : ∀ a b : ℕ, (V₁^[a] (V₂^[b] x₀)).head = (T₁ ^ a * T₂ ^ b) *ᵥ h₀ := by
    intro a b
    have h1_hd : ∀ k (y : Seq2 N), (V₁^[k] y).head = (T₁ ^ k) *ᵥ y.head := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
        change T₁ *ᵥ (V₁^[k] y).head = T₁ *ᵥ (T₁ ^ k *ᵥ y.head)
        rw [ih]
    have h2_hd : ∀ k (y : Seq2 N), (V₂^[k] y).head = (T₂ ^ k) *ᵥ y.head := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
        change T₂ *ᵥ (V₂^[k] y).head = T₂ *ᵥ (T₂ ^ k *ᵥ y.head)
        rw [ih]
    rw [h1_hd, h2_hd, Matrix.mulVec_mulVec]
    rfl
  have hinner_shift : ∀ j₁ k₁ a b : ℕ,
      Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₁ + a] (V₂^[k₁ + b] x₀)) =
        vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀) := by
    intro j₁ k₁ a b
    have hV1_k : ∀ n x y, Seq2.inner (V₁^[n] x) (V₁^[n] y) = Seq2.inner x y := by
      intro n
      induction n with
      | zero => intro x y; rfl
      | succ n ih => intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hV₁_iso, ih]
    have hV2_k : ∀ n x y, Seq2.inner (V₂^[n] x) (V₂^[n] y) = Seq2.inner x y := by
      intro n
      induction n with
      | zero => intro x y; rfl
      | succ n ih => intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hV₂_iso, ih]
    rw [Function.iterate_add_apply, hV1_k]
    have hswap := hV_iter_comm a (k₁ + b) x₀
    rw [(hV_eq_inner _ _ hswap (V₂^[k₁] x₀)).2]
    rw [Function.iterate_add_apply, hV2_k]
    have hswap2 := hV_iter_comm a b x₀
    rw [← (hV_eq_inner _ _ hswap2 x₀).2]
    rw [Seq2.inner_eq_of_ge (B := (V₁^[a] (V₂^[b] x₀)).supp) (by simp [x₀, Seq2.embed]) le_rfl]
    have hzero_pair : ∀ p : PairVec N, pairInner (0 : PairVec N) p = 0 := fun p => by
      simp [pairInner, vecInner]
    rw [hhead_iter]
    simp [x₀, Seq2.embed, hzero_pair]
  have hcesaro : ∀ M : ℕ, D < M →
      0 ≤ (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
        (((M - a : ℕ) : ℝ) / (M : ℝ)) * (((M - b : ℕ) : ℝ) / (M : ℝ)) *
          (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)).re) := by
    intro M hDM
    let Q : ℕ := M + D + 1
    have hQ_pos : 0 < Q := by omega
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    let ψ : ℕ → ℕ → Seq2 N := fun u v =>
      Seq2.finSum (Finset.range M) fun j =>
        Seq2.finSum (Finset.range M) fun k =>
          Seq2.smul ((rootOfUnity Q) ^ (-((u * j + v * k : ℕ) : ℤ))) (V₁^[j] (V₂^[k] x₀))
    have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.range Q, ∑ v ∈ Finset.range Q,
        (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
          c a b * ((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b).re *
          (Seq2.inner (ψ u v) (ψ u v)).re := by
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      refine mul_nonneg (hpos ((rootOfUnity Q) ^ u) ((rootOfUnity Q) ^ v)
        (by rw [norm_pow, norm_rootOfUnity, one_pow])
        (by rw [norm_pow, norm_rootOfUnity, one_pow]))
        (Seq2.inner_self_re_nonneg (ψ u v)).1
    have hre_eq : ∀ u v : ℕ,
        (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
          c a b * ((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b).re *
          (Seq2.inner (ψ u v) (ψ u v)).re =
        ((∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
          c a b * ((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b) *
          Seq2.inner (ψ u v) (ψ u v)).re := by
      intro u v
      rw [Complex.mul_re, (Seq2.inner_self_re_nonneg (ψ u v)).2, mul_zero, sub_zero]
    simp_rw [hre_eq, ← Complex.re_sum] at hsum_nonneg
    have hne : rootOfUnity Q ≠ 0 := by
      intro h0; have := norm_rootOfUnity Q; rw [h0, norm_zero] at this; norm_num at this
    have hexpand : ∑ u ∈ Finset.range Q, ∑ v ∈ Finset.range Q,
        (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
          c a b * ((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b) *
          Seq2.inner (ψ u v) (ψ u v) =
        ((Q : ℂ) ^ 2) * ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
          ((M - a : ℕ) : ℂ) * ((M - b : ℕ) : ℂ) *
            (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)) := by
      have hψ_inner : ∀ u v : ℕ, Seq2.inner (ψ u v) (ψ u v) =
          ∑ j₁ ∈ Finset.range M, ∑ k₁ ∈ Finset.range M,
            ∑ j₂ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
              (rootOfUnity Q) ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ) + ((k₁ : ℤ) - (k₂ : ℤ)) * (v : ℤ)) *
                Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀)) := by
        intro u v
        dsimp [ψ]
        simp_rw [Seq2.inner_finSum_left, Seq2.inner_finSum_right,
          Seq2.inner_smul_left, Seq2.inner_smul_right]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun k₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        have hcast1 : ((u * j₁ + v * k₁ : ℕ) : ℤ) = (u : ℤ) * (j₁ : ℤ) + (v : ℤ) * (k₁ : ℤ) := by
          push_cast; rfl
        have hconj : starRingEnd ℂ ((rootOfUnity Q) ^ (-((u * j₁ + v * k₁ : ℕ) : ℤ))) =
            (rootOfUnity Q) ^ ((u * j₁ + v * k₁ : ℕ) : ℤ) := by
          rw [zpow_neg, zpow_natCast, map_inv₀, conj_rootOfUnity_pow, zpow_neg, inv_inv, zpow_natCast]
        rw [← hcast1, hconj, ← mul_assoc, ← zpow_add₀ hne]
        congr 2
        push_cast; ring
      have hL : ∑ u ∈ Finset.range Q, ∑ v ∈ Finset.range Q,
          (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
            c a b * ((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b) *
            Seq2.inner (ψ u v) (ψ u v) =
          ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
            ∑ j₁ ∈ Finset.range M, ∑ k₁ ∈ Finset.range M,
              ∑ j₂ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
                (c a b * Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀))) *
                  (∑ u ∈ Finset.range Q, ((rootOfUnity Q) ^ ((a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ))) ^ u) *
                  (∑ v ∈ Finset.range Q, ((rootOfUnity Q) ^ ((b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ))) ^ v) := by
        simp_rw [hψ_inner, Finset.sum_mul, Finset.mul_sum]
        have hpt : ∀ (u v a b j₁ k₁ j₂ k₂ : ℕ),
            c a b * ((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b *
              ((rootOfUnity Q) ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ) + ((k₁ : ℤ) - (k₂ : ℤ)) * (v : ℤ)) *
                Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀))) =
            c a b * Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀)) *
              ((rootOfUnity Q) ^ ((a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ))) ^ u *
              ((rootOfUnity Q) ^ ((b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ))) ^ v := by
          intro u v a b j₁ k₁ j₂ k₂
          have hpow : ((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b *
              (rootOfUnity Q) ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ) + ((k₁ : ℤ) - (k₂ : ℤ)) * (v : ℤ)) =
              ((rootOfUnity Q) ^ ((a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ))) ^ u *
              ((rootOfUnity Q) ^ ((b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ))) ^ v := by
            rw [← pow_mul, ← pow_mul, ← zpow_natCast (rootOfUnity Q) (u * a),
                ← zpow_natCast (rootOfUnity Q) (v * b), ← zpow_add₀ hne, ← zpow_add₀ hne,
                ← zpow_natCast ((rootOfUnity Q) ^ ((a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ))) u,
                ← zpow_natCast ((rootOfUnity Q) ^ ((b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ))) v,
                ← zpow_mul, ← zpow_mul, ← zpow_add₀ hne]
            congr 1; push_cast; ring
          calc
            c a b * ((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b *
                ((rootOfUnity Q) ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ) + ((k₁ : ℤ) - (k₂ : ℤ)) * (v : ℤ)) *
                  Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀)))
                = (c a b * Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀))) *
                    (((rootOfUnity Q) ^ u) ^ a * ((rootOfUnity Q) ^ v) ^ b *
                      (rootOfUnity Q) ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ) + ((k₁ : ℤ) - (k₂ : ℤ)) * (v : ℤ))) := by ring
            _ = c a b * Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀)) *
                  ((rootOfUnity Q) ^ ((a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ))) ^ u *
                  ((rootOfUnity Q) ^ ((b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ))) ^ v := by rw [hpow]; ring
        have hpull : ∀ (S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ),
            ∑ t ∈ S, ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
              ∑ j₁ ∈ Finset.range M, ∑ k₁ ∈ Finset.range M,
                ∑ j₂ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M, f t a b j₁ k₁ j₂ k₂ =
            ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
              ∑ j₁ ∈ Finset.range M, ∑ k₁ ∈ Finset.range M,
                ∑ j₂ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M, ∑ t ∈ S, f t a b j₁ k₁ j₂ k₂ := by
          intro S f
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.sum_comm]
        simp_rw [hpt]
        have hstep1 := Finset.sum_congr (s₁ := Finset.range Q) rfl fun u _ =>
          hpull (Finset.range Q) (fun v a b j₁ k₁ j₂ k₂ =>
            c a b * Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀)) *
              ((rootOfUnity Q) ^ ((a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ))) ^ u *
              ((rootOfUnity Q) ^ ((b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ))) ^ v)
        rw [hstep1, hpull]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun k₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haD : a ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbD : b ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hdiv_u : ∀ j₁ ∈ Finset.range M, ∀ j₂ ∈ Finset.range M,
          ((Q : ℤ) ∣ (a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ)) ↔ j₂ = j₁ + a := by
        intro j₁ hj₁ j₂ hj₂
        have hj1 : j₁ < M := Finset.mem_range.mp hj₁
        have hj2 : j₂ < M := Finset.mem_range.mp hj₂
        constructor
        · rintro ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            rcases lt_or_gt_of_ne hqne with hlt | hgt
            · have : (Q : ℤ) * q ≤ -(Q : ℤ) := by nlinarith
              omega
            · have : (Q : ℤ) ≤ (Q : ℤ) * q := by nlinarith
              omega
          subst hq0; omega
        · rintro rfl
          have h0 : (a : ℤ) + (j₁ : ℤ) - ((j₁ + a : ℕ) : ℤ) = 0 := by push_cast; ring
          rw [h0]; exact dvd_zero _
      have hdiv_v : ∀ k₁ ∈ Finset.range M, ∀ k₂ ∈ Finset.range M,
          ((Q : ℤ) ∣ (b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ)) ↔ k₂ = k₁ + b := by
        intro k₁ hk₁ k₂ hk₂
        have hk1 : k₁ < M := Finset.mem_range.mp hk₁
        have hk2 : k₂ < M := Finset.mem_range.mp hk₂
        constructor
        · rintro ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            rcases lt_or_gt_of_ne hqne with hlt | hgt
            · have : (Q : ℤ) * q ≤ -(Q : ℤ) := by nlinarith
              omega
            · have : (Q : ℤ) ≤ (Q : ℤ) * q := by nlinarith
              omega
          subst hq0; omega
        · rintro rfl
          have h0 : (b : ℤ) + (k₁ : ℤ) - ((k₁ + b : ℕ) : ℤ) = 0 := by push_cast; ring
          rw [h0]; exact dvd_zero _
      simp_rw [sum_rootOfUnity_zpow hQ_pos]
      have hcol : ∑ j₁ ∈ Finset.range M, ∑ k₁ ∈ Finset.range M,
          ∑ j₂ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
            c a b * Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀)) *
              (if (Q : ℤ) ∣ (a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) then (Q : ℂ) else 0) *
              (if (Q : ℤ) ∣ (b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ) then (Q : ℂ) else 0) =
          ∑ j₁ ∈ Finset.range (M - a), ∑ k₁ ∈ Finset.range (M - b),
            ((Q : ℂ) ^ 2) * (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)) := by
        have houter : ∀ j₁ ∈ Finset.range M,
            ∑ k₁ ∈ Finset.range M, ∑ j₂ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
              c a b * Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀)) *
                (if (Q : ℤ) ∣ (a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) then (Q : ℂ) else 0) *
                (if (Q : ℤ) ∣ (b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ) then (Q : ℂ) else 0) =
            if j₁ < M - a then
              ∑ k₁ ∈ Finset.range (M - b),
                ((Q : ℂ) ^ 2) * (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀))
            else 0 := by
          intro j₁ hj₁
          by_cases hj1_lt : j₁ < M - a
          · simp only [hj1_lt, ↓reduceIte]
            have hmem_j2 : j₁ + a ∈ Finset.range M := Finset.mem_range.mpr (by omega)
            have hinner : ∀ k₁ ∈ Finset.range M,
                ∑ j₂ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
                  c a b * Seq2.inner (V₁^[j₁] (V₂^[k₁] x₀)) (V₁^[j₂] (V₂^[k₂] x₀)) *
                    (if (Q : ℤ) ∣ (a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) then (Q : ℂ) else 0) *
                    (if (Q : ℤ) ∣ (b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ) then (Q : ℂ) else 0) =
                if k₁ < M - b then
                  ((Q : ℂ) ^ 2) * (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀))
                else 0 := by
              intro k₁ hk₁
              rw [Finset.sum_eq_single (j₁ + a)]
              · by_cases hk1_lt : k₁ < M - b
                · simp only [hk1_lt, ↓reduceIte]
                  have hmem_k2 : k₁ + b ∈ Finset.range M := Finset.mem_range.mpr (by omega)
                  rw [Finset.sum_eq_single (k₁ + b)]
                  · simp only [(hdiv_u j₁ hj₁ (j₁ + a) hmem_j2).mpr rfl,
                        (hdiv_v k₁ hk₁ (k₁ + b) hmem_k2).mpr rfl, ↓reduceIte, hinner_shift]
                    ring
                  · intro k₂ hk₂ hne
                    have hnd : ¬ ((Q : ℤ) ∣ (b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ)) :=
                      mt (hdiv_v k₁ hk₁ k₂ hk₂).mp hne
                    simp [hnd]
                  · intro hnot; exact False.elim (hnot hmem_k2)
                · simp only [hk1_lt, ↓reduceIte]
                  refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
                  have hne : k₂ ≠ k₁ + b := by
                    have := Finset.mem_range.mp hk₂; omega
                  have hnd : ¬ ((Q : ℤ) ∣ (b : ℤ) + (k₁ : ℤ) - (k₂ : ℤ)) :=
                    mt (hdiv_v k₁ hk₁ k₂ hk₂).mp hne
                  simp [hnd]
              · intro j₂ hj₂ hne
                refine Finset.sum_eq_zero fun k₂ _ => ?_
                have hnd : ¬ ((Q : ℤ) ∣ (a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ)) :=
                  mt (hdiv_u j₁ hj₁ j₂ hj₂).mp hne
                simp [hnd]
              · intro hnot; exact False.elim (hnot hmem_j2)
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
            congr 1
            ext k₁
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          · simp only [hj1_lt, ↓reduceIte]
            refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun j₂ hj₂ =>
              Finset.sum_eq_zero fun k₂ _ => ?_
            have hne : j₂ ≠ j₁ + a := by
              have := Finset.mem_range.mp hj₂; omega
            have hnd : ¬ ((Q : ℤ) ∣ (a : ℤ) + (j₁ : ℤ) - (j₂ : ℤ)) :=
              mt (hdiv_u j₁ hj₁ j₂ hj₂).mp hne
            simp [hnd]
        rw [Finset.sum_congr rfl houter, ← Finset.sum_filter]
        congr 1
        ext j₁
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hcol]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hexpand] at hsum_nonneg
    have hQ2_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
    have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    have hre_s : (((Q : ℂ) ^ 2) * ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
        ((M - a : ℕ) : ℂ) * ((M - b : ℕ) : ℂ) *
          (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀))).re =
        ((Q : ℝ) ^ 2) * ((M : ℝ) ^ 2) * ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
          (((M - a : ℕ) : ℝ) / (M : ℝ)) * (((M - b : ℕ) : ℝ) / (M : ℝ)) *
            (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)).re := by
      have hcast : ((Q : ℂ) ^ 2) = (((Q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hc2 : ((M - a : ℕ) : ℂ) * ((M - b : ℕ) : ℂ) =
          ((((M - a : ℕ) : ℝ) * ((M - b : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hM_pos.ne']
    rw [hre_s] at hsum_nonneg
    have hQM_pos : 0 < ((Q : ℝ) ^ 2) * ((M : ℝ) ^ 2) := mul_pos hQ2_pos hM2_pos
    exact nonneg_of_mul_nonneg_right hsum_nonneg hQM_pos
  have htend : Filter.Tendsto (fun M : ℕ =>
      ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
        (((M - a : ℕ) : ℝ) / (M : ℝ)) * (((M - b : ℕ) : ℝ) / (M : ℝ)) *
          (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)).re)
      Filter.atTop
      (nhds (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
        (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)).re)) := by
    have hratio : ∀ k : ℕ, Filter.Tendsto (fun M : ℕ => ((M - k : ℕ) : ℝ) / (M : ℝ)) Filter.atTop (nhds 1) := by
      intro k
      have hev : ∀ᶠ M : ℕ in Filter.atTop, ((M - k : ℕ) : ℝ) / (M : ℝ) = 1 - (k : ℝ) / (M : ℝ) := by
        filter_upwards [Filter.eventually_gt_atTop k] with M hM
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub (le_of_lt hM), sub_div, div_self hM_ne]
      have hsub : Filter.Tendsto (fun M : ℕ => (1 : ℝ) - (k : ℝ) / (M : ℝ)) Filter.atTop (nhds ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      exact hsub.congr' (hev.mono fun _ h => h.symm)
    have hsum_tend : ∀ (S : Finset ℕ) (g : ℕ → ℕ → ℝ) (l : ℕ → ℝ),
        (∀ i ∈ S, Filter.Tendsto (fun M => g i M) Filter.atTop (nhds (l i))) →
        Filter.Tendsto (fun M => ∑ i ∈ S, g i M) Filter.atTop (nhds (∑ i ∈ S, l i)) := by
      intro S g l hg
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    refine hsum_tend _ _ _ fun a _ => hsum_tend _ _ _ fun b _ => ?_
    have hmul := ((hratio a).mul (hratio b)).mul
      (tendsto_const_nhds (x := (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)).re))
    simpa only [one_mul] using hmul
  have hge0 : 0 ≤ ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
      (c a b * vecInner h₀ ((T₁ ^ a * T₂ ^ b) *ᵥ h₀)).re :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨D + 1, fun M hM => hcesaro M hM⟩)
  simpa [Complex.re_sum] using hge0

end Optim.BohrRadius
