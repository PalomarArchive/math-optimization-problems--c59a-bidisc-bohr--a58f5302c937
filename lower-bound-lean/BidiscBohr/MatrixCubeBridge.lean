module

public import BidiscBohr.BohrMasterBridge

@[expose] public section

namespace Optim.BohrRadius

open scoped Matrix ComplexOrder

lemma complex_two_re_mul_le {w a b : ℂ} (hw : ‖w‖ = 1) (e : ℝ) :
    -(|e| * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ≤ 2 * (w * starRingEnd ℂ a * (e : ℂ) * b).re := by
  have h1 : |(w * starRingEnd ℂ a * (e : ℂ) * b).re| ≤ |e| * ‖a‖ * ‖b‖ := by
    calc |(w * starRingEnd ℂ a * (e : ℂ) * b).re|
        ≤ ‖w * starRingEnd ℂ a * (e : ℂ) * b‖ := Complex.abs_re_le_norm _
      _ = ‖w‖ * ‖starRingEnd ℂ a‖ * ‖(e : ℂ)‖ * ‖b‖ := by rw [norm_mul, norm_mul, norm_mul]
      _ = |e| * ‖a‖ * ‖b‖ := by
        rw [hw, one_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]; ring
  have h2 : -( |e| * ‖a‖ * ‖b‖ ) ≤ (w * starRingEnd ℂ a * (e : ℂ) * b).re := by
    linarith [(abs_le.mp h1).1]
  have ham : 2 * ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have he : 0 ≤ |e| := abs_nonneg e
  nlinarith

lemma complex_rank1_cube_nonneg {N R : ℕ} (A B : Matrix (Fin N) (Fin R) ℝ)
    (w : ℂ) (hw : ‖w‖ = 1) (v : Fin N → ℂ) :
    0 ≤ (star v ⬝ᵥ
      ((A.map Complex.ofReal * (A.map Complex.ofReal)ᴴ +
        B.map Complex.ofReal * (B.map Complex.ofReal)ᴴ +
        starRingEnd ℂ w • (A.map Complex.ofReal * (B.map Complex.ofReal)ᴴ) +
        w • (B.map Complex.ofReal * (A.map Complex.ofReal)ᴴ)) *ᵥ v)).re := by
  have hid : star v ⬝ᵥ
      ((A.map Complex.ofReal * (A.map Complex.ofReal)ᴴ +
        B.map Complex.ofReal * (B.map Complex.ofReal)ᴴ +
        starRingEnd ℂ w • (A.map Complex.ofReal * (B.map Complex.ofReal)ᴴ) +
        w • (B.map Complex.ofReal * (A.map Complex.ofReal)ᴴ)) *ᵥ v) =
      ∑ t : Fin R,
        starRingEnd ℂ ((∑ i : Fin N, (A i t : ℂ) * v i) + starRingEnd ℂ w * (∑ i : Fin N, (B i t : ℂ) * v i)) *
          ((∑ i : Fin N, (A i t : ℂ) * v i) + starRingEnd ℂ w * (∑ i : Fin N, (B i t : ℂ) * v i)) := by
    have hww : starRingEnd ℂ w * w = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
    have hquad : ∀ (X Y : Matrix (Fin N) (Fin R) ℝ),
        star v ⬝ᵥ ((X.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) *ᵥ v) =
        ∑ t : Fin R,
          (∑ i : Fin N, starRingEnd ℂ ((X i t : ℂ) * v i)) * (∑ j : Fin N, (Y j t : ℂ) * v j) := by
      intro X Y
      calc star v ⬝ᵥ ((X.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) *ᵥ v)
          = ∑ i : Fin N, starRingEnd ℂ (v i) *
              ∑ j : Fin N, (∑ t : Fin R, (X i t : ℂ) * (Y j t : ℂ)) * v j := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.map_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
        _ = ∑ i : Fin N, ∑ j : Fin N, ∑ t : Fin R,
              starRingEnd ℂ ((X i t : ℂ) * v i) * ((Y j t : ℂ) * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_mul, Complex.conj_ofReal]; ring
        _ = ∑ t : Fin R, ∑ i : Fin N, ∑ j : Fin N,
              starRingEnd ℂ ((X i t : ℂ) * v i) * ((Y j t : ℂ) * v j) := by
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ t : Fin R,
              (∑ i : Fin N, starRingEnd ℂ ((X i t : ℂ) * v i)) * (∑ j : Fin N, (Y j t : ℂ) * v j) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hquad]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hconj_sum : ∀ (X : Matrix (Fin N) (Fin R) ℝ),
        ∑ i : Fin N, starRingEnd ℂ ((X i t : ℂ) * v i) =
        starRingEnd ℂ (∑ i : Fin N, (X i t : ℂ) * v i) := fun X => (map_sum _ _ _).symm
    rw [hconj_sum A, hconj_sum B]
    set α := ∑ i : Fin N, (A i t : ℂ) * v i
    set β := ∑ i : Fin N, (B i t : ℂ) * v i
    calc starRingEnd ℂ α * α + starRingEnd ℂ β * β +
          starRingEnd ℂ w * (starRingEnd ℂ α * β) + w * (starRingEnd ℂ β * α)
        = starRingEnd ℂ α * α + (w * starRingEnd ℂ w) * (starRingEnd ℂ β * β) +
          starRingEnd ℂ w * (starRingEnd ℂ α * β) + w * (starRingEnd ℂ β * α) := by
            rw [mul_comm w (starRingEnd ℂ w), hww, one_mul]
      _ = starRingEnd ℂ (α + starRingEnd ℂ w * β) * (α + starRingEnd ℂ w * β) := by
            rw [map_add, map_mul, starRingEnd_self_apply]; ring
  rw [hid, Complex.re_sum]
  refine Finset.sum_nonneg fun t _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  positivity

lemma complex_error_cube_nonneg {N : ℕ} (E : Matrix (Fin N) (Fin N) ℝ)
    (dP dQ : Fin N → ℝ)
    (hP : ∀ i, ∑ j : Fin N, |E i j| ≤ dP i)
    (hQ : ∀ j, ∑ i : Fin N, |E i j| ≤ dQ j)
    (w : ℂ) (hw : ‖w‖ = 1) (v : Fin N → ℂ) :
    0 ≤ (star v ⬝ᵥ
      ((Matrix.diagonal (fun i => ((dP i + dQ i : ℝ) : ℂ)) +
        starRingEnd ℂ w • E.map Complex.ofReal +
        w • (E.map Complex.ofReal)ᴴ) *ᵥ v)).re := by
  have h1 : (star v ⬝ᵥ (Matrix.diagonal (fun i => ((dP i + dQ i : ℝ) : ℂ)) *ᵥ v)).re =
      ∑ i : Fin N, (dP i + dQ i) * ‖v i‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : starRingEnd ℂ (v i) * (((dP i + dQ i : ℝ) : ℂ) * v i) =
        (((dP i + dQ i) * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      calc starRingEnd ℂ (v i) * (((dP i + dQ i : ℝ) : ℂ) * v i)
          = ((dP i + dQ i : ℝ) : ℂ) * (v i * starRingEnd ℂ (v i)) := by ring
        _ = ((dP i + dQ i : ℝ) : ℂ) * ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = _ := by push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have h2 : (star v ⬝ᵥ ((starRingEnd ℂ w • E.map Complex.ofReal +
      w • (E.map Complex.ofReal)ᴴ) *ᵥ v)).re =
      ∑ i : Fin N, ∑ j : Fin N, 2 * (starRingEnd ℂ w * starRingEnd ℂ (v i) * (E i j : ℂ) * v j).re := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re]
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Matrix.map_apply,
      Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    simp_rw [Finset.mul_sum]
    simp_rw [Complex.re_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconj_eq : (w * (starRingEnd ℂ (v j) * ((E i j : ℂ) * v i))).re =
        (starRingEnd ℂ w * starRingEnd ℂ (v i) * (E i j : ℂ) * v j).re := by
      have hc := Complex.conj_re (starRingEnd ℂ w * starRingEnd ℂ (v i) * (E i j : ℂ) * v j)
      rw [← hc]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    rw [hconj_eq]
    have hassoc : starRingEnd ℂ w * (starRingEnd ℂ (v i) * ((E i j : ℂ) * v j)) =
        starRingEnd ℂ w * starRingEnd ℂ (v i) * (E i j : ℂ) * v j := by ring
    rw [hassoc]; ring
  rw [add_assoc, Matrix.add_mulVec, dotProduct_add, Complex.add_re, h1, h2]
  have hw' : ‖starRingEnd ℂ w‖ = 1 := by rw [Complex.norm_conj, hw]
  have hge : ∑ i : Fin N, ∑ j : Fin N, -(|E i j| * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) ≤
      ∑ i : Fin N, ∑ j : Fin N, 2 * (starRingEnd ℂ w * starRingEnd ℂ (v i) * (E i j : ℂ) * v j).re :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      complex_two_re_mul_le hw' (E i j)
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, |E i j| * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) =
      (∑ i : Fin N, (∑ j : Fin N, |E i j|) * ‖v i‖ ^ 2) +
      (∑ j : Fin N, (∑ i : Fin N, |E i j|) * ‖v j‖ ^ 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have hboundP : ∑ i : Fin N, (∑ j : Fin N, |E i j|) * ‖v i‖ ^ 2 ≤ ∑ i : Fin N, dP i * ‖v i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hP i) (sq_nonneg _)
  have hboundQ : ∑ j : Fin N, (∑ i : Fin N, |E i j|) * ‖v j‖ ^ 2 ≤ ∑ j : Fin N, dQ j * ‖v j‖ ^ 2 :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hQ j) (sq_nonneg _)
  have hsum_neg : ∑ i : Fin N, ∑ j : Fin N, -(|E i j| * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) =
      -(∑ i : Fin N, ∑ j : Fin N, |E i j| * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
    simp_rw [Finset.sum_neg_distrib]
  have hdiag_split : ∑ i : Fin N, (dP i + dQ i) * ‖v i‖ ^ 2 =
      (∑ i : Fin N, dP i * ‖v i‖ ^ 2) + (∑ i : Fin N, dQ i * ‖v i‖ ^ 2) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

lemma real_symm_diagDom_posDef {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (hRs : R.IsSymm)
    (hdom : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, |R i j| < R i i) :
    (R.map Complex.ofReal).PosDef := by
  have hH : (R.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
    have : R j i = R i j := congrFun (congrFun hRs.eq i) j
    rw [this]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
  have him : (star v ⬝ᵥ ((R.map Complex.ofReal) *ᵥ v)).im = 0 := by
    have hself := hH.isSelfAdjoint
    have hconj := congrArg (starRingEnd ℂ) (show star v ⬝ᵥ ((R.map Complex.ofReal) *ᵥ v) =
      star v ⬝ᵥ ((R.map Complex.ofReal) *ᵥ v) from rfl)
    have hrev : starRingEnd ℂ (star v ⬝ᵥ ((R.map Complex.ofReal) *ᵥ v)) =
        star v ⬝ᵥ ((R.map Complex.ofReal) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
        map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have : R j i = R i j := congrFun (congrFun hRs.eq i) j
      rw [this]; ring
    have him2 := congrArg Complex.im hrev
    simp only [Complex.conj_im] at him2
    linarith
  have hre_pos : 0 < (star v ⬝ᵥ ((R.map Complex.ofReal) *ᵥ v)).re := by
    have hsum : (star v ⬝ᵥ ((R.map Complex.ofReal) *ᵥ v)).re =
        ∑ i : Fin N, R i i * ‖v i‖ ^ 2 +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (starRingEnd ℂ (v i) * (R i j : ℂ) * v j).re := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
        Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum, Complex.re_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · have hmul : starRingEnd ℂ (v i) * ((R i i : ℂ) * v i) = ((R i i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
          calc starRingEnd ℂ (v i) * ((R i i : ℂ) * v i)
              = (R i i : ℂ) * (v i * starRingEnd ℂ (v i)) := by ring
            _ = (R i i : ℂ) * ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            _ = _ := by push_cast; ring
        rw [hmul, Complex.ofReal_re]
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; ring
    have hoff_ge : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, -(|R i j| * ‖v i‖ ^ 2) ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (starRingEnd ℂ (v i) * (R i j : ℂ) * v j).re := by
      have hhalf : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            -(|R i j| * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) ≤
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (starRingEnd ℂ (v i) * (R i j : ℂ) * v j).re := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 := complex_two_re_mul_le (w := (1 : ℂ)) (by simp) (R i j) (a := v i) (b := v j)
        simp only [one_mul] at h1
        linarith
      have hsym_eq : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |R i j| * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |R i j| * ‖v i‖ ^ 2 := by
        have h1 : ∀ i j : Fin N, |R i j| * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 =
            |R i j| * ‖v i‖ ^ 2 / 2 + |R i j| * ‖v j‖ ^ 2 / 2 := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        have hswap : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |R i j| * ‖v j‖ ^ 2 / 2 =
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |R i j| * ‖v i‖ ^ 2 / 2 := by
          have hite : ∀ f : Fin N → Fin N → ℝ,
              ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
              ∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else f i j := by
            intro f
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.add_sum_erase (s := Finset.univ) (a := i) _ (Finset.mem_univ i)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
          rw [hite, hite, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            have hrij : R j i = R i j := congrFun (congrFun hRs.eq i) j
            simp [hij, hji, hrij]
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hneg_eq : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, -(|R i j| * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, -(|R i j| * ‖v i‖ ^ 2) := by
        simp_rw [Finset.sum_neg_distrib]
        exact congrArg Neg.neg hsym_eq
      rwa [hneg_eq] at hhalf
    have hlow : ∑ i : Fin N, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * ‖v i‖ ^ 2 ≤
        (star v ⬝ᵥ ((R.map Complex.ofReal) *ᵥ v)).re := by
      rw [hsum]
      have hrew : ∑ i : Fin N, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * ‖v i‖ ^ 2 =
          ∑ i : Fin N, R i i * ‖v i‖ ^ 2 +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, -(|R i j| * ‖v i‖ ^ 2) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_neg_distrib]
        ring
      linarith
    have hex : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hpos_i0 : 0 < (R i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |R i₀ j|) * ‖v i₀‖ ^ 2 := by
      have hgap : 0 < R i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |R i₀ j| := by linarith [hdom i₀]
      have hvn : 0 < ‖v i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
      exact mul_pos hgap hvn
    have hsum_pos : 0 < ∑ i : Fin N, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * ‖v i‖ ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [hdom i]) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, hpos_i0⟩
    linarith
  rw [Complex.lt_def]
  exact ⟨hre_pos, him.symm⟩

private lemma real_gram_quad_nonneg {N R : ℕ} (L : Matrix (Fin N) (Fin R) ℝ) (v : Fin N → ℂ) :
    0 ≤ (star v ⬝ᵥ ((L.map Complex.ofReal * (L.map Complex.ofReal)ᴴ) *ᵥ v)).re := by
  have hid : star v ⬝ᵥ ((L.map Complex.ofReal * (L.map Complex.ofReal)ᴴ) *ᵥ v) =
      ∑ t : Fin R,
        starRingEnd ℂ (∑ i : Fin N, (L i t : ℂ) * v i) * (∑ i : Fin N, (L i t : ℂ) * v i) := by
    calc star v ⬝ᵥ ((L.map Complex.ofReal * (L.map Complex.ofReal)ᴴ) *ᵥ v)
        = ∑ i : Fin N, starRingEnd ℂ (v i) *
            ∑ j : Fin N, (∑ t : Fin R, (L i t : ℂ) * (L j t : ℂ)) * v j := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.map_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ t : Fin R,
            starRingEnd ℂ ((L i t : ℂ) * v i) * ((L j t : ℂ) * v j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [map_mul, Complex.conj_ofReal]; ring
      _ = ∑ t : Fin R, ∑ i : Fin N, ∑ j : Fin N,
            starRingEnd ℂ ((L i t : ℂ) * v i) * ((L j t : ℂ) * v j) := by
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ t : Fin R,
            (∑ i : Fin N, starRingEnd ℂ ((L i t : ℂ) * v i)) * (∑ j : Fin N, (L j t : ℂ) * v j) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ t : Fin R,
            starRingEnd ℂ (∑ i : Fin N, (L i t : ℂ) * v i) * (∑ j : Fin N, (L j t : ℂ) * v j) := by
          refine Finset.sum_congr rfl fun t _ => by rw [map_sum]
  rw [hid, Complex.re_sum]
  refine Finset.sum_nonneg fun t _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  positivity

private lemma map_ofReal_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma map_ofReal_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.conj_ofReal]

private lemma map_ofReal_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_sum {ι : Type*} {m n : ℕ} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin n) ℝ) :
    (∑ k ∈ s, f k).map Complex.ofReal = ∑ k ∈ s, (f k).map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]

theorem matrixCube_posDef_of_sos_decomp {N M : ℕ}
    (hN : 3 ≤ N) (hM : M = N - 3)
    (mons : Fin N → ℕ × ℕ)
    (hmons1 : mons ⟨1, by omega⟩ = (1, 0))
    (hmons2 : mons ⟨2, by omega⟩ = (0, 1))
    (swap : Fin N ≃ Fin N)
    (hswap_invol : ∀ i, swap (swap i) = i)
    (hswap0 : swap ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hswap1 : swap ⟨1, by omega⟩ = ⟨2, by omega⟩)
    (hswap2 : swap ⟨2, by omega⟩ = ⟨1, by omega⟩)
    (J₀ J₁ : Matrix (Fin N) (Fin N) ℝ)
    (hJ_swap : ∀ i j, J₁ i j = J₀ (swap i) (swap j))
    (r B : ℝ)
    (Z₀ : Matrix (Fin N) (Fin N) ℝ)
    (hZ₀_sym : Z₀.IsSymm)
    (hZ₀_swap : ∀ i j, Z₀ (swap i) (swap j) = Z₀ i j)
    (hZ₀_00 : Z₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = -B / 2)
    (hZ₀_01 : Z₀ ⟨0, by omega⟩ ⟨1, by omega⟩ = r / 2)
    (hZ₀_02 : Z₀ ⟨0, by omega⟩ ⟨2, by omega⟩ = r / 2)
    (hZ₀_0ge3 : ∀ i : Fin N, 3 ≤ i.val → Z₀ ⟨0, by omega⟩ i = 0)
    (H : Fin M → Matrix (Fin N) (Fin N) ℝ)
    (hH_row0 : ∀ k (j : Fin N), H k ⟨0, by omega⟩ j = 0)
    (hH_col0 : ∀ k (i : Fin N), H k i ⟨0, by omega⟩ =
      if i.val = k.val + 3 then r ^ ((mons i).1 + (mons i).2) / 2 else 0)
    (hH_swap : ∀ (k : Fin M) (i j : Fin N) (hk' : (swap ⟨k.val + 3, by omega⟩).val - 3 < M),
      H ⟨(swap ⟨k.val + 3, by omega⟩).val - 3, hk'⟩ (swap i) (swap j) = H k i j)
    (R : Fin M → ℕ)
    (A Bmat : (k : Fin M) → Matrix (Fin N) (Fin (R k)) ℝ)
    (dP dQ : Fin M → Fin N → ℝ)
    (hE_P : ∀ k i, ∑ j : Fin N,
      |(J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ) i j| ≤ dP k i)
    (hE_Q : ∀ k j, ∑ i : Fin N,
      |(J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ) i j| ≤ dQ k j)
    (L Res : Matrix (Fin N) (Fin N) ℝ)
    (hRes_eq : Res = (J₀ᵀ * Z₀ * J₀ - Z₀) -
      (∑ k : Fin M, (A k * (A k)ᵀ + Bmat k * (Bmat k)ᵀ + Matrix.diagonal (fun i => dP k i + dQ k i))) -
      L * Lᵀ)
    (hRes_dom : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, |Res i j| < Res i i) :
    ∀ (w : Fin N → ℂ), (∀ i, ‖w i‖ = 1) →
      w ⟨0, by omega⟩ = 1 → w ⟨1, by omega⟩ = 1 → w ⟨2, by omega⟩ = 1 →
      ∃ Z : Matrix (Fin N) (Fin N) ℂ,
        Z.IsHermitian ∧
        ((J₀.map Complex.ofReal)ᴴ * Z * (J₀.map Complex.ofReal) - Z).PosDef ∧
        ((J₁.map Complex.ofReal)ᴴ * Z * (J₁.map Complex.ofReal) - Z).PosSemidef ∧
        Z ⟨0, by omega⟩ ⟨0, by omega⟩ = ((-B / 2 : ℝ) : ℂ) ∧
        ∀ (i : Fin N), i ≠ ⟨0, by omega⟩ →
          Z ⟨0, by omega⟩ i = (((r ^ ((mons i).1 + (mons i).2) / 2 : ℝ) : ℂ) * w i) := by
  have hRes_sym : Res.IsSymm := by
    rw [hRes_eq]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.diagonal_apply]
    have hZsym : ∀ a b, Z₀ b a = Z₀ a b := fun a b => congrFun (congrFun hZ₀_sym.eq a) b
    have hD0_sym : (J₀ᵀ * Z₀ * J₀) j i = (J₀ᵀ * Z₀ * J₀) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hZsym b a]; ring
    have hD0_t : ∑ x, (∑ x_1, J₀ x_1 j * Z₀ x_1 x) * J₀ x i =
        ∑ x, (∑ x_1, J₀ x_1 i * Z₀ x_1 x) * J₀ x j := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hD0_sym
    have hsum_sym : ∑ k : Fin M,
        ((∑ t, A k j t * A k i t) + (∑ t, Bmat k j t * Bmat k i t) +
          if j = i then dP k j + dQ k j else 0) =
        ∑ k : Fin M,
        ((∑ t, A k i t * A k j t) + (∑ t, Bmat k i t * Bmat k j t) +
          if i = j then dP k i + dQ k i else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun t _ => mul_comm _ _
        · refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      · by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
    have hL_sym : ∑ t, L j t * L i t = ∑ t, L i t * L j t :=
      Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [hD0_t, hZsym i j, hsum_sym, hL_sym]
  have hRes_pd : (Res.map Complex.ofReal).PosDef := real_symm_diagDom_posDef Res hRes_sym hRes_dom
  let mkZ : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun w =>
    Z₀.map Complex.ofReal +
      ∑ k : Fin M,
        (starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • (H k).map Complex.ofReal +
         w ⟨k.val + 3, by omega⟩ • ((H k).map Complex.ofReal)ᴴ)
  have hmkZ_herm : ∀ w, (mkZ w).IsHermitian := by
    intro w
    dsimp only [mkZ]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, RCLike.star_def, map_add, map_sum, map_mul,
      Complex.conj_ofReal, starRingEnd_self_apply]
    have hZij : Z₀ j i = Z₀ i j := congrFun (congrFun hZ₀_sym.eq i) j
    rw [hZij]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hmkZ_D0_pd : ∀ (w : Fin N → ℂ), (∀ i, ‖w i‖ = 1) →
      ((J₀.map Complex.ofReal)ᴴ * mkZ w * (J₀.map Complex.ofReal) - mkZ w).PosDef := by
    intro w hw
    let D0 := (J₀.map Complex.ofReal)ᴴ * mkZ w * (J₀.map Complex.ofReal) - mkZ w
    have hD0_herm : D0.IsHermitian := by
      dsimp only [D0]
      ext i j
      have h1 := congrFun (congrFun (hmkZ_herm w).eq i) j
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply,
        RCLike.star_def, map_sub, map_sum, map_mul, Complex.conj_ofReal]
      rw [← h1]
      simp only [Matrix.conjTranspose_apply, RCLike.star_def]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hab := congrFun (congrFun (hmkZ_herm w).eq b) a
      simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hab
      rw [hab]; ring
    have hD0_decomp : D0 = Res.map Complex.ofReal +
        (L.map Complex.ofReal * (L.map Complex.ofReal)ᴴ) +
        ∑ k : Fin M,
          ((A k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ +
           (Bmat k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ +
           starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • ((A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ) +
           w ⟨k.val + 3, by omega⟩ • ((Bmat k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ)) +
        ∑ k : Fin M,
          (Matrix.diagonal (fun i => ((dP k i + dQ k i : ℝ) : ℂ)) +
           starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • (J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal +
           w ⟨k.val + 3, by omega⟩ • ((J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal)ᴴ) := by
      let Jc := J₀.map Complex.ofReal
      have hlin : D0 = (J₀ᵀ * Z₀ * J₀ - Z₀).map Complex.ofReal +
          ∑ k : Fin M,
            (starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • (J₀ᵀ * H k * J₀ - H k).map Complex.ofReal +
             w ⟨k.val + 3, by omega⟩ • ((J₀ᵀ * H k * J₀ - H k).map Complex.ofReal)ᴴ) := by
        dsimp only [D0, mkZ]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
        have hrearr : ∀ (a b c d : Matrix (Fin N) (Fin N) ℂ), (a + b) - (c + d) = (a - c) + (b - d) :=
          fun a b c d => by abel
        rw [hrearr, ← Finset.sum_sub_distrib]
        congr 1
        · rw [map_ofReal_sub, map_ofReal_mul, map_ofReal_mul, map_ofReal_transpose]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, hrearr, ← smul_sub, ← smul_sub]
          congr 2
          · rw [map_ofReal_sub, map_ofReal_mul, map_ofReal_mul, map_ofReal_transpose]
          · rw [map_ofReal_sub, map_ofReal_mul, map_ofReal_mul, map_ofReal_transpose,
              Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hlin]
      conv_rhs =>
        rw [hRes_eq]
        simp only [map_ofReal_sub, map_ofReal_sum, map_ofReal_mul, map_ofReal_transpose]
      have hdiag_map : ∀ k : Fin M,
          (Matrix.diagonal (fun i => dP k i + dQ k i)).map Complex.ofReal =
          Matrix.diagonal (fun i => ((dP k i + dQ k i : ℝ) : ℂ)) := by
        intro k; ext i j; by_cases hij : i = j <;> simp [hij]
      have hsum_map : ∑ k : Fin M,
          (A k * (A k)ᵀ + Bmat k * (Bmat k)ᵀ + Matrix.diagonal (fun i => dP k i + dQ k i)).map Complex.ofReal =
          ∑ k : Fin M,
            ((A k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ +
             (Bmat k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ +
             Matrix.diagonal (fun i => ((dP k i + dQ k i : ℝ) : ℂ))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_ofReal_add, map_ofReal_add, map_ofReal_mul, map_ofReal_mul,
          map_ofReal_transpose, map_ofReal_transpose, hdiag_map k]
      rw [hsum_map]
      have hsplit_k : ∀ k : Fin M,
          starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • (J₀ᵀ * H k * J₀ - H k).map Complex.ofReal +
            w ⟨k.val + 3, by omega⟩ • ((J₀ᵀ * H k * J₀ - H k).map Complex.ofReal)ᴴ =
          (starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • ((A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ) +
           w ⟨k.val + 3, by omega⟩ • ((Bmat k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ)) +
          (starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • (J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal +
           w ⟨k.val + 3, by omega⟩ • ((J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal)ᴴ) := by
        intro k
        have hW : (J₀ᵀ * H k * J₀ - H k).map Complex.ofReal =
            (A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ +
            (J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal := by
          simp only [map_ofReal_sub, map_ofReal_mul, map_ofReal_transpose]; abel
        have hWH : ((J₀ᵀ * H k * J₀ - H k).map Complex.ofReal)ᴴ =
            (Bmat k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ +
            ((J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal)ᴴ := by
          rw [hW, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hWH, hW, smul_add, smul_add]; abel
      simp_rw [hsplit_k]
      rw [Finset.sum_add_distrib]
      have hZ0_map : (J₀ᵀ * Z₀ * J₀ - Z₀).map Complex.ofReal =
          (J₀.map Complex.ofReal)ᴴ * Z₀.map Complex.ofReal * J₀.map Complex.ofReal - Z₀.map Complex.ofReal := by
        rw [map_ofReal_sub, map_ofReal_mul, map_ofReal_mul, map_ofReal_transpose]
      have hE_map : ∀ k : Fin M, (J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal =
          (J₀.map Complex.ofReal)ᴴ * (H k).map Complex.ofReal * J₀.map Complex.ofReal -
            (H k).map Complex.ofReal -
            (A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ := by
        intro k
        simp only [map_ofReal_sub, map_ofReal_mul, map_ofReal_transpose]
      rw [hZ0_map]
      simp_rw [hE_map]
      have hsum_A : ∑ k : Fin M,
          ((A k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ +
           (Bmat k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ +
           Matrix.diagonal (fun i => ((dP k i + dQ k i : ℝ) : ℂ))) =
          (∑ k : Fin M, ((A k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ +
            (Bmat k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ)) +
          (∑ k : Fin M, Matrix.diagonal (fun i => ((dP k i + dQ k i : ℝ) : ℂ))) :=
        Finset.sum_add_distrib
      have hsum_B : ∑ k : Fin M,
          ((A k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ +
           (Bmat k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ +
           starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • ((A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ) +
           w ⟨k.val + 3, by omega⟩ • ((Bmat k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ)) =
          (∑ k : Fin M, ((A k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ +
            (Bmat k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ)) +
          (∑ k : Fin M, (starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • ((A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ) +
            w ⟨k.val + 3, by omega⟩ • ((Bmat k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by abel
      have hsum_C : ∑ k : Fin M,
          (Matrix.diagonal (fun i => ((dP k i + dQ k i : ℝ) : ℂ)) +
           starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) •
             ((J₀.map Complex.ofReal)ᴴ * (H k).map Complex.ofReal * J₀.map Complex.ofReal -
               (H k).map Complex.ofReal - (A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ) +
           w ⟨k.val + 3, by omega⟩ •
             ((J₀.map Complex.ofReal)ᴴ * (H k).map Complex.ofReal * J₀.map Complex.ofReal -
               (H k).map Complex.ofReal - (A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ)ᴴ) =
          (∑ k : Fin M, Matrix.diagonal (fun i => ((dP k i + dQ k i : ℝ) : ℂ))) +
          (∑ k : Fin M, (starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) •
             ((J₀.map Complex.ofReal)ᴴ * (H k).map Complex.ofReal * J₀.map Complex.ofReal -
               (H k).map Complex.ofReal - (A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ) +
           w ⟨k.val + 3, by omega⟩ •
             ((J₀.map Complex.ofReal)ᴴ * (H k).map Complex.ofReal * J₀.map Complex.ofReal -
               (H k).map Complex.ofReal - (A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ)ᴴ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by abel
      rw [hsum_A, hsum_B, hsum_C]
      abel
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hD0_herm fun v hv => ?_
    have him : (star v ⬝ᵥ D0 *ᵥ v).im = 0 := by
      have hrev : starRingEnd ℂ (star v ⬝ᵥ D0 *ᵥ v) = star v ⬝ᵥ D0 *ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
          starRingEnd_self_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji := congrFun (congrFun hD0_herm.eq i) j
        simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hji
        rw [hji]; ring
      have him2 := congrArg Complex.im hrev
      simp only [Complex.conj_im] at him2
      linarith
    have hre : 0 < (star v ⬝ᵥ D0 *ᵥ v).re := by
      rw [hD0_decomp]
      simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      have h1 : 0 < (star v ⬝ᵥ (Res.map Complex.ofReal) *ᵥ v).re :=
        (Complex.lt_def.mp (hRes_pd.dotProduct_mulVec_pos hv)).1
      have h2 : 0 ≤ (star v ⬝ᵥ (L.map Complex.ofReal * (L.map Complex.ofReal)ᴴ) *ᵥ v).re :=
        real_gram_quad_nonneg L v
      have h3 : 0 ≤ (star v ⬝ᵥ (∑ k : Fin M,
          ((A k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ +
           (Bmat k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ +
           starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • ((A k).map Complex.ofReal * ((Bmat k).map Complex.ofReal)ᴴ) +
           w ⟨k.val + 3, by omega⟩ • ((Bmat k).map Complex.ofReal * ((A k).map Complex.ofReal)ᴴ))) *ᵥ v).re := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        exact Finset.sum_nonneg fun k _ => complex_rank1_cube_nonneg (A k) (Bmat k) _ (hw _) v
      have h4 : 0 ≤ (star v ⬝ᵥ (∑ k : Fin M,
          (Matrix.diagonal (fun i => ((dP k i + dQ k i : ℝ) : ℂ)) +
           starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) • (J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal +
           w ⟨k.val + 3, by omega⟩ • ((J₀ᵀ * H k * J₀ - H k - A k * (Bmat k)ᵀ).map Complex.ofReal)ᴴ)) *ᵥ v).re := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        exact Finset.sum_nonneg fun k _ =>
          complex_error_cube_nonneg _ (dP k) (dQ k) (hE_P k) (hE_Q k) _ (hw _) v
      linarith
    rw [Complex.lt_def]
    exact ⟨hre, him.symm⟩
  intro w hw hw0 hw1 hw2
  refine ⟨mkZ w, hmkZ_herm w, hmkZ_D0_pd w hw, ?_, ?_, ?_⟩
  · let Pswap : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => if swap i = j then 1 else 0
    have hP_herm : Pswapᴴ = Pswap := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Pswap, Matrix.of_apply, RCLike.star_def]
      by_cases h : swap j = i
      · have h' : swap i = j := by rw [← h, hswap_invol]
        simp [h, h']
      · have h' : swap i ≠ j := fun h' => h (by rw [← h', hswap_invol])
        simp [h, h']
    have hP_mul_P : Pswap * Pswap = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Pswap, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (swap i)]
      · by_cases h : i = j
        · subst h; simp [hswap_invol]
        · have hne : swap (swap i) ≠ j := by rw [hswap_invol]; exact h
          simp [h, hne]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hP_conj_J : Pswap * J₀.map Complex.ofReal * Pswap = J₁.map Complex.ofReal := by
      ext i j
      simp only [Matrix.mul_apply, Pswap, Matrix.of_apply, Matrix.map_apply]
      rw [Finset.sum_eq_single (swap j)]
      · simp only [hswap_invol, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (swap i)]
        · simp [hJ_swap i j]
        · intro a _ ha; simp [Ne.symm ha]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro b _ hb
        have hne : swap b ≠ j := fun h => hb (by rw [← h, hswap_invol])
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hswap_ge3 : ∀ k : Fin M, 3 ≤ (swap ⟨k.val + 3, by omega⟩).val := by
      intro k
      by_contra hlt
      have hcases : (swap ⟨k.val + 3, by omega⟩).val = 0 ∨
          (swap ⟨k.val + 3, by omega⟩).val = 1 ∨
          (swap ⟨k.val + 3, by omega⟩).val = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have heq : swap ⟨k.val + 3, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0
        have := congrArg swap heq
        rw [hswap_invol, hswap0] at this
        have := congrArg Fin.val this; dsimp at this; omega
      · have heq : swap ⟨k.val + 3, by omega⟩ = ⟨1, by omega⟩ := Fin.ext h1
        have := congrArg swap heq
        rw [hswap_invol, hswap1] at this
        have := congrArg Fin.val this; dsimp at this; omega
      · have heq : swap ⟨k.val + 3, by omega⟩ = ⟨2, by omega⟩ := Fin.ext h2
        have := congrArg swap heq
        rw [hswap_invol, hswap2] at this
        have := congrArg Fin.val this; dsimp at this; omega
    let swapM : Fin M ≃ Fin M :=
      { toFun := fun k => ⟨(swap ⟨k.val + 3, by omega⟩).val - 3, by
          have := (swap ⟨k.val + 3, by omega⟩).isLt; have := hswap_ge3 k; omega⟩
        invFun := fun k => ⟨(swap ⟨k.val + 3, by omega⟩).val - 3, by
          have := (swap ⟨k.val + 3, by omega⟩).isLt; have := hswap_ge3 k; omega⟩
        left_inv := fun k => by
          apply Fin.ext
          have hge := hswap_ge3 k
          have hfin : (⟨(swap ⟨k.val + 3, by omega⟩).val - 3 + 3, by omega⟩ : Fin N) =
              swap ⟨k.val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp
          rw [hfin, hswap_invol]; dsimp; omega
        right_inv := fun k => by
          apply Fin.ext
          have hge := hswap_ge3 k
          have hfin : (⟨(swap ⟨k.val + 3, by omega⟩).val - 3 + 3, by omega⟩ : Fin N) =
              swap ⟨k.val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp
          rw [hfin, hswap_invol]; dsimp; omega }
    have hP_conj_Z : Pswap * mkZ (fun i => w (swap i)) * Pswap = mkZ w := by
      ext i j
      have hPentry : ∀ (X : Matrix (Fin N) (Fin N) ℂ),
          (Pswap * X * Pswap) i j = X (swap i) (swap j) := by
        intro X
        simp only [Matrix.mul_apply, Pswap, Matrix.of_apply]
        rw [Finset.sum_eq_single (swap j)]
        · simp only [hswap_invol, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (swap i)]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        · intro b _ hb
          have hne : swap b ≠ j := fun h => hb (by rw [← h, hswap_invol])
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hPentry]
      dsimp only [mkZ]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
      rw [hZ₀_swap i j]
      congr 1
      rw [← Equiv.sum_comp swapM]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hge := hswap_ge3 k
      have hidx : (⟨(swapM k).val + 3, by omega⟩ : Fin N) = swap ⟨k.val + 3, by omega⟩ :=
        Fin.ext (by dsimp [swapM]; omega)
      have hw_eq : w (swap ⟨(swapM k).val + 3, by omega⟩) = w ⟨k.val + 3, by omega⟩ := by
        rw [hidx, hswap_invol]
      have hH1 : H (swapM k) (swap i) (swap j) = H k i j := hH_swap k i j (swapM k).isLt
      have hH2 : H (swapM k) (swap j) (swap i) = H k j i := hH_swap k j i (swapM k).isLt
      rw [hw_eq, hH1, hH2]
    have hD1_eq : (J₁.map Complex.ofReal)ᴴ * mkZ w * (J₁.map Complex.ofReal) - mkZ w =
        Pswapᴴ * ((J₀.map Complex.ofReal)ᴴ * mkZ (fun i => w (swap i)) * (J₀.map Complex.ofReal) -
          mkZ (fun i => w (swap i))) * Pswap := by
      rw [hP_herm, Matrix.mul_sub, Matrix.sub_mul, hP_conj_Z]
      congr 1
      have hJ1H : (J₁.map Complex.ofReal)ᴴ = Pswap * (J₀.map Complex.ofReal)ᴴ * Pswap := by
        rw [← hP_conj_J, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, Matrix.mul_assoc]
      rw [hJ1H, ← hP_conj_Z, ← hP_conj_J]
      calc Pswap * (J₀.map Complex.ofReal)ᴴ * Pswap * (Pswap * mkZ (fun i => w (swap i)) * Pswap) *
            (Pswap * J₀.map Complex.ofReal * Pswap)
          = Pswap * (J₀.map Complex.ofReal)ᴴ * (Pswap * Pswap) * mkZ (fun i => w (swap i)) *
            (Pswap * Pswap) * J₀.map Complex.ofReal * Pswap := by simp only [Matrix.mul_assoc]
        _ = Pswap * ((J₀.map Complex.ofReal)ᴴ * mkZ (fun i => w (swap i)) * J₀.map Complex.ofReal) * Pswap := by
            rw [hP_mul_P]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hD1_eq]
    exact posSemidef_conjTranspose_mul_mul (hmkZ_D0_pd (fun i => w (swap i)) (fun i => hw (swap i))).posSemidef
  · dsimp only [mkZ]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
    rw [hZ₀_00]
    have hzero : ∀ k : Fin M,
        starRingEnd ℂ (w ⟨k.val + 3, by omega⟩) * (H k ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) +
        w ⟨k.val + 3, by omega⟩ * (H k ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) = 0 := fun k => by
      rw [hH_row0 k ⟨0, by omega⟩]; simp
    simp [hzero]
  · intro i hi
    dsimp only [mkZ]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
    have hrow0 : ∀ k : Fin M, H k ⟨0, by omega⟩ i = 0 := fun k => hH_row0 k i
    simp only [hrow0, Complex.ofReal_zero, mul_zero, zero_add]
    by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1
      have hsum0 : ∑ k : Fin M, w ⟨k.val + 3, by omega⟩ * (H k ⟨1, by omega⟩ ⟨0, by omega⟩ : ℂ) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hH_col0]; simp
      rw [hsum0, add_zero, hZ₀_01, hw1, mul_one, hmons1]
      simp
    · by_cases hi2 : i = ⟨2, by omega⟩
      · subst hi2
        have hsum0 : ∑ k : Fin M, w ⟨k.val + 3, by omega⟩ * (H k ⟨2, by omega⟩ ⟨0, by omega⟩ : ℂ) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hH_col0]; simp
        rw [hsum0, add_zero, hZ₀_02, hw2, mul_one, hmons2]
        simp
      · have hge3 : 3 ≤ i.val := by
          have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          have h2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
          omega
        rw [hZ₀_0ge3 i hge3, Complex.ofReal_zero, zero_add]
        let ki : Fin M := ⟨i.val - 3, by omega⟩
        rw [Finset.sum_eq_single ki]
        · have hidx : (⟨ki.val + 3, by omega⟩ : Fin N) = i := Fin.ext (by dsimp [ki]; omega)
          rw [hidx, hH_col0]
          have heq : i.val = ki.val + 3 := by dsimp [ki]; omega
          simp [heq, mul_comm]
        · intro k _ hk
          have hne : i.val ≠ k.val + 3 := by
            intro h; apply hk; apply Fin.ext; dsimp [ki]; omega
          rw [hH_col0]; simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

end Optim.BohrRadius
