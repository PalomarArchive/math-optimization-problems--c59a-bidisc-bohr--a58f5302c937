module

public import BidiscBohr.AndoInequality
public import BidiscBohr.SliceCaratheodory

@[expose] public section

namespace Optim.BohrRadius

open scoped Matrix ComplexOrder

lemma posSemidef_conjTranspose_mul_mul {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) :
    (Bᴴ * A * B).PosSemidef := by
  exact hA.conjTranspose_mul_mul_same B

lemma posDef_neg_of_shift_posDef {N K : ℕ}
    (J Z : Matrix (Fin N) (Fin N) ℂ)
    (_hZ : Z.IsHermitian)
    (hnil : J ^ (K + 1) = 0)
    (hD : (Jᴴ * Z * J - Z).PosDef) :
    (-Z).PosDef := by
  let P : Matrix (Fin N) (Fin N) ℂ := -Z
  let D : Matrix (Fin N) (Fin N) ℂ := Jᴴ * Z * J - Z
  have hDP : D = P - Jᴴ * P * J := by
    dsimp [D, P]
    simp [sub_eq_add_neg, add_comm]
  have htele : P = ∑ k ∈ Finset.range (K + 1), (J ^ k)ᴴ * D * (J ^ k) := by
    have hstep : ∀ k : ℕ, (J ^ k)ᴴ * D * (J ^ k) =
        (J ^ k)ᴴ * P * (J ^ k) - (J ^ (k + 1))ᴴ * P * (J ^ (k + 1)) := by
      intro k
      rw [hDP, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      calc (J ^ k)ᴴ * (Jᴴ * P * J) * J ^ k
          = (J * J ^ k)ᴴ * P * (J * J ^ k) := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (J ^ (k + 1))ᴴ * P * J ^ (k + 1) := by rw [← pow_succ']
    simp_rw [hstep]
    have hsum := Finset.sum_range_sub' (fun k => (J ^ k)ᴴ * P * (J ^ k)) (K + 1)
    rw [hsum, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hnil,
        Matrix.mul_zero, sub_zero]
  change P.PosDef
  rw [htele, Finset.sum_range_succ']
  simp only [pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hrest_gen : ∀ M : ℕ, (∑ k ∈ Finset.range M, (J ^ (k + 1))ᴴ * D * (J ^ (k + 1))).PosSemidef := by
    intro M
    induction M with
    | zero => simpa using Matrix.PosSemidef.zero
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (posSemidef_conjTranspose_mul_mul hD.posSemidef)
  have hrest := hrest_gen K
  rw [add_comm]
  exact hD.add_posSemidef hrest

lemma posDef_sqrt_inv {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.PosDef) :
    let S := psdSqrt hP.posSemidef
    S.IsHermitian ∧ IsUnit S.det ∧ S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 ∧ (S⁻¹)ᴴ = S⁻¹ := by
  intro S
  have hSherm : S.IsHermitian := psdSqrt_isHermitian hP.posSemidef
  have hSS : S * S = P := psdSqrt_mul_self hP.posSemidef
  have hPunit : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨x, hx, hPx⟩
    have hpos := hP.dotProduct_mulVec_pos hx
    rw [hPx, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  have hSdet : S.det * S.det = P.det := by rw [← Matrix.det_mul, hSS]
  have hSunit : IsUnit S.det := by
    rw [isUnit_iff_ne_zero] at hPunit ⊢
    intro h0
    rw [h0, mul_zero] at hSdet
    exact hPunit hSdet.symm
  have hmulR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  have hmulL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hinv_herm : (S⁻¹)ᴴ = S⁻¹ := by
    have h1 : S * (S⁻¹)ᴴ = 1 := by
      calc S * (S⁻¹)ᴴ = Sᴴ * (S⁻¹)ᴴ := by rw [hSherm.eq]
        _ = (S⁻¹ * S)ᴴ := (Matrix.conjTranspose_mul S⁻¹ S).symm
        _ = (1 : Matrix (Fin N) (Fin N) ℂ)ᴴ := by rw [hmulL]
        _ = 1 := Matrix.conjTranspose_one
    calc (S⁻¹)ᴴ = (S⁻¹ * S) * (S⁻¹)ᴴ := by rw [hmulL, Matrix.one_mul]
      _ = S⁻¹ * (S * (S⁻¹)ᴴ) := Matrix.mul_assoc _ _ _
      _ = S⁻¹ := by rw [h1, Matrix.mul_one]
  exact ⟨hSherm, hSunit, hmulR, hmulL, hinv_herm⟩

lemma matrix_pow_conj {N : ℕ} (S Sinv J : Matrix (Fin N) (Fin N) ℂ) (hLR : Sinv * S = 1)
    (hRL : S * Sinv = 1) (k : ℕ) :
    (S * J * Sinv) ^ k = S * (J ^ k) * Sinv := by
  induction k with
  | zero => simp [hRL]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc S * J ^ k * Sinv * (S * J * Sinv)
        = S * J ^ k * (Sinv * S) * J * Sinv := by simp only [Matrix.mul_assoc]
      _ = S * (J ^ k * J) * Sinv := by rw [hLR]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem quadratic_duality_from_dual_Z {N K : ℕ}
    (J₀ J₁ Z : Matrix (Fin N) (Fin N) ℂ)
    (hZ : Z.IsHermitian)
    (hJcomm : J₀ * J₁ = J₁ * J₀)
    (hnil0 : J₀ ^ (K + 1) = 0)
    (hdeg : ∀ a b : ℕ, K < a + b → J₀ ^ a * J₁ ^ b = 0)
    (hD0 : (J₀ᴴ * Z * J₀ - Z).PosDef)
    (hD1 : (J₁ᴴ * Z * J₁ - Z).PosSemidef)
    (D : ℕ) (hKD : K ≤ D) (c : ℕ → ℕ → ℂ)
    (hpos : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      0 ≤ (∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1), c a b * z ^ a * w ^ b).re)
    (e₀ : Vec N) :
    0 ≤ (∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1),
      c a b * vecInner e₀ (((-Z) * (J₀ ^ a * J₁ ^ b)) *ᵥ e₀)).re := by
  have hP : (-Z).PosDef := posDef_neg_of_shift_posDef J₀ Z hZ hnil0 hD0
  let S := psdSqrt hP.posSemidef
  let Sinv := S⁻¹
  rcases posDef_sqrt_inv hP with ⟨hSherm, _, hRL, hLR, hinv_herm⟩
  let T₀ : Matrix (Fin N) (Fin N) ℂ := S * J₀ * Sinv
  let T₁ : Matrix (Fin N) (Fin N) ℂ := S * J₁ * Sinv
  have hTcomm : T₀ * T₁ = T₁ * T₀ := by
    dsimp [T₀, T₁]
    calc S * J₀ * Sinv * (S * J₁ * Sinv)
        = S * J₀ * (Sinv * S) * J₁ * Sinv := by simp only [Matrix.mul_assoc]
      _ = S * (J₀ * J₁) * Sinv := by rw [hLR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = S * (J₁ * J₀) * Sinv := by rw [hJcomm]
      _ = S * J₁ * (Sinv * S) * J₀ * Sinv := by rw [hLR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = S * J₁ * Sinv * (S * J₀ * Sinv) := by simp only [Matrix.mul_assoc]
  have hSS : S * S = -Z := psdSqrt_mul_self hP.posSemidef
  have hcon : ∀ (J : Matrix (Fin N) (Fin N) ℂ),
      (Jᴴ * Z * J - Z).PosSemidef → (1 - (S * J * Sinv)ᴴ * (S * J * Sinv)).PosSemidef := by
    intro J hDJ
    have heq : 1 - (S * J * Sinv)ᴴ * (S * J * Sinv) = Sinvᴴ * (Jᴴ * Z * J - Z) * Sinv := by
      have h1 : (S * J * Sinv)ᴴ * (S * J * Sinv) = Sinvᴴ * (Jᴴ * (-Z) * J) * Sinv := by
        calc (S * J * Sinv)ᴴ * (S * J * Sinv)
            = Sinvᴴ * (Jᴴ * (Sᴴ * (S * (J * Sinv)))) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Sinvᴴ * (Jᴴ * ((S * S) * (J * Sinv))) := by
              rw [show Sᴴ = S from hSherm.eq]; simp only [Matrix.mul_assoc]
          _ = Sinvᴴ * (Jᴴ * (-Z) * J) * Sinv := by
              rw [hSS]; simp only [Matrix.mul_assoc]
      have h2 : Sinvᴴ * (-Z) * Sinv = 1 := by
        have hstep1 : Sinvᴴ * (-Z) * Sinv = S⁻¹ * (S * S) * S⁻¹ := by
          dsimp only [Sinv]
          rw [hinv_herm]
          congr 2
          exact hSS.symm
        rw [hstep1]
        calc S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hLR, hRL, Matrix.mul_one]
      rw [h1, Matrix.mul_sub, Matrix.sub_mul]
      have h3 : Sinvᴴ * (Jᴴ * Z * J) * Sinv = -(Sinvᴴ * (Jᴴ * (-Z) * J) * Sinv) := by
        simp
      have h4 : Sinvᴴ * Z * Sinv = -(Sinvᴴ * (-Z) * Sinv) := by
        simp
      rw [h3, h4, h2]
      abel
    rw [heq]
    exact posSemidef_conjTranspose_mul_mul hDJ
  have hT0 : (1 - T₀ᴴ * T₀).PosSemidef := hcon J₀ hD0.posSemidef
  have hT1 : (1 - T₁ᴴ * T₁).PosSemidef := hcon J₁ hD1
  have hmain := ando_poly_re_nonneg T₀ T₁ hTcomm hT0 hT1 D c hpos (S *ᵥ e₀)
  have hterm : ∀ a b : ℕ,
      vecInner (S *ᵥ e₀) ((T₀ ^ a * T₁ ^ b) *ᵥ (S *ᵥ e₀)) =
        vecInner e₀ (((-Z) * (J₀ ^ a * J₁ ^ b)) *ᵥ e₀) := by
    intro a b
    rw [matrix_pow_conj S Sinv J₀ hLR hRL a, matrix_pow_conj S Sinv J₁ hLR hRL b]
    have hprod : S * J₀ ^ a * Sinv * (S * J₁ ^ b * Sinv) = S * (J₀ ^ a * J₁ ^ b) * Sinv := by
      calc S * J₀ ^ a * Sinv * (S * J₁ ^ b * Sinv)
          = S * J₀ ^ a * (Sinv * S) * J₁ ^ b * Sinv := by simp only [Matrix.mul_assoc]
        _ = S * (J₀ ^ a * J₁ ^ b) * Sinv := by rw [hLR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hprod, vecInner_mulVec_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hSherm.eq]
    have hmat : S * (S * (J₀ ^ a * J₁ ^ b) * Sinv) * S = (-Z) * (J₀ ^ a * J₁ ^ b) := by
      calc S * (S * (J₀ ^ a * J₁ ^ b) * Sinv) * S
          = (S * S) * (J₀ ^ a * J₁ ^ b) * (Sinv * S) := by simp only [Matrix.mul_assoc]
        _ = (-Z) * (J₀ ^ a * J₁ ^ b) := by rw [hSS, hLR, Matrix.mul_one]
    rw [hmat]
  simp_rw [hterm] at hmain
  have htrunc : ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1),
      c a b * vecInner e₀ (((-Z) * (J₀ ^ a * J₁ ^ b)) *ᵥ e₀) =
      ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1),
        c a b * vecInner e₀ (((-Z) * (J₀ ^ a * J₁ ^ b)) *ᵥ e₀) := by
    refine (Finset.sum_congr rfl fun a _ => ?_).trans
      (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKD)) ?_)
    · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKD)) ?_
      intro b _ hnot
      have hb : K < b := by rw [Finset.mem_range] at hnot; omega
      rw [hdeg a b (by omega), Matrix.mul_zero, Matrix.zero_mulVec]
      simp [vecInner]
    · intro a _ hnot
      have ha : K < a := by rw [Finset.mem_range] at hnot; omega
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hdeg a b (by omega), Matrix.mul_zero, Matrix.zero_mulVec]
      simp [vecInner]
  rwa [← htrunc] at hmain

end Optim.BohrRadius
