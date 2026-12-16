module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
import BidiscBohr.Cert.AssemblyCheck

@[expose] public section

namespace Optim.BohrRadius

noncomputable def rootOfUnity (Q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))

lemma norm_rootOfUnity (Q : ℕ) : ‖rootOfUnity Q‖ = 1 := by
  unfold rootOfUnity
  have hre : (2 * Real.pi * Complex.I / (Q : ℂ)).re = 0 := by
    by_cases hQ : Q = 0
    · simp [hQ]
    · have h : (2 * Real.pi * Complex.I / (Q : ℂ)) = ((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h]
      simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma norm_rootOfUnity_zpow (Q : ℕ) (m : ℤ) : ‖(rootOfUnity Q) ^ m‖ = 1 := by
  rw [norm_zpow, norm_rootOfUnity, one_zpow]

lemma rootOfUnity_pow_eq_one_iff {Q : ℕ} (hQ : 0 < Q) (m : ℤ) :
    (rootOfUnity Q) ^ m = 1 ↔ (Q : ℤ) ∣ m := by
  unfold rootOfUnity
  rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (m : ℂ) * (2 * Real.pi * Complex.I) = (k : ℂ) * (Q : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmul := congrArg (· * (Q : ℂ)) hk
      have hL : (m : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ)) * (Q : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hQne]
      rw [hL] at hmul
      linear_combination hmul
    have h2 : (m : ℂ) = (k : ℂ) * (Q : ℂ) := mul_right_cancel₀ h2pi h1
    have h3 : (m : ℂ) = ((Q * k : ℤ) : ℂ) := by
      push_cast
      ring_nf at h2 ⊢
      exact h2
    have hm : m = (Q : ℤ) * k := Int.cast_injective h3
    exact ⟨k, hm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    push_cast
    field_simp [hQne]

lemma sum_rootOfUnity_zpow {Q : ℕ} (hQ : 0 < Q) (m : ℤ) :
    ∑ j ∈ Finset.range Q, ((rootOfUnity Q) ^ m) ^ j =
      if (Q : ℤ) ∣ m then (Q : ℂ) else 0 := by
  by_cases hdiv : (Q : ℤ) ∣ m
  · simp only [hdiv, ↓reduceIte]
    have h1 : (rootOfUnity Q) ^ m = 1 := (rootOfUnity_pow_eq_one_iff hQ m).mpr hdiv
    simp [h1]
  · simp only [hdiv, ↓reduceIte]
    have hne : (rootOfUnity Q) ^ m ≠ 1 := mt (rootOfUnity_pow_eq_one_iff hQ m).mp hdiv
    have hgeom := geom_sum_eq hne Q
    rw [hgeom]
    have hpow : ((rootOfUnity Q) ^ m) ^ Q = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      exact (rootOfUnity_pow_eq_one_iff hQ (m * Q)).mpr (dvd_mul_left (Q : ℤ) m)
    simp [hpow]

lemma conj_rootOfUnity_pow (Q k : ℕ) :
    starRingEnd ℂ ((rootOfUnity Q) ^ k) = (rootOfUnity Q) ^ (-(k : ℤ)) := by
  have h1 : (rootOfUnity Q) ^ k * starRingEnd ℂ ((rootOfUnity Q) ^ k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_rootOfUnity, one_pow]
    norm_num
  have hne : (rootOfUnity Q) ^ k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : (rootOfUnity Q) ^ k * (rootOfUnity Q) ^ (-(k : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by
      intro h0
      have := norm_rootOfUnity Q
      rw [h0, norm_zero] at this
      norm_num at this), add_neg_cancel, zpow_zero]
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

theorem discrete_parseval_fin {n : ℕ} (hn : 0 < n) (b : ℕ → ℂ) :
    ∑ j ∈ Finset.range n, ‖b j‖ ^ 2 =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
        ‖∑ j ∈ Finset.range n, b j * (rootOfUnity n) ^ (k * j)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC : ((∑ k ∈ Finset.range n,
      ‖∑ j ∈ Finset.range n, b j * (rootOfUnity n) ^ (k * j)‖ ^ 2 : ℝ) : ℂ) =
      ((n : ℝ) * ∑ j ∈ Finset.range n, ‖b j‖ ^ 2 : ℝ) := by
    push_cast
    have hnormSq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    simp_rw [hnormSq]
    trans ∑ j₁ ∈ Finset.range n, ∑ j₂ ∈ Finset.range n,
        b j₁ * starRingEnd ℂ (b j₂) *
          ∑ k ∈ Finset.range n, ((rootOfUnity n) ^ ((j₁ : ℤ) - (j₂ : ℤ))) ^ k
    · simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conj_rootOfUnity_pow]
      have hne : rootOfUnity n ≠ 0 := by
        intro h0
        have := norm_rootOfUnity n
        rw [h0, norm_zero] at this
        norm_num at this
      have hpow : (rootOfUnity n) ^ (k * j₁) * (rootOfUnity n) ^ (-( (k * j₂ : ℕ) : ℤ)) =
          ((rootOfUnity n) ^ ((j₁ : ℤ) - (j₂ : ℤ))) ^ k := by
        rw [← zpow_natCast (rootOfUnity n) (k * j₁), ← zpow_add₀ hne,
            ← zpow_natCast ((rootOfUnity n) ^ ((j₁ : ℤ) - (j₂ : ℤ))) k, ← zpow_mul]
        congr 1
        push_cast
        ring
      calc
        b j₁ * (rootOfUnity n) ^ (k * j₁) * (starRingEnd ℂ (b j₂) * (rootOfUnity n) ^ (-( (k * j₂ : ℕ) : ℤ)))
            = b j₁ * starRingEnd ℂ (b j₂) *
                ((rootOfUnity n) ^ (k * j₁) * (rootOfUnity n) ^ (-( (k * j₂ : ℕ) : ℤ))) := by ring
        _ = b j₁ * starRingEnd ℂ (b j₂) * ((rootOfUnity n) ^ ((j₁ : ℤ) - (j₂ : ℤ))) ^ k := by rw [hpow]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
      have hj₁_lt : j₁ < n := Finset.mem_range.mp hj₁
      have hinner : ∑ j₂ ∈ Finset.range n,
          b j₁ * starRingEnd ℂ (b j₂) *
            ∑ k ∈ Finset.range n, ((rootOfUnity n) ^ ((j₁ : ℤ) - (j₂ : ℤ))) ^ k =
          (n : ℂ) * (b j₁ * starRingEnd ℂ (b j₁)) := by
        rw [Finset.sum_eq_single j₁]
        · rw [sum_rootOfUnity_zpow hn]
          simp
          ring
        · intro j₂ hj₂ hne
          have hj₂_lt : j₂ < n := Finset.mem_range.mp hj₂
          rw [sum_rootOfUnity_zpow hn]
          have hndiv : ¬ ((n : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ)) := by
            rintro ⟨q, hq⟩
            have hq0 : q = 0 := by
              by_contra hqne
              rcases lt_or_gt_of_ne hqne with hlt | hgt
              · have : (n : ℤ) * q ≤ -(n : ℤ) := by nlinarith
                omega
              · have : (n : ℤ) ≤ (n : ℤ) * q := by nlinarith
                omega
            subst hq0
            have : j₁ = j₂ := by omega
            exact hne this.symm
          simp [hndiv]
        · intro hnot
          exact False.elim (hnot hj₁)
      exact hinner
  have hR : ∑ k ∈ Finset.range n,
      ‖∑ j ∈ Finset.range n, b j * (rootOfUnity n) ^ (k * j)‖ ^ 2 =
      (n : ℝ) * ∑ j ∈ Finset.range n, ‖b j‖ ^ 2 :=
    Complex.ofReal_injective hC
  rw [hR]
  field_simp [hn_pos.ne']

theorem newman_l1_le_two_sqrt {n : ℕ} (hn : 0 < n) (a : ℕ → ℂ)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j ∈ Finset.range (n + 1), a j * z ^ j‖ ≤ 2) :
    ∑ j ∈ Finset.range (n + 1), ‖a j‖ ≤ 2 * Real.sqrt n := by
  have hphase : ∃ v : ℂ, ‖v‖ = 1 ∧ ‖a 0 + a n * v ^ n‖ = ‖a 0‖ + ‖a n‖ := by
    by_cases h0 : a 0 = 0
    · refine ⟨1, by simp, ?_⟩
      simp [h0]
    · by_cases han : a n = 0
      · refine ⟨1, by simp, ?_⟩
        simp [han]
      · let θ : ℝ := Complex.arg (a 0) - Complex.arg (a n)
        let v : ℂ := Complex.exp ((θ / (n : ℝ) : ℝ) * Complex.I)
        refine ⟨v, ?_, ?_⟩
        · have hre : (((θ / (n : ℝ) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero]
        · have hvn : v ^ n = Complex.exp ((θ : ℂ) * Complex.I) := by
            dsimp [v]
            rw [← Complex.exp_nat_mul]
            congr 1
            have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            push_cast
            field_simp [hn_ne]
          have ha0 : a 0 = (‖a 0‖ : ℂ) * Complex.exp ((Complex.arg (a 0) : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I (a 0)).symm
          have han' : a n = (‖a n‖ : ℂ) * Complex.exp ((Complex.arg (a n) : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I (a n)).symm
          have hsum : a 0 + a n * v ^ n =
              (((‖a 0‖ + ‖a n‖ : ℝ) : ℂ)) * Complex.exp ((Complex.arg (a 0) : ℂ) * Complex.I) := by
            have hexp : Complex.exp ((Complex.arg (a n) : ℂ) * Complex.I) *
                Complex.exp ((θ : ℂ) * Complex.I) =
                Complex.exp ((Complex.arg (a 0) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 1
              dsimp [θ]
              push_cast
              ring
            calc
              a 0 + a n * v ^ n
                  = (‖a 0‖ : ℂ) * Complex.exp ((Complex.arg (a 0) : ℂ) * Complex.I) +
                      (‖a n‖ : ℂ) * Complex.exp ((Complex.arg (a n) : ℂ) * Complex.I) *
                        Complex.exp ((θ : ℂ) * Complex.I) := by rw [← ha0, ← han', hvn]
              _ = (‖a 0‖ : ℂ) * Complex.exp ((Complex.arg (a 0) : ℂ) * Complex.I) +
                      (‖a n‖ : ℂ) * (Complex.exp ((Complex.arg (a n) : ℂ) * Complex.I) *
                        Complex.exp ((θ : ℂ) * Complex.I)) := by ring
              _ = (‖a 0‖ : ℂ) * Complex.exp ((Complex.arg (a 0) : ℂ) * Complex.I) +
                    (‖a n‖ : ℂ) * Complex.exp ((Complex.arg (a 0) : ℂ) * Complex.I) := by rw [hexp]
              _ = (((‖a 0‖ + ‖a n‖ : ℝ) : ℂ)) *
                    Complex.exp ((Complex.arg (a 0) : ℂ) * Complex.I) := by push_cast; ring
          rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              Complex.norm_exp_ofReal_mul_I, mul_one]
  rcases hphase with ⟨v, hv_norm, halign⟩
  let b : ℕ → ℂ := fun j => if j = 0 then a 0 + a n * v ^ n else a j * v ^ j
  have hsum_eq : ∑ j ∈ Finset.range (n + 1), ‖a j‖ = ∑ j ∈ Finset.range n, ‖b j‖ := by
    cases n with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ j ∈ Finset.range m, ‖a (j + 1)‖ = ∑ j ∈ Finset.range m, ‖b (j + 1)‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [b, norm_pow, hv_norm]
      have hb0 : ‖b 0‖ = ‖a 0‖ + ‖a (m + 1)‖ := by simp [b, halign]
      rw [hb0, htail]
      ring
  have hpoly_eq : ∀ k ∈ Finset.range n,
      ∑ j ∈ Finset.range n, b j * (rootOfUnity n) ^ (k * j) =
        ∑ j ∈ Finset.range (n + 1), a j * (v * (rootOfUnity n) ^ k) ^ j := by
    intro k _
    have hwn : ((rootOfUnity n) ^ k) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      have h1 : (rootOfUnity n) ^ n = 1 := by
        rw [← zpow_natCast (rootOfUnity n) n]
        exact (rootOfUnity_pow_eq_one_iff hn (n : ℤ)).mpr dvd_rfl
      rw [h1, one_pow]
    cases n with
    | zero => omega
    | succ m =>
      conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [b, ↓reduceIte, Nat.succ_ne_zero, mul_zero, pow_zero, mul_one, mul_pow]
      have hterm : ∑ x ∈ Finset.range m, a (x + 1) * v ^ (x + 1) * rootOfUnity (m + 1) ^ (k * (x + 1)) =
          ∑ x ∈ Finset.range m, a (x + 1) * (v ^ (x + 1) * (rootOfUnity (m + 1) ^ k) ^ (x + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← pow_mul]
        ring
      rw [hterm, hwn, mul_one]
      ring
  have hl2 : ∑ j ∈ Finset.range n, ‖b j‖ ^ 2 ≤ 4 := by
    rw [discrete_parseval_fin hn b]
    have hle : ∑ k ∈ Finset.range n, ‖∑ j ∈ Finset.range n, b j * (rootOfUnity n) ^ (k * j)‖ ^ 2 ≤
        ∑ k ∈ Finset.range n, (4 : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [hpoly_eq k hk]
      have hzn : ‖v * (rootOfUnity n) ^ k‖ = 1 := by
        rw [norm_mul, hv_norm, norm_pow, norm_rootOfUnity, one_pow, mul_one]
      have hbd := hbound (v * (rootOfUnity n) ^ k) hzn
      nlinarith [norm_nonneg (∑ j ∈ Finset.range (n + 1), a j * (v * (rootOfUnity n) ^ k) ^ j)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [one_div, inv_mul_le_iff₀ hn_pos]
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ)) (fun j => ‖b j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ j ∈ Finset.range n, ‖b j‖) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    nlinarith
  rw [hsum_eq]
  nlinarith [Real.sqrt_nonneg (n : ℝ), Finset.sum_nonneg (s := Finset.range n) (fun j _ => norm_nonneg (b j))]

end Optim.BohrRadius
