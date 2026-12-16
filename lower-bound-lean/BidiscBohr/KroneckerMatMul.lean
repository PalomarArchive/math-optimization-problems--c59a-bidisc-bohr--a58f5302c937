module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import BidiscBohr.NewmanTailCert

@[expose] public section

namespace Optim.BohrRadius

def polyPackFwd (W R : ℕ) (u : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range R, u t * W ^ t

def polyPackRev (W R : ℕ) (v : ℕ → ℕ) : ℕ :=
  ∑ s ∈ Finset.range R, v s * W ^ (R - 1 - s)

lemma sum_lt_pow_of_lt {W : ℕ} (hW : 1 ≤ W) (K : ℕ) (c : ℕ → ℕ)
    (hc : ∀ d < K, c d < W) :
    ∑ d ∈ Finset.range K, c d * W ^ d < W ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun d hd => hc d (Nat.lt_succ_of_lt hd))
    have h2 : c k ≤ W - 1 := Nat.le_pred_of_lt (hc k (Nat.lt_succ_self k))
    have h3 : c k * W ^ k ≤ (W - 1) * W ^ k := Nat.mul_le_mul_right _ h2
    have h4 : W ^ k + (W - 1) * W ^ k = W ^ k * W := by
      calc W ^ k + (W - 1) * W ^ k = (1 + (W - 1)) * W ^ k := by ring
        _ = W * W ^ k := by rw [Nat.add_sub_of_le hW]
        _ = W ^ k * W := Nat.mul_comm _ _
    omega

lemma kronecker_dot_eq {W R M : ℕ} (hR : 1 ≤ R) (hW : R * M * M < W)
    (u v : ℕ → ℕ) (hu : ∀ t < R, u t < M) (hv : ∀ s < R, v s < M) :
    ((polyPackFwd W R u * polyPackRev W R v) / W ^ (R - 1)) % W =
      ∑ t ∈ Finset.range R, u t * v t := by
  have hW_pos : 0 < W := by omega
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    have := hu 0 (by omega)
    omega
  have hprod : polyPackFwd W R u * polyPackRev W R v =
      ∑ d ∈ Finset.range (2 * R - 1),
        (∑ t ∈ Finset.range R, if t ≤ d ∧ d < t + R then u t * v (t + R - 1 - d) else 0) * W ^ d := by
    unfold polyPackFwd polyPackRev
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hstep : ∀ t ∈ Finset.range R,
        ∑ s ∈ Finset.range R, u t * W ^ t * (v s * W ^ (R - 1 - s)) =
        ∑ d ∈ Finset.range (2 * R - 1),
          (if t ≤ d ∧ d < t + R then u t * v (t + R - 1 - d) else 0) * W ^ d := by
      intro t ht
      have htR : t < R := Finset.mem_range.mp ht
      have hrew : ∀ s ∈ Finset.range R,
          u t * W ^ t * (v s * W ^ (R - 1 - s)) = u t * v s * W ^ (t + (R - 1 - s)) := by
        intro s _
        rw [pow_add]; ring
      rw [Finset.sum_congr rfl hrew]
      symm
      have hite : ∀ d : ℕ, (if t ≤ d ∧ d < t + R then u t * v (t + R - 1 - d) else 0) * W ^ d =
          if t ≤ d ∧ d < t + R then u t * v (t + R - 1 - d) * W ^ d else 0 := fun d => by
        split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => t + R - 1 - d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
        omega
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hd₁ hd₂
        omega
      · intro s hs
        have hsR : s < R := Finset.mem_range.mp hs
        refine ⟨t + (R - 1 - s), ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_range] at hd
        have hexp : t + (R - 1 - (t + R - 1 - d)) = d := by omega
        rw [hexp]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
  let coeff : ℕ → ℕ := fun d =>
    ∑ t ∈ Finset.range R, if t ≤ d ∧ d < t + R then u t * v (t + R - 1 - d) else 0
  have hcoeff_lt : ∀ d, coeff d < W := by
    intro d
    have hle : coeff d ≤ ∑ _t ∈ Finset.range R, M * M := by
      refine Finset.sum_le_sum fun t ht => ?_
      have htR : t < R := Finset.mem_range.mp ht
      split_ifs with hcond
      · have h1 : u t ≤ M := le_of_lt (hu t htR)
        have h2 : v (t + R - 1 - d) ≤ M := le_of_lt (hv _ (by omega))
        exact Nat.mul_le_mul h1 h2
      · exact Nat.zero_le _
    simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul] at hle
    have hmul : R * (M * M) = R * M * M := by ring
    omega
  have hcoeff_mid : coeff (R - 1) = ∑ t ∈ Finset.range R, u t * v t := by
    dsimp only [coeff]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htR : t < R := Finset.mem_range.mp ht
    have hcond : t ≤ R - 1 ∧ R - 1 < t + R := by omega
    have hsub : t + R - 1 - (R - 1) = t := by omega
    simp [hcond, hsub]
  have hsplit : ∑ d ∈ Finset.range (2 * R - 1), coeff d * W ^ d =
      (∑ d ∈ Finset.range (R - 1), coeff d * W ^ d) +
      coeff (R - 1) * W ^ (R - 1) +
      (∑ k ∈ Finset.range (R - 1), coeff (R + k) * W ^ k) * W ^ R := by
    have hlen : 2 * R - 1 = (R - 1) + 1 + (R - 1) := by omega
    rw [hlen, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hidx : R - 1 + 1 + k = R + k := by omega
    have hexp : W ^ (R + k) = W ^ k * W ^ R := by rw [← pow_add, add_comm]
    rw [hidx, hexp]; ring
  rw [hprod]
  change ((∑ d ∈ Finset.range (2 * R - 1), coeff d * W ^ d) / W ^ (R - 1)) % W = _
  rw [hsplit]
  have hL_lt : ∑ d ∈ Finset.range (R - 1), coeff d * W ^ d < W ^ (R - 1) :=
    sum_lt_pow_of_lt hW_pos (R - 1) coeff (fun d _ => hcoeff_lt d)
  have hWR : W ^ R = W * W ^ (R - 1) := by
    conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ']
  have hcomb : (∑ d ∈ Finset.range (R - 1), coeff d * W ^ d) +
      coeff (R - 1) * W ^ (R - 1) +
      (∑ k ∈ Finset.range (R - 1), coeff (R + k) * W ^ k) * W ^ R =
      (∑ d ∈ Finset.range (R - 1), coeff d * W ^ d) +
      (coeff (R - 1) + (∑ k ∈ Finset.range (R - 1), coeff (R + k) * W ^ k) * W) * W ^ (R - 1) := by
    rw [hWR]; ring
  rw [hcomb, Nat.add_mul_div_right _ _ (Nat.pow_pos hW_pos), Nat.div_eq_of_lt hL_lt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hcoeff_lt (R - 1)), hcoeff_mid]

lemma base_W_unique {W : ℕ} (hW : 1 ≤ W) (L : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ d < L, a d < W) (hb : ∀ d < L, b d < W)
    (heq : ∑ d ∈ Finset.range L, a d * W ^ d = ∑ d ∈ Finset.range L, b d * W ^ d) :
    ∀ d < L, a d = b d := by
  induction L with
  | zero => intro d hd; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have hA_lt : ∑ d ∈ Finset.range k, a d * W ^ d < W ^ k :=
      sum_lt_pow_of_lt hW k a (fun d hd => ha d (Nat.lt_succ_of_lt hd))
    have hB_lt : ∑ d ∈ Finset.range k, b d * W ^ d < W ^ k :=
      sum_lt_pow_of_lt hW k b (fun d hd => hb d (Nat.lt_succ_of_lt hd))
    have hWk_pos : 0 < W ^ k := Nat.pow_pos hW
    have htop : a k = b k := by
      have hdiv := congrArg (· / W ^ k) heq
      rw [Nat.add_mul_div_right _ _ hWk_pos, Nat.add_mul_div_right _ _ hWk_pos,
          Nat.div_eq_of_lt hA_lt, Nat.div_eq_of_lt hB_lt, zero_add, zero_add] at hdiv
      exact hdiv
    have hlow : ∑ d ∈ Finset.range k, a d * W ^ d = ∑ d ∈ Finset.range k, b d * W ^ d := by
      rw [htop] at heq
      omega
    intro d hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact ih (fun x hx => ha x (Nat.lt_succ_of_lt hx))
        (fun x hx => hb x (Nat.lt_succ_of_lt hx)) hlow d hlt
    · exact htop

lemma outer_product_pack_eq {W N R K : ℕ} (hW : 1 ≤ W)
    (A B C : ℕ → ℕ → ℕ)
    (hAB_lt : ∀ i < N, ∀ j < K, (∑ t ∈ Finset.range R, A i t * B j t) < W)
    (hC_lt : ∀ i < N, ∀ j < K, C i j < W)
    (heq : ∑ t ∈ Finset.range R,
        (∑ i ∈ Finset.range N, A i t * W ^ i) * (∑ j ∈ Finset.range K, B j t * (W ^ N) ^ j) =
      ∑ j ∈ Finset.range K, (∑ i ∈ Finset.range N, C i j * W ^ i) * (W ^ N) ^ j) :
    ∀ i < N, ∀ j < K, ∑ t ∈ Finset.range R, A i t * B j t = C i j := by
  have h2d : ∀ (F : ℕ → ℕ → ℕ),
      ∑ j ∈ Finset.range K, (∑ i ∈ Finset.range N, F i j * W ^ i) * (W ^ N) ^ j =
      ∑ d ∈ Finset.range (N * K), F (d % N) (d / N) * W ^ d := by
    intro F
    by_cases hN0 : N = 0
    · subst hN0; simp
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
    simp_rw [Finset.sum_mul, ← pow_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => N * p.1 + p.2) ?_ ?_ ?_ ?_
    · intro ⟨j, i⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      nlinarith
    · intro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ h
      simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
      have hdiv : (N * j₁ + i₁) / N = (N * j₂ + i₂) / N := congrArg (· / N) h
      have hmod : (N * j₁ + i₁) % N = (N * j₂ + i₂) % N := congrArg (· % N) h
      rw [Nat.mul_add_div hN_pos, Nat.mul_add_div hN_pos,
          Nat.div_eq_of_lt h₁.2, Nat.div_eq_of_lt h₂.2, add_zero, add_zero] at hdiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt h₁.2, Nat.mod_eq_of_lt h₂.2] at hmod
      exact Prod.ext hdiv hmod
    · intro d hd
      have hd_lt : d < N * K := Finset.mem_range.mp hd
      refine ⟨(d / N, d % N), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul hd_lt, Nat.mod_lt d hN_pos⟩
      · exact Nat.div_add_mod d N
    · intro ⟨j, i⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2, Nat.mul_add_div hN_pos,
          Nat.div_eq_of_lt hp.2, add_zero, pow_add]
      ring
  have hLHS : ∑ t ∈ Finset.range R,
      (∑ i ∈ Finset.range N, A i t * W ^ i) * (∑ j ∈ Finset.range K, B j t * (W ^ N) ^ j) =
      ∑ j ∈ Finset.range K, (∑ i ∈ Finset.range N, (∑ t ∈ Finset.range R, A i t * B j t) * W ^ i) * (W ^ N) ^ j := by
    have hstep : ∀ t ∈ Finset.range R,
        (∑ i ∈ Finset.range N, A i t * W ^ i) * (∑ j ∈ Finset.range K, B j t * (W ^ N) ^ j) =
        ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range N, (A i t * B j t * W ^ i) * (W ^ N) ^ j := by
      intro t _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hLHS, h2d, h2d] at heq
  intro i hi j hj
  have hN_pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hd_lt : N * j + i < N * K := by nlinarith
  have huniq := base_W_unique hW (N * K)
    (fun d => ∑ t ∈ Finset.range R, A (d % N) t * B (d / N) t)
    (fun d => C (d % N) (d / N))
    (fun d hd => hAB_lt (d % N) (Nat.mod_lt d hN_pos) (d / N) (Nat.div_lt_of_lt_mul hd))
    (fun d hd => hC_lt (d % N) (Nat.mod_lt d hN_pos) (d / N) (Nat.div_lt_of_lt_mul hd))
    heq (N * j + i) hd_lt
  simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hi] using huniq

lemma linRow_pack_eq {W N R : ℕ} (hW : 1 ≤ W)
    (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (hAB_lt : ∀ j < N, (∑ t ∈ Finset.range R, a t * B j t) < W)
    (hc_lt : ∀ j < N, c j < W)
    (heq : ∑ t ∈ Finset.range R, a t * (∑ j ∈ Finset.range N, B j t * W ^ j) =
      ∑ j ∈ Finset.range N, c j * W ^ j) :
    ∀ j < N, ∑ t ∈ Finset.range R, a t * B j t = c j := by
  have hLHS : ∑ t ∈ Finset.range R, a t * (∑ j ∈ Finset.range N, B j t * W ^ j) =
      ∑ j ∈ Finset.range N, (∑ t ∈ Finset.range R, a t * B j t) * W ^ j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hLHS] at heq
  exact base_W_unique hW N (fun j => ∑ t ∈ Finset.range R, a t * B j t) c hAB_lt hc_lt heq

lemma linRow_signed_eq {R : ℕ} (O : ℤ) (a b : ℕ → ℤ) (u v : ℕ → ℕ)
    (hu : ∀ t < R, (u t : ℤ) = a t + O)
    (hv : ∀ t < R, (v t : ℤ) = b t + O) :
    ∑ t ∈ Finset.range R, a t * b t =
      ((∑ t ∈ Finset.range R, u t * v t : ℕ) : ℤ) -
        O * ((∑ t ∈ Finset.range R, u t : ℕ) : ℤ) -
        O * ((∑ t ∈ Finset.range R, v t : ℕ) : ℤ) +
        (R : ℤ) * O * O := by
  push_cast
  have hR : (R : ℤ) * O * O = ∑ _t ∈ Finset.range R, O * O := by
    simp [Finset.sum_const, Finset.card_range]; ring
  rw [hR, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htR : t < R := Finset.mem_range.mp ht
  rw [hu t htR, hv t htR]
  ring

end Optim.BohrRadius
