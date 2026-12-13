module

public import BidiscBohr.BohrReduction

@[expose] public section

namespace Optim.BohrRadius

open scoped Matrix ComplexOrder

lemma herglotz_truncation_le_B {N K : ℕ}
    {f : ℂ × ℂ → ℂ} {coeff : ℕ → ℕ → ℂ}
    (hf : IsSchur f) (hcoeff : HasBidiscCoefficients f coeff)
    {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < 1) (ha_eq : coeff 0 0 = (a : ℂ))
    (_h10_nonneg : ∃ x : ℝ, 0 ≤ x ∧ -coeff 1 0 / ((1 - a : ℝ) : ℂ) = (x : ℂ))
    (_h01_nonneg : ∃ y : ℝ, 0 ≤ y ∧ -coeff 0 1 / ((1 - a : ℝ) : ℂ) = (y : ℂ))
    (mons : Fin N → ℕ × ℕ) (hN : 3 ≤ N)
    (hmons_bij : ∀ a b : ℕ, a + b ≤ K ↔ ∃ i : Fin N, mons i = (a, b))
    (hmons_inj : Function.Injective mons)
    (hmons0 : mons ⟨0, by omega⟩ = (0, 0))
    (_hmons1 : mons ⟨1, by omega⟩ = (1, 0))
    (_hmons2 : mons ⟨2, by omega⟩ = (0, 1))
    (J₀ J₁ : Matrix (Fin N) (Fin N) ℂ)
    (hJcomm : J₀ * J₁ = J₁ * J₀)
    (hnil0 : J₀ ^ (K + 1) = 0)
    (hdeg : ∀ p q : ℕ, K < p + q → J₀ ^ p * J₁ ^ q = 0)
    (hJe0 : ∀ (i : Fin N),
      (J₀ ^ (mons i).1 * J₁ ^ (mons i).2) *ᵥ (Pi.single ⟨0, by omega⟩ (1 : ℂ)) =
        Pi.single i (1 : ℂ))
    (r B : ℝ) (_hr : 0 < r)
    (Z : Matrix (Fin N) (Fin N) ℂ)
    (hZ : Z.IsHermitian)
    (hD0 : (J₀ᴴ * Z * J₀ - Z).PosDef)
    (hD1 : (J₁ᴴ * Z * J₁ - Z).PosSemidef)
    (hZ00 : Z ⟨0, by omega⟩ ⟨0, by omega⟩ = ((-B / 2 : ℝ) : ℂ))
    (hZ_row0 : ∀ (i : Fin N), i ≠ ⟨0, by omega⟩ →
      let Hc := fun j k => if j = 0 ∧ k = 0 then (1 : ℂ) else -coeff j k / ((1 - a : ℝ) : ℂ)
      (Hc (mons i).1 (mons i).2 * (-Z ⟨0, by omega⟩ i)).re =
        -(r ^ ((mons i).1 + (mons i).2) / 2) * ‖Hc (mons i).1 (mons i).2‖) :
    let Hc := fun j k => if j = 0 ∧ k = 0 then (1 : ℂ) else -coeff j k / ((1 - a : ℝ) : ℂ)
    ∑ n ∈ Finset.Icc 1 K, (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n ≤ B := by
  intro Hc
  have h1ma_pos : 0 < 1 - a := by linarith
  have hl1 := herglotz_l1_le_two_sqrt hf hcoeff ha1 ha_eq
  have hρ_ineq : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∑ n ∈ Finset.Icc 1 K, (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n * ρ ^ n ≤ B := by
    intro ρ hρ0 hρ1
    have hε_ineq : ∀ ε : ℝ, 0 < ε →
        0 ≤ B / 2 - (1 / 2) *
          ∑ n ∈ Finset.Icc 1 K, (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n * ρ ^ n +
          ε * (B / 2) := by
      intro ε hε
      have hgeom : Summable (fun n : ℕ => 2 * (n : ℝ) * ρ ^ n) := by
        have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
          (by rw [Real.norm_of_nonneg hρ0.le]; exact hρ1)
        simpa [pow_one, mul_assoc] using hs.mul_left 2
      have htail_t : Filter.Tendsto (fun M : ℕ => ∑' m : ℕ, 2 * ((m + M : ℕ) : ℝ) * ρ ^ (m + M))
          Filter.atTop (nhds 0) := tendsto_sum_nat_add (fun m : ℕ => 2 * (m : ℝ) * ρ ^ m)
      rcases Metric.tendsto_atTop.mp htail_t ε hε with ⟨M, hM⟩
      let D : ℕ := max K (M + 1)
      have hKD : K ≤ D := le_max_left _ _
      let c : ℕ → ℕ → ℂ := fun p q =>
        if p = 0 ∧ q = 0 then (1 + (ε : ℂ))
        else if p + q ≤ D then Hc p q * ((ρ : ℂ) ^ (p + q))
        else 0
      have hpos : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
          0 ≤ (∑ p ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1), c p q * z ^ p * w ^ q).re := by
        intro z w hz hw
        have hslice := slice_hasSum_unitDisk hf hcoeff hz.le hw.le
        have hhas_H : HasSum (fun n : ℕ => homogPoly Hc n z w * (ρ : ℂ) ^ n)
            ((1 - f ((ρ : ℂ) * z, (ρ : ℂ) * w)) / ((1 - a : ℝ) : ℂ)) := by
          have hs := hslice (ρ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρ1)
          have hs_neg : HasSum (fun k : ℕ => -(homogPoly coeff k z w * (ρ : ℂ) ^ k) / ((1 - a : ℝ) : ℂ))
              (-f ((ρ : ℂ) * z, (ρ : ℂ) * w) / ((1 - a : ℝ) : ℂ)) := (hs.neg).div_const _
          have hs_add := (hasSum_ite_eq (0 : ℕ) ((1 : ℂ) / ((1 - a : ℝ) : ℂ))).add hs_neg
          have hval : (1 : ℂ) / ((1 - a : ℝ) : ℂ) + -f ((ρ : ℂ) * z, (ρ : ℂ) * w) / ((1 - a : ℝ) : ℂ) =
              (1 - f ((ρ : ℂ) * z, (ρ : ℂ) * w)) / ((1 - a : ℝ) : ℂ) := by ring
          rw [hval] at hs_add
          have hfn : (fun k : ℕ => (if k = 0 then (1 : ℂ) / ((1 - a : ℝ) : ℂ) else 0) +
              -(homogPoly coeff k z w * (ρ : ℂ) ^ k) / ((1 - a : ℝ) : ℂ)) =
              fun k : ℕ => homogPoly Hc k z w * (ρ : ℂ) ^ k := by
            ext k
            cases k with
            | zero =>
              have h0 : homogPoly coeff 0 z w = (a : ℂ) := by simp [homogPoly, ha_eq]
              have hne : (1 - (a : ℂ)) ≠ 0 := by
                simpa using Complex.ofReal_ne_zero.mpr h1ma_pos.ne'
              have hHc0 : homogPoly Hc 0 z w = 1 := by
                simp [homogPoly, Hc]
              simp only [↓reduceIte, pow_zero, mul_one, h0, hHc0]
              push_cast; field_simp [hne]; ring
            | succ m =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
              unfold homogPoly
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : ¬ (j = 0 ∧ m + 1 - j = 0) := by omega
              simp [Hc, hne]; ring
          rwa [hfn] at hs_add
        have hre_H : 0 ≤ ((1 - f ((ρ : ℂ) * z, (ρ : ℂ) * w)) / ((1 - a : ℝ) : ℂ)).re := by
          have hft : ‖f ((ρ : ℂ) * z, (ρ : ℂ) * w)‖ ≤ 1 := by
            refine hf.2 ((ρ : ℂ) * z, (ρ : ℂ) * w) ⟨?_, ?_⟩
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hz, mul_one]; exact hρ1
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hw, mul_one]; exact hρ1
          have hre_le : (f ((ρ : ℂ) * z, (ρ : ℂ) * w)).re ≤ 1 := (Complex.re_le_norm _).trans hft
          rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
          exact div_nonneg (by linarith) h1ma_pos.le
        have hsum_eq : ∑ p ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1), c p q * z ^ p * w ^ q =
            (ε : ℂ) + ∑ n ∈ Finset.range (D + 1), homogPoly Hc n z w * (ρ : ℂ) ^ n := by
          have hsplit_c : ∑ p ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1), c p q * z ^ p * w ^ q =
              (ε : ℂ) + ∑ p ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
                (if p + q ≤ D then Hc p q * (ρ : ℂ) ^ (p + q) * z ^ p * w ^ q else 0) := by
            have h00 : ∀ p q : ℕ, c p q * z ^ p * w ^ q =
                (if p = 0 ∧ q = 0 then (ε : ℂ) else 0) +
                (if p + q ≤ D then Hc p q * (ρ : ℂ) ^ (p + q) * z ^ p * w ^ q else 0) := by
              intro p q
              by_cases h0 : p = 0 ∧ q = 0
              · rcases h0 with ⟨rfl, rfl⟩
                simp [c, Hc]; ring
              · simp [c, h0]
            simp_rw [h00, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single 0]
            · rw [Finset.sum_eq_single 0]
              · simp
              · intro q _ hq; simp [hq]
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos D)))
            · intro p _ hp
              refine Finset.sum_eq_zero fun q _ => by simp [hp]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos D)))
          rw [hsplit_c]
          congr 1
          rw [← Finset.sum_product']
          let S_tri := (Finset.range (D + 1)).sigma (fun n => Finset.range (n + 1))
          have hbij : ∑ x ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
              (if x.1 + x.2 ≤ D then Hc x.1 x.2 * (ρ : ℂ) ^ (x.1 + x.2) * z ^ x.1 * w ^ x.2 else 0) =
              ∑ x ∈ S_tri.image (fun p => (p.2, p.1 - p.2)),
                Hc x.1 x.2 * (ρ : ℂ) ^ (x.1 + x.2) * z ^ x.1 * w ^ x.2 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext ⟨p, q⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
              S_tri, Finset.mem_sigma]
            constructor
            · rintro ⟨⟨hp, hq⟩, hpq⟩
              refine ⟨⟨p + q, p⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
              exact Prod.ext rfl (Nat.add_sub_cancel_left p q)
            · rintro ⟨⟨n, j⟩, ⟨hn, hj⟩, heq⟩
              dsimp only at hn hj
              have hp : p = j := (congrArg Prod.fst heq).symm
              have hq : q = n - j := (congrArg Prod.snd heq).symm
              subst hp hq
              exact ⟨⟨by omega, by omega⟩, by omega⟩
          rw [hbij, Finset.sum_image]
          · rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun n _ => ?_
            unfold homogPoly
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hadd : j + (n - j) = n := Nat.add_sub_of_le hjn
            rw [hadd]; ring
          · intro ⟨n₁, j₁⟩ h₁ ⟨n₂, j₂⟩ h₂ heq
            simp only [Finset.mem_coe, S_tri, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
            have hj : j₁ = j₂ := congrArg Prod.fst heq
            have hk : n₁ - j₁ = n₂ - j₂ := congrArg Prod.snd heq
            have hn : n₁ = n₂ := by omega
            subst hn hj; rfl
        rw [hsum_eq]
        have hsplit := hhas_H.summable.sum_add_tsum_nat_add (D + 1)
        rw [hhas_H.tsum_eq] at hsplit
        have hhead_eq : ∑ n ∈ Finset.range (D + 1), homogPoly Hc n z w * (ρ : ℂ) ^ n =
            (1 - f ((ρ : ℂ) * z, (ρ : ℂ) * w)) / ((1 - a : ℝ) : ℂ) -
              ∑' m : ℕ, homogPoly Hc (m + (D + 1)) z w * (ρ : ℂ) ^ (m + (D + 1)) :=
          eq_sub_of_add_eq hsplit
        rw [hhead_eq, Complex.add_re, Complex.ofReal_re, Complex.sub_re]
        have htail_bd : |(∑' m : ℕ, homogPoly Hc (m + (D + 1)) z w * (ρ : ℂ) ^ (m + (D + 1))).re| ≤ ε := by
          have hnorm_le : ‖∑' m : ℕ, homogPoly Hc (m + (D + 1)) z w * (ρ : ℂ) ^ (m + (D + 1))‖ ≤
              ∑' m : ℕ, 2 * ((m + (D + 1) : ℕ) : ℝ) * ρ ^ (m + (D + 1)) := by
            have hst1 : Summable (fun m : ℕ => ‖homogPoly Hc (m + (D + 1)) z w * (ρ : ℂ) ^ (m + (D + 1))‖) :=
              ((summable_nat_add_iff (D + 1)).mpr hhas_H.summable).norm
            have hst2 : Summable (fun m : ℕ => 2 * ((m + (D + 1) : ℕ) : ℝ) * ρ ^ (m + (D + 1))) :=
              (summable_nat_add_iff (D + 1)).mpr hgeom
            refine (norm_tsum_le_tsum_norm hst1).trans (Summable.tsum_le_tsum (fun m => ?_) hst1 hst2)
            have hn1 : 1 ≤ m + (D + 1) := by omega
            have hpoly_le : ‖homogPoly Hc (m + (D + 1)) z w‖ ≤ 2 * ((m + (D + 1) : ℕ) : ℝ) := by
              unfold homogPoly
              calc ‖∑ j ∈ Finset.range (m + (D + 1) + 1), Hc j (m + (D + 1) - j) * z ^ j * w ^ (m + (D + 1) - j)‖
                  ≤ ∑ j ∈ Finset.range (m + (D + 1) + 1), ‖Hc j (m + (D + 1) - j) * z ^ j * w ^ (m + (D + 1) - j)‖ :=
                    norm_sum_le _ _
                _ = ∑ j ∈ Finset.range (m + (D + 1) + 1), ‖Hc j (m + (D + 1) - j)‖ := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, norm_pow, hw, one_pow, mul_one]
                _ ≤ 2 * Real.sqrt ((m + (D + 1) : ℕ) : ℝ) := hl1 (m + (D + 1)) hn1
                _ ≤ 2 * ((m + (D + 1) : ℕ) : ℝ) := by
                    have hge1 : (1 : ℝ) ≤ ((m + (D + 1) : ℕ) : ℝ) := by exact_mod_cast hn1
                    have hsq : Real.sqrt ((m + (D + 1) : ℕ) : ℝ) ≤ ((m + (D + 1) : ℕ) : ℝ) := by
                      rw [Real.sqrt_le_iff]
                      exact ⟨by linarith, by nlinarith⟩
                    linarith
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
            exact mul_le_mul_of_nonneg_right hpoly_le (pow_nonneg hρ0.le _)
          have hM_val := hM (D + 1) (by dsimp [D]; omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hM_val
          exact (Complex.abs_re_le_norm _).trans (hnorm_le.trans hM_val.le)
        have hre_le := (abs_le.mp htail_bd).2
        linarith
      have hquad := quadratic_duality_from_dual_Z J₀ J₁ Z hZ hJcomm hnil0 hdeg hD0 hD1 D hKD c hpos
        (Pi.single ⟨0, by omega⟩ (1 : ℂ))
      have hsum_K : (∑ p ∈ Finset.range (K + 1), ∑ q ∈ Finset.range (K + 1),
          c p q * vecInner (Pi.single ⟨0, by omega⟩ (1 : ℂ))
            (((-Z) * (J₀ ^ p * J₁ ^ q)) *ᵥ (Pi.single ⟨0, by omega⟩ (1 : ℂ)))).re =
          B / 2 - (1 / 2) *
            ∑ n ∈ Finset.Icc 1 K, (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n * ρ ^ n +
            ε * (B / 2) := by
        have hinner_single : ∀ (i : Fin N),
            vecInner (Pi.single ⟨0, by omega⟩ (1 : ℂ))
              (((-Z) * (J₀ ^ (mons i).1 * J₁ ^ (mons i).2)) *ᵥ (Pi.single ⟨0, by omega⟩ (1 : ℂ))) =
            -Z ⟨0, by omega⟩ i := by
          intro i
          rw [← Matrix.mulVec_mulVec, hJe0 i]
          unfold vecInner
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          · intro j _ hj; simp [hj]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        have hquad_tri : ∑ p ∈ Finset.range (K + 1), ∑ q ∈ Finset.range (K + 1),
            c p q * vecInner (Pi.single ⟨0, by omega⟩ (1 : ℂ))
              (((-Z) * (J₀ ^ p * J₁ ^ q)) *ᵥ (Pi.single ⟨0, by omega⟩ (1 : ℂ))) =
            ∑ i : Fin N, c (mons i).1 (mons i).2 * (-Z ⟨0, by omega⟩ i) := by
          rw [← Finset.sum_product']
          have hsub : (Finset.univ : Finset (Fin N)).image mons ⊆
              Finset.range (K + 1) ×ˢ Finset.range (K + 1) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            have hle : (mons i).1 + (mons i).2 ≤ K := (hmons_bij _ _).mpr ⟨i, rfl⟩
            simp only [Finset.mem_product, Finset.mem_range]
            omega
          have hzero_out : ∀ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
              x ∉ (Finset.univ : Finset (Fin N)).image mons →
              c x.1 x.2 * vecInner (Pi.single ⟨0, by omega⟩ (1 : ℂ))
                (((-Z) * (J₀ ^ x.1 * J₁ ^ x.2)) *ᵥ (Pi.single ⟨0, by omega⟩ (1 : ℂ))) = 0 := by
            intro ⟨p, q⟩ _ hnot
            have hgt : K < p + q := by
              by_contra hle
              push Not at hle
              rcases (hmons_bij p q).mp hle with ⟨i, hi⟩
              exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
            rw [hdeg p q hgt, Matrix.mul_zero, Matrix.zero_mulVec]
            simp [vecInner]
          rw [← Finset.sum_subset hsub hzero_out, Finset.sum_image (fun i _ j _ h => hmons_inj h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hinner_single i]
        rw [hquad_tri, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
        have h0_term : (c (mons ⟨0, by omega⟩).1 (mons ⟨0, by omega⟩).2 *
            (-Z ⟨0, by omega⟩ ⟨0, by omega⟩)).re = B / 2 + ε * (B / 2) := by
          rw [hmons0, hZ00]
          have hc0 : c 0 0 = 1 + (ε : ℂ) := by simp [c]
          dsimp only
          rw [hc0]
          have h1 : (1 + (ε : ℂ)) * -((-B / 2 : ℝ) : ℂ) = (((B / 2 + ε * (B / 2) : ℝ) : ℂ)) := by
            push_cast; ring
          rw [h1, Complex.ofReal_re]
        rw [h0_term]
        have hrest_term : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
            (c (mons i).1 (mons i).2 * (-Z ⟨0, by omega⟩ i)).re =
            -(1 / 2) * ∑ n ∈ Finset.Icc 1 K,
              (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n * ρ ^ n := by
          have hrew_i : ∀ i ∈ Finset.univ.erase ⟨0, by omega⟩,
              (c (mons i).1 (mons i).2 * (-Z ⟨0, by omega⟩ i)).re =
              -(1 / 2) * (‖Hc (mons i).1 (mons i).2‖ * r ^ ((mons i).1 + (mons i).2) *
                ρ ^ ((mons i).1 + (mons i).2)) := by
            intro i hi
            have hine0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
            have hmne : ¬ ((mons i).1 = 0 ∧ (mons i).2 = 0) := by
              rintro ⟨h1, h2⟩
              have heq : mons i = mons ⟨0, by omega⟩ := by rw [hmons0]; exact Prod.ext h1 h2
              exact hine0 (hmons_inj heq)
            have hleD : (mons i).1 + (mons i).2 ≤ D :=
              le_trans ((hmons_bij _ _).mpr ⟨i, rfl⟩) hKD
            have hc_eq : c (mons i).1 (mons i).2 = Hc (mons i).1 (mons i).2 * ((ρ : ℂ) ^ ((mons i).1 + (mons i).2)) := by
              dsimp [c]; simp [hmne, hleD]
            rw [hc_eq]
            have hmul : Hc (mons i).1 (mons i).2 * (ρ : ℂ) ^ ((mons i).1 + (mons i).2) * (-Z ⟨0, by omega⟩ i) =
                (Hc (mons i).1 (mons i).2 * (-Z ⟨0, by omega⟩ i)) * (((ρ ^ ((mons i).1 + (mons i).2) : ℝ) : ℂ)) := by
              push_cast; ring
            rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
                hZ_row0 i hine0]
            ring
          rw [Finset.sum_congr rfl hrew_i, ← Finset.mul_sum]
          congr 1
          let S_pos := (Finset.Icc 1 K).sigma (fun n => Finset.range (n + 1))
          have hbij2 : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
              ‖Hc (mons i).1 (mons i).2‖ * r ^ ((mons i).1 + (mons i).2) * ρ ^ ((mons i).1 + (mons i).2) =
              ∑ x ∈ S_pos.image (fun p => (p.2, p.1 - p.2)),
                ‖Hc x.1 x.2‖ * r ^ (x.1 + x.2) * ρ ^ (x.1 + x.2) := by
            rw [← Finset.sum_image (f := fun x : ℕ × ℕ => ‖Hc x.1 x.2‖ * r ^ (x.1 + x.2) * ρ ^ (x.1 + x.2))
              (fun a _ b _ h => hmons_inj h)]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext ⟨p, q⟩
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
              S_pos, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
            constructor
            · rintro ⟨i, hine0, hi⟩
              have hle : p + q ≤ K := (hmons_bij p q).mpr ⟨i, hi⟩
              have hpos_pq : 1 ≤ p + q := by
                by_contra h0
                have hp0 : p = 0 := by omega
                have hq0 : q = 0 := by omega
                have : mons i = mons ⟨0, by omega⟩ := by rw [hi, hmons0, hp0, hq0]
                exact hine0 (hmons_inj this)
              refine ⟨⟨p + q, p⟩, ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩, ?_⟩
              exact Prod.ext rfl (Nat.add_sub_cancel_left p q)
            · rintro ⟨⟨n, j⟩, ⟨⟨hn1, hnK⟩, hj⟩, heq⟩
              dsimp only at hn1 hnK hj heq
              have hp : p = j := (congrArg Prod.fst heq).symm
              have hq : q = n - j := (congrArg Prod.snd heq).symm
              rw [hp, hq]
              have hadd : j + (n - j) = n := by omega
              rcases (hmons_bij j (n - j)).mp (by omega) with ⟨i, hi⟩
              refine ⟨i, ?_, hi⟩
              intro h0
              rw [h0, hmons0] at hi
              have hj0 : j = 0 := (congrArg Prod.fst hi).symm
              have hsub0 : n - j = 0 := (congrArg Prod.snd hi).symm
              omega
          rw [hbij2, Finset.sum_image]
          · rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hadd : j + (n - j) = n := Nat.add_sub_of_le hjn
            rw [hadd]
          · intro ⟨n₁, j₁⟩ h₁ ⟨n₂, j₂⟩ h₂ heq
            simp only [Finset.mem_coe, S_pos, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h₁ h₂
            have hj : j₁ = j₂ := congrArg Prod.fst heq
            have hk : n₁ - j₁ = n₂ - j₂ := congrArg Prod.snd heq
            have hn : n₁ = n₂ := by omega
            subst hn hj; rfl
        rw [hrest_term]; ring
      linarith
    have hB0 : 0 ≤ B / 2 - (1 / 2) *
        ∑ n ∈ Finset.Icc 1 K, (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n * ρ ^ n := by
      by_contra hlt
      push Not at hlt
      let L := B / 2 - (1 / 2) *
        ∑ n ∈ Finset.Icc 1 K, (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n * ρ ^ n
      have hL_neg : L < 0 := hlt
      have hnegL : 0 < -L := by linarith
      let ε : ℝ := (-L) / (2 * (|B / 2| + 1))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have h1 := hε_ineq ε hε_pos
      have h2 : ε * (B / 2) ≤ (-L) / 2 := by
        have hle : B / 2 ≤ |B / 2| + 1 := by linarith [le_abs_self (B / 2)]
        have hmul : ε * (B / 2) ≤ ε * (|B / 2| + 1) := mul_le_mul_of_nonneg_left hle hε_pos.le
        have heq : ε * (|B / 2| + 1) = (-L) / 2 := by
          dsimp [ε]
          have hne : |B / 2| + 1 ≠ 0 := by positivity
          field_simp [hne]
        linarith
      dsimp [L] at hL_neg h2
      linarith
    linarith
  have htend : Filter.Tendsto (fun k : ℕ =>
      ∑ n ∈ Finset.Icc 1 K, (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n *
        (1 - 1 / ((k : ℝ) + 2)) ^ n)
      Filter.atTop
      (nhds (∑ n ∈ Finset.Icc 1 K, (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n)) := by
    have hseq : Filter.Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hdiv
      rwa [sub_zero] at hsub
    have hsum_tend : ∀ (S : Finset ℕ) (g : ℕ → ℕ → ℝ) (l : ℕ → ℝ),
        (∀ i ∈ S, Filter.Tendsto (fun k => g i k) Filter.atTop (nhds (l i))) →
        Filter.Tendsto (fun k => ∑ i ∈ S, g i k) Filter.atTop (nhds (∑ i ∈ S, l i)) := by
      intro S g l hg
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    refine hsum_tend _ _ _ fun n _ => ?_
    have hm := (tendsto_const_nhds (x := (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n)).mul (hseq.pow n)
    simpa only [one_pow, mul_one] using hm
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun k _ => by
    have hρ0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hρ1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    exact hρ_ineq _ hρ0 hρ1⟩)

theorem isBohrAdmissible_of_dual_Z_family {N K : ℕ}
    (mons : Fin N → ℕ × ℕ) (hN : 3 ≤ N)
    (hmons_bij : ∀ a b : ℕ, a + b ≤ K ↔ ∃ i : Fin N, mons i = (a, b))
    (hmons_inj : Function.Injective mons)
    (hmons0 : mons ⟨0, by omega⟩ = (0, 0))
    (hmons1 : mons ⟨1, by omega⟩ = (1, 0))
    (hmons2 : mons ⟨2, by omega⟩ = (0, 1))
    (J₀ J₁ : Matrix (Fin N) (Fin N) ℂ)
    (hJcomm : J₀ * J₁ = J₁ * J₀)
    (hnil0 : J₀ ^ (K + 1) = 0)
    (hdeg : ∀ p q : ℕ, K < p + q → J₀ ^ p * J₁ ^ q = 0)
    (hJe0 : ∀ (i : Fin N),
      (J₀ ^ (mons i).1 * J₁ ^ (mons i).2) *ᵥ (Pi.single ⟨0, by omega⟩ (1 : ℂ)) =
        Pi.single i (1 : ℂ))
    (r B T : ℝ) (hr : 0 < r) (hBT : B + T ≤ 1)
    (htail : ∀ L : ℕ, ∑ n ∈ Finset.Icc (K + 1) L, 2 * Real.sqrt n * r ^ n ≤ T)
    (hZ_family : ∀ (w : Fin N → ℂ),
      (∀ i, ‖w i‖ = 1) →
      w ⟨0, by omega⟩ = 1 →
      w ⟨1, by omega⟩ = 1 →
      w ⟨2, by omega⟩ = 1 →
      ∃ Z : Matrix (Fin N) (Fin N) ℂ,
        Z.IsHermitian ∧
        (J₀ᴴ * Z * J₀ - Z).PosDef ∧
        (J₁ᴴ * Z * J₁ - Z).PosSemidef ∧
        Z ⟨0, by omega⟩ ⟨0, by omega⟩ = ((-B / 2 : ℝ) : ℂ) ∧
        ∀ (i : Fin N), i ≠ ⟨0, by omega⟩ →
          Z ⟨0, by omega⟩ i = (((r ^ ((mons i).1 + (mons i).2) / 2 : ℝ) : ℂ) * w i)) :
    IsBohrAdmissible r ∧ r ≤ bohrRadius := by
  have hadm : IsBohrAdmissible r := by
    intro f coeff hf hcoeff M
    rcases exists_unit_mul_nonneg (coeff 0 0) with ⟨u₀, hu₀, hu₀_eq⟩
    have hrot0 := isSchur_phase_rotate hf hcoeff u₀ 1 1 hu₀ (by simp) (by simp)
    rcases hrot0 with ⟨hg0, hg0_coeff, hg0_norm⟩
    let a : ℝ := ‖coeff 0 0‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have ha_le1 : a ≤ 1 := by
      have h00 := coeff_zero_zero_eq_f_zero hcoeff
      have hmem : ((0 : ℂ), (0 : ℂ)) ∈ unitBidisc := by simp [unitBidisc]
      simpa [a, h00] using hf.2 (0, 0) hmem
    by_cases ha_eq1 : a = 1
    · have hzero := schur_const_of_norm_coeff00_eq_one hf hcoeff ha_eq1
      have hmaj : finiteMajorant coeff r M = a := by
        unfold finiteMajorant
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · simp [a]
          · intro k _ hk
            have hne : (0, k) ≠ (0, 0) := by intro h; exact hk (congrArg Prod.snd h)
            simp [hzero 0 k hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos M)))
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : (j, k) ≠ (0, 0) := by intro h; exact hj (congrArg Prod.fst h)
          simp [hzero j k hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos M)))
      linarith
    · have ha_lt1 : a < 1 := lt_of_le_of_ne ha_le1 ha_eq1
      have h1ma_pos : 0 < 1 - a := by linarith
      rcases exists_unit_mul_nonneg (-(u₀ * coeff 1 0)) with ⟨u₁, hu₁, hu₁_eq⟩
      rcases exists_unit_mul_nonneg (-(u₀ * coeff 0 1)) with ⟨u₂, hu₂, hu₂_eq⟩
      have hrot := isSchur_phase_rotate hf hcoeff u₀ u₁ u₂ hu₀ hu₁ hu₂
      rcases hrot with ⟨hg, hg_coeff, hg_norm⟩
      let gcoeff : ℕ → ℕ → ℂ := fun j k => u₀ * coeff j k * u₁ ^ j * u₂ ^ k
      have hg00 : gcoeff 0 0 = (a : ℂ) := by
        dsimp [gcoeff, a]; simpa using hu₀_eq
      have hg10 : ∃ x : ℝ, 0 ≤ x ∧ -gcoeff 1 0 / ((1 - a : ℝ) : ℂ) = (x : ℂ) := by
        refine ⟨‖-(u₀ * coeff 1 0)‖ / (1 - a), div_nonneg (norm_nonneg _) h1ma_pos.le, ?_⟩
        dsimp [gcoeff]
        have hnum : -(u₀ * coeff 1 0 * u₁ ^ 1 * u₂ ^ 0) = u₁ * -(u₀ * coeff 1 0) := by ring
        rw [hnum, hu₁_eq]; push_cast; rfl
      have hg01 : ∃ y : ℝ, 0 ≤ y ∧ -gcoeff 0 1 / ((1 - a : ℝ) : ℂ) = (y : ℂ) := by
        refine ⟨‖-(u₀ * coeff 0 1)‖ / (1 - a), div_nonneg (norm_nonneg _) h1ma_pos.le, ?_⟩
        dsimp [gcoeff]
        have hnum : -(u₀ * coeff 0 1 * u₁ ^ 0 * u₂ ^ 1) = u₂ * -(u₀ * coeff 0 1) := by ring
        rw [hnum, hu₂_eq]; push_cast; rfl
      let Hc : ℕ → ℕ → ℂ := fun j k => if j = 0 ∧ k = 0 then 1 else -gcoeff j k / ((1 - a : ℝ) : ℂ)
      have hw_ex : ∀ i : Fin N, ∃ wi : ℂ, ‖wi‖ = 1 ∧
          (i = ⟨0, by omega⟩ → wi = 1) ∧
          (i = ⟨1, by omega⟩ → wi = 1) ∧
          (i = ⟨2, by omega⟩ → wi = 1) ∧
          (i ≠ ⟨0, by omega⟩ → Hc (mons i).1 (mons i).2 * wi = (‖Hc (mons i).1 (mons i).2‖ : ℂ)) := by
        intro i
        by_cases h0 : i = ⟨0, by omega⟩
        · refine ⟨1, by simp, fun _ => rfl,
            fun h => False.elim (by rw [h0] at h; simp [Fin.ext_iff] at h),
            fun h => False.elim (by rw [h0] at h; simp [Fin.ext_iff] at h),
            fun h => False.elim (h h0)⟩
        · by_cases h1 : i = ⟨1, by omega⟩
          · rcases hg10 with ⟨x, hx0, hx⟩
            refine ⟨1, by simp, fun h => False.elim (h0 h), fun _ => rfl,
              fun h => False.elim (by rw [h1] at h; simp [Fin.ext_iff] at h),
              fun _ => ?_⟩
            subst h1; rw [hmons1]
            have hHc : Hc 1 0 = (x : ℂ) := by dsimp [Hc]; simpa using hx
            rw [hHc, mul_one, Complex.norm_real, Real.norm_of_nonneg hx0]
          · by_cases h2 : i = ⟨2, by omega⟩
            · rcases hg01 with ⟨y, hy0, hy⟩
              refine ⟨1, by simp, fun h => False.elim (h0 h), fun h => False.elim (h1 h), fun _ => rfl, fun _ => ?_⟩
              subst h2; rw [hmons2]
              have hHc : Hc 0 1 = (y : ℂ) := by dsimp [Hc]; simpa using hy
              rw [hHc, mul_one, Complex.norm_real, Real.norm_of_nonneg hy0]
            · rcases exists_unit_mul_nonneg (Hc (mons i).1 (mons i).2) with ⟨wi, hwi, hwi_eq⟩
              refine ⟨wi, hwi, fun h => False.elim (h0 h), fun h => False.elim (h1 h),
                fun h => False.elim (h2 h), fun _ => by rw [mul_comm]; exact hwi_eq⟩
      choose w hw_norm hw0 hw1 hw2 hw_prod using hw_ex
      rcases hZ_family w hw_norm (hw0 _ rfl) (hw1 _ rfl) (hw2 _ rfl) with
        ⟨Z, hZ, hD0, hD1, hZ00, hZrow⟩
      have hZ_row0 : ∀ (i : Fin N), i ≠ ⟨0, by omega⟩ →
          (Hc (mons i).1 (mons i).2 * (-Z ⟨0, by omega⟩ i)).re =
            -(r ^ ((mons i).1 + (mons i).2) / 2) * ‖Hc (mons i).1 (mons i).2‖ := by
        intro i hi
        rw [hZrow i hi]
        have hmul : Hc (mons i).1 (mons i).2 *
            -((((r ^ ((mons i).1 + (mons i).2) / 2 : ℝ) : ℂ) * w i)) =
            ((-((r ^ ((mons i).1 + (mons i).2) / 2 : ℝ)) * ‖Hc (mons i).1 (mons i).2‖ : ℝ) : ℂ) := by
          have := hw_prod i hi
          calc Hc (mons i).1 (mons i).2 * -((((r ^ ((mons i).1 + (mons i).2) / 2 : ℝ) : ℂ) * w i))
              = -(((r ^ ((mons i).1 + (mons i).2) / 2 : ℝ) : ℂ) * (Hc (mons i).1 (mons i).2 * w i)) := by ring
            _ = -(((r ^ ((mons i).1 + (mons i).2) / 2 : ℝ) : ℂ) * (‖Hc (mons i).1 (mons i).2‖ : ℂ)) := by rw [this]
            _ = _ := by push_cast; ring
        rw [hmul, Complex.ofReal_re]
      have htrunc_B := herglotz_truncation_le_B hg hg_coeff ha0 ha_lt1 hg00 hg10 hg01
        mons hN hmons_bij hmons_inj hmons0 hmons1 hmons2 J₀ J₁ hJcomm hnil0 hdeg hJe0
        r B hr Z hZ hD0 hD1 hZ00 hZ_row0
      have hnewman := herglotz_l1_le_two_sqrt hg hg_coeff ha_lt1 hg00
      have hmaj_le := finiteMajorant_le_diagSum (coeff := coeff) hr.le M
      have hdiag_le : ∑ n ∈ Finset.range (2 * M + 1),
          (∑ j ∈ Finset.range (n + 1), ‖coeff j (n - j)‖) * r ^ n ≤ 1 := by
        rw [Finset.sum_range_succ']
        have h0_val : (∑ j ∈ Finset.range (0 + 1), ‖coeff j (0 - j)‖) * r ^ 0 = a := by
          simp [a]
        rw [h0_val]
        have hshift : ∑ k ∈ Finset.range (2 * M),
            (∑ j ∈ Finset.range (k + 1 + 1), ‖coeff j (k + 1 - j)‖) * r ^ (k + 1) =
            (1 - a) * ∑ n ∈ Finset.Icc 1 (2 * M),
              (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n := by
          have hIcc : Finset.Icc 1 (2 * M) = (Finset.range (2 * M)).image (· + 1) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩; omega
          rw [hIcc, Finset.sum_image (fun x _ y _ h => by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : ¬ (j = 0 ∧ k + 1 - j = 0) := by omega
          dsimp [Hc, gcoeff]
          simp only [hne, ↓reduceIte, norm_div, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg h1ma_pos.le, hg_norm j (k + 1 - j)]
          field_simp [h1ma_pos.ne']
        rw [hshift]
        have hsum_le_BT : ∑ n ∈ Finset.Icc 1 (2 * M),
            (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n ≤ B + T := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * M)) (· ≤ K)]
          have hpart1 : ∑ n ∈ (Finset.Icc 1 (2 * M)).filter (· ≤ K),
              (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n ≤ B := by
            have hsub : (Finset.Icc 1 (2 * M)).filter (· ≤ K) ⊆ Finset.Icc 1 K := by
              intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hr.le _)).trans htrunc_B
          have hpart2 : ∑ n ∈ (Finset.Icc 1 (2 * M)).filter (fun n => ¬ n ≤ K),
              (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n ≤ T := by
            have hsub : (Finset.Icc 1 (2 * M)).filter (fun n => ¬ n ≤ K) ⊆ Finset.Icc (K + 1) (2 * M) := by
              intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
            calc ∑ n ∈ (Finset.Icc 1 (2 * M)).filter (fun n => ¬ n ≤ K),
                  (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n
                ≤ ∑ n ∈ Finset.Icc (K + 1) (2 * M),
                  (∑ j ∈ Finset.range (n + 1), ‖Hc j (n - j)‖) * r ^ n :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hr.le _)
              _ ≤ ∑ n ∈ Finset.Icc (K + 1) (2 * M), 2 * Real.sqrt n * r ^ n := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
                  exact mul_le_mul_of_nonneg_right (hnewman n hn1) (pow_nonneg hr.le _)
              _ ≤ T := htail (2 * M)
          linarith
        nlinarith
      exact hmaj_le.trans hdiag_le
  exact ⟨hadm, le_bohrRadius_of_admissible hr hadm⟩

end Optim.BohrRadius
