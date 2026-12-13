module

public import BidiscBohr.MatrixCubeDuality

@[expose] public section

namespace Optim.BohrRadius

lemma isSchur_phase_rotate {f : ℂ × ℂ → ℂ} {coeff : ℕ → ℕ → ℂ}
    (hf : IsSchur f) (hcoeff : HasBidiscCoefficients f coeff)
    (u₀ u₁ u₂ : ℂ) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    let g : ℂ × ℂ → ℂ := fun p => u₀ * f (u₁ * p.1, u₂ * p.2)
    let gcoeff : ℕ → ℕ → ℂ := fun j k => u₀ * coeff j k * u₁ ^ j * u₂ ^ k
    IsSchur g ∧ HasBidiscCoefficients g gcoeff ∧
      ∀ j k, ‖gcoeff j k‖ = ‖coeff j k‖ := by
  intro g gcoeff
  have hg_an : AnalyticOn ℂ g unitBidisc := by
    intro p hp
    have hpt : (u₁ * p.1, u₂ * p.2) ∈ unitBidisc := by
      refine ⟨?_, ?_⟩
      · rw [norm_mul, hu₁, one_mul]; exact hp.1
      · rw [norm_mul, hu₂, one_mul]; exact hp.2
    have hmap : AnalyticAt ℂ (fun q : ℂ × ℂ => (u₁ * q.1, u₂ * q.2)) p :=
      (analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p)).prod
        (analyticAt_const.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p))
    have hopen : IsOpen unitBidisc := by
      unfold unitBidisc
      exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    have hfa : AnalyticAt ℂ f (u₁ * p.1, u₂ * p.2) :=
      hf.1.analyticAt (hopen.mem_nhds hpt)
    have hcomp : AnalyticAt ℂ (fun q : ℂ × ℂ => f (u₁ * q.1, u₂ * q.2)) p :=
      AnalyticAt.comp (g := f) (f := fun q : ℂ × ℂ => (u₁ * q.1, u₂ * q.2)) hfa hmap
    exact (analyticAt_const.mul hcomp).analyticWithinAt
  have hg_bd : ∀ p ∈ unitBidisc, ‖g p‖ ≤ 1 := by
    intro p hp
    dsimp [g]
    rw [norm_mul, hu₀, one_mul]
    refine hf.2 (u₁ * p.1, u₂ * p.2) ⟨?_, ?_⟩
    · rw [norm_mul, hu₁, one_mul]; exact hp.1
    · rw [norm_mul, hu₂, one_mul]; exact hp.2
  rcases hcoeff with ⟨radius, hrad_pos, hrad_le, hsum⟩
  have hg_coeff : HasBidiscCoefficients g gcoeff := by
    refine ⟨radius, hrad_pos, hrad_le, fun z w hz hw => ?_⟩
    have h1 := hsum (u₁ * z) (u₂ * w) (by rw [norm_mul, hu₁, one_mul]; exact hz)
      (by rw [norm_mul, hu₂, one_mul]; exact hw)
    have h2 := h1.mul_left u₀
    have heq : (fun i : ℕ × ℕ => u₀ * (coeff i.1 i.2 * (u₁ * z) ^ i.1 * (u₂ * w) ^ i.2)) =
        fun i : ℕ × ℕ => gcoeff i.1 i.2 * z ^ i.1 * w ^ i.2 := by
      ext ⟨j, k⟩
      dsimp [gcoeff]
      rw [mul_pow, mul_pow]
      ring
    rwa [heq] at h2
  have hg_norm : ∀ j k, ‖gcoeff j k‖ = ‖coeff j k‖ := by
    intro j k
    dsimp [gcoeff]
    rw [norm_mul, norm_mul, norm_mul, hu₀, one_mul, norm_pow, hu₁, one_pow, mul_one,
        norm_pow, hu₂, one_pow, mul_one]
  exact ⟨⟨hg_an, hg_bd⟩, hg_coeff, hg_norm⟩

lemma exists_unit_mul_nonneg (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · refine ⟨1, by simp, ?_⟩
    simp [hz]
  · refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz)]
    · have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [hne]

lemma coeff_zero_zero_eq_f_zero {f : ℂ × ℂ → ℂ} {coeff : ℕ → ℕ → ℂ}
    (hcoeff : HasBidiscCoefficients f coeff) :
    coeff 0 0 = f (0, 0) := by
  rcases hcoeff with ⟨radius, hrad_pos, _, hsum⟩
  have h0 := hsum 0 0 (by simpa using hrad_pos) (by simpa using hrad_pos)
  have hfn : (fun i : ℕ × ℕ => coeff i.1 i.2 * (0 : ℂ) ^ i.1 * (0 : ℂ) ^ i.2) =
      fun i : ℕ × ℕ => if i = (0, 0) then coeff 0 0 else 0 := by
    ext ⟨j, k⟩
    by_cases hj : j = 0
    · by_cases hk : k = 0
      · subst hj hk; simp
      · subst hj
        have hne : (0, k) ≠ (0, 0) := by intro h; exact hk (congrArg Prod.snd h)
        simp [zero_pow hk, hne]
    · have hne : (j, k) ≠ (0, 0) := by intro h; exact hj (congrArg Prod.fst h)
      simp [zero_pow hj, hne]
  rw [hfn] at h0
  exact (hasSum_ite_eq (0, 0) (coeff 0 0)).unique h0

lemma schur_const_of_norm_coeff00_eq_one {f : ℂ × ℂ → ℂ} {coeff : ℕ → ℕ → ℂ}
    (hf : IsSchur f) (hcoeff : HasBidiscCoefficients f coeff)
    (h1 : ‖coeff 0 0‖ = 1) :
    ∀ j k : ℕ, (j, k) ≠ (0, 0) → coeff j k = 0 := by
  have hslice_zero : ∀ (z w : ℂ), ‖z‖ = 1 → ‖w‖ = 1 → ∀ n : ℕ, 1 ≤ n → homogPoly coeff n z w = 0 := by
    intro z w hz hw n hn
    by_contra hne
    have hnorm_pos : 0 < ‖homogPoly coeff n z w‖ := norm_pos_iff.mpr hne
    have hs := slice_hasSum_unitDisk hf hcoeff hz.le hw.le
    have hρ_summ : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        Summable (fun k : ℕ => ‖homogPoly coeff k z w‖ * ρ ^ k) := by
      intro ρ hρ0 hρ1
      have h := (hs (ρ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρ1)).summable.norm
      have hrew : (fun k : ℕ => ‖homogPoly coeff k z w * (ρ : ℂ) ^ k‖) =
          fun k : ℕ => ‖homogPoly coeff k z w‖ * ρ ^ k := by
        ext k; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      rwa [hrew] at h
    let ρ : ℝ := 1 / 2
    have hρ0 : 0 < ρ := by norm_num
    have hρ1 : ρ < 1 := by norm_num
    have hsumm := hρ_summ ρ hρ0 hρ1
    have htail_tend : Filter.Tendsto (fun M : ℕ => ∑' m : ℕ, ‖homogPoly coeff (m + M) z w‖ * ρ ^ (m + M))
        Filter.atTop (nhds 0) := tendsto_sum_nat_add (fun m : ℕ => ‖homogPoly coeff m z w‖ * ρ ^ m)
    let δ : ℝ := min (1 / 4) ((‖homogPoly coeff n z w‖ * ρ ^ n) ^ 2 / 4)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    rcases Metric.tendsto_atTop.mp htail_tend δ hδ_pos with ⟨M, hM⟩
    let Q : ℕ := max (n + 1) M
    have hQ_pos : 0 < Q := by omega
    have hQ_geM : M ≤ Q := le_max_right _ _
    have hQ_gtn : n < Q := by omega
    let b : ℕ → ℂ := fun k => homogPoly coeff k z w * (ρ : ℂ) ^ k
    have htail_le : ∑' m : ℕ, ‖b (m + Q)‖ ≤ δ := by
      have hval := hM Q hQ_geM
      have hrew : (fun m : ℕ => ‖b (m + Q)‖) = fun m : ℕ => ‖homogPoly coeff (m + Q) z w‖ * ρ ^ (m + Q) := by
        ext m; dsimp [b]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      rw [hrew]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hval
      exact hval.le
    have hpoly_close : ∀ j ∈ Finset.range Q,
        ‖∑ k ∈ Finset.range Q, b k * (rootOfUnity Q) ^ (j * k)‖ ≤ 1 + δ := by
      intro j _
      let t : ℂ := (ρ : ℂ) * (rootOfUnity Q) ^ j
      have ht : ‖t‖ < 1 := by
        dsimp [t]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, norm_pow,
          norm_rootOfUnity, one_pow, mul_one]; exact hρ1
      have hsum_t := hs t ht
      have hft_le : ‖f (t * z, t * w)‖ ≤ 1 := by
        refine hf.2 (t * z, t * w) ⟨?_, ?_⟩
        · rw [norm_mul, hz, mul_one]; exact ht
        · rw [norm_mul, hw, mul_one]; exact ht
      have hsplit := hsum_t.summable.sum_add_tsum_nat_add Q
      rw [hsum_t.tsum_eq] at hsplit
      have hrew_head : ∑ k ∈ Finset.range Q, homogPoly coeff k z w * t ^ k =
          ∑ k ∈ Finset.range Q, b k * (rootOfUnity Q) ^ (j * k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [t, b]; rw [mul_pow, ← pow_mul]; ring
      rw [hrew_head] at hsplit
      have hnorm_tail : ‖∑' m : ℕ, homogPoly coeff (m + Q) z w * t ^ (m + Q)‖ ≤ δ := by
        have hst : Summable (fun m : ℕ => ‖homogPoly coeff (m + Q) z w * t ^ (m + Q)‖) :=
          ((summable_nat_add_iff Q).mpr hsum_t.summable).norm
        have h1' := norm_tsum_le_tsum_norm hst
        have hrew' : (fun m : ℕ => ‖homogPoly coeff (m + Q) z w * t ^ (m + Q)‖) =
            fun m : ℕ => ‖b (m + Q)‖ := by
          ext m; dsimp [t, b]
          simp only [mul_pow, norm_mul, norm_pow, norm_rootOfUnity, one_pow, mul_one]
        rw [hrew'] at h1'
        exact h1'.trans htail_le
      have htri : ‖∑ k ∈ Finset.range Q, b k * (rootOfUnity Q) ^ (j * k)‖ ≤
          ‖f (t * z, t * w)‖ + ‖∑' m : ℕ, homogPoly coeff (m + Q) z w * t ^ (m + Q)‖ := by
        have heq : ∑ k ∈ Finset.range Q, b k * (rootOfUnity Q) ^ (j * k) =
            f (t * z, t * w) - ∑' m : ℕ, homogPoly coeff (m + Q) z w * t ^ (m + Q) :=
          eq_sub_of_add_eq hsplit
        rw [heq]
        exact norm_sub_le _ _
      linarith
    have hparseval := discrete_parseval_fin hQ_pos b
    have havg_le : (1 / (Q : ℝ)) * ∑ j ∈ Finset.range Q,
        ‖∑ k ∈ Finset.range Q, b k * (rootOfUnity Q) ^ (j * k)‖ ^ 2 ≤ (1 + δ) ^ 2 := by
      have hsum_le : ∑ j ∈ Finset.range Q, ‖∑ k ∈ Finset.range Q, b k * (rootOfUnity Q) ^ (j * k)‖ ^ 2 ≤
          ∑ j ∈ Finset.range Q, (1 + δ) ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have := hpoly_close j hj
        nlinarith [norm_nonneg (∑ k ∈ Finset.range Q, b k * (rootOfUnity Q) ^ (j * k))]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      have hQ_posR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
      rw [one_div, inv_mul_le_iff₀ hQ_posR]
      linarith
    have hlhs_ge : ‖b 0‖ ^ 2 + ‖b n‖ ^ 2 ≤ ∑ k ∈ Finset.range Q, ‖b k‖ ^ 2 := by
      have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range Q := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]
        rcases hk with rfl | rfl <;> omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg ‖b k‖)
      have hne0n : (0 : ℕ) ≠ n := by omega
      rw [Finset.sum_pair hne0n] at hle
      exact hle
    have hb0 : ‖b 0‖ = 1 := by
      dsimp [b]; unfold homogPoly; simp [h1]
    have hbn : ‖b n‖ = ‖homogPoly coeff n z w‖ * ρ ^ n := by
      dsimp [b]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ ‖b n‖ ^ 2 / 4 := by rw [hbn]; exact min_le_right _ _
    have hbn2_pos : 0 < ‖b n‖ ^ 2 := by rw [hbn]; positivity
    have hδ_lt : 2 * δ + δ ^ 2 < ‖b n‖ ^ 2 := by
      have hsq : δ ^ 2 ≤ (1 / 4) * δ := by nlinarith
      nlinarith
    rw [hb0, one_pow] at hlhs_ge
    nlinarith
  intro j k hjk
  let n : ℕ := j + k
  have hn : 1 ≤ n := by
    by_contra h
    have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by omega
    exact hjk (by subst hj0 hk0; rfl)
  let a : ℕ → ℂ := fun m => coeff m (n - m)
  have hparseval := discrete_parseval_fin (Nat.succ_pos n) a
  have hzero_sum : ∀ r ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.range (n + 1), a m * (rootOfUnity (n + 1)) ^ (r * m) = 0 := by
    intro r _
    have hval := hslice_zero ((rootOfUnity (n + 1)) ^ r) 1
      (by rw [norm_pow, norm_rootOfUnity, one_pow]) (by simp) n hn
    unfold homogPoly at hval
    convert hval using 1
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [a]
    rw [one_pow, mul_one, ← pow_mul]
  have hsum_zero : ∑ m ∈ Finset.range (n + 1), ‖a m‖ ^ 2 = 0 := by
    rw [hparseval]
    have : ∑ r ∈ Finset.range (n + 1), ‖∑ m ∈ Finset.range (n + 1), a m * (rootOfUnity (n + 1)) ^ (r * m)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hzero_sum r hr]; simp
    rw [this, mul_zero]
  have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by dsimp [n]; omega)
  have hsq0 : ‖a j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg ‖a m‖).mp hsum_zero j hj_mem
  have ha0 : a j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hsub : n - j = k := by dsimp [n]; omega
  simpa [a, hsub] using ha0

theorem herglotz_l1_le_two_sqrt {f : ℂ × ℂ → ℂ} {coeff : ℕ → ℕ → ℂ}
    (hf : IsSchur f) (hcoeff : HasBidiscCoefficients f coeff)
    {a : ℝ} (ha_lt : a < 1) (ha_eq : coeff 0 0 = (a : ℂ)) :
    let Hcoeff : ℕ → ℕ → ℂ := fun j k => if j = 0 ∧ k = 0 then 1 else -coeff j k / ((1 - a : ℝ) : ℂ)
    ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.range (n + 1), ‖Hcoeff j (n - j)‖ ≤ 2 * Real.sqrt n := by
  intro Hcoeff n hn
  have h1ma_pos : 0 < 1 - a := by linarith
  have hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j ∈ Finset.range (n + 1), Hcoeff j (n - j) * z ^ j‖ ≤ 2 := by
    intro z hz
    have hslice := slice_hasSum_unitDisk hf hcoeff hz.le (by simp : ‖(1 : ℂ)‖ ≤ 1)
    let hseq : ℕ → ℂ := fun k => homogPoly Hcoeff k z 1
    have hh0 : hseq 0 = 1 := by simp [hseq, homogPoly, Hcoeff]
    have hh_eq : ∀ k : ℕ, 1 ≤ k →
        hseq k = -homogPoly coeff k z 1 / ((1 - a : ℝ) : ℂ) := by
      intro k hk
      dsimp [hseq]
      unfold homogPoly
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : ¬ (j = 0 ∧ k - j = 0) := by omega
      simp [Hcoeff, hne]
      ring
    have hhas : ∀ t : ℂ, ‖t‖ < 1 →
        HasSum (fun k : ℕ => hseq k * t ^ k) ((1 - f (t * z, t * 1)) / ((1 - a : ℝ) : ℂ)) := by
      intro t ht
      have hs := hslice t ht
      have hs_neg : HasSum (fun k : ℕ => -(homogPoly coeff k z 1 * t ^ k) / ((1 - a : ℝ) : ℂ))
          (-f (t * z, t * 1) / ((1 - a : ℝ) : ℂ)) := (hs.neg).div_const _
      have hs_add := (hasSum_ite_eq (0 : ℕ) ((1 : ℂ) / ((1 - a : ℝ) : ℂ))).add hs_neg
      have hval : (1 : ℂ) / ((1 - a : ℝ) : ℂ) + -f (t * z, t * 1) / ((1 - a : ℝ) : ℂ) =
          (1 - f (t * z, t * 1)) / ((1 - a : ℝ) : ℂ) := by ring
      rw [hval] at hs_add
      have hfn : (fun k : ℕ => (if k = 0 then (1 : ℂ) / ((1 - a : ℝ) : ℂ) else 0) +
          -(homogPoly coeff k z 1 * t ^ k) / ((1 - a : ℝ) : ℂ)) =
          fun k : ℕ => hseq k * t ^ k := by
        ext k
        cases k with
        | zero =>
          have h0 : homogPoly coeff 0 z 1 = (a : ℂ) := by simp [homogPoly, ha_eq]
          have hne : (1 - (a : ℂ)) ≠ 0 := by
            have := Complex.ofReal_ne_zero.mpr h1ma_pos.ne'
            simpa using this
          simp only [↓reduceIte, pow_zero, mul_one, h0, hh0]
          push_cast
          field_simp [hne]
          ring
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, hh_eq (m + 1) (Nat.succ_pos m)]
          ring
      rwa [hfn] at hs_add
    have hre : ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (∑' k : ℕ, hseq k * t ^ k).re := by
      intro t ht
      rw [(hhas t ht).tsum_eq]
      have hft : ‖f (t * z, t * 1)‖ ≤ 1 := by
        refine hf.2 (t * z, t * 1) ⟨?_, ?_⟩
        · rw [norm_mul, hz, mul_one]; exact ht
        · rw [mul_one]; exact ht
      have hre_le : (f (t * z, t * 1)).re ≤ 1 := (Complex.re_le_norm _).trans hft
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
      exact div_nonneg (by linarith) h1ma_pos.le
    have hcat := caratheodory_1d_bound hh0 (fun t ht => (hhas t ht).summable) hre hn
    have hrew : hseq n = ∑ j ∈ Finset.range (n + 1), Hcoeff j (n - j) * z ^ j := by
      dsimp [hseq]; unfold homogPoly
      refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]
    rwa [hrew] at hcat
  exact newman_l1_le_two_sqrt hn (fun j => Hcoeff j (n - j)) hbound

end Optim.BohrRadius
