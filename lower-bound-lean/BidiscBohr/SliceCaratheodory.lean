module

public import BidiscBohr.Defs
public import BidiscBohr.RootsOfUnity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

namespace Optim.BohrRadius

def homogPoly (coeff : ℕ → ℕ → ℂ) (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), coeff j (n - j) * z ^ j * w ^ (n - j)

lemma hasSum_homogPoly_small {f : ℂ × ℂ → ℂ} {coeff : ℕ → ℕ → ℂ}
    {radius : ℝ}
    (hsum : ∀ z w : ℂ, ‖z‖ < radius → ‖w‖ < radius →
      HasSum (fun i : ℕ × ℕ => coeff i.1 i.2 * z ^ i.1 * w ^ i.2) (f (z, w)))
    {z w t : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ht : ‖t‖ < radius) :
    HasSum (fun n : ℕ => homogPoly coeff n z w * t ^ n) (f (t * z, t * w)) := by
  have htz : ‖t * z‖ < radius := by
    rw [norm_mul]
    calc ‖t‖ * ‖z‖ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg t)
      _ = ‖t‖ := mul_one _
      _ < radius := ht
  have htw : ‖t * w‖ < radius := by
    rw [norm_mul]
    calc ‖t‖ * ‖w‖ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg t)
      _ = ‖t‖ := mul_one _
      _ < radius := ht
  have h2d := hsum (t * z) (t * w) htz htw
  let equiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun p => (p.2.val, p.1 - p.2.val)
      invFun := fun i => ⟨i.1 + i.2, ⟨i.1, Nat.lt_succ_of_le (Nat.le_add_right i.1 i.2)⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ => by
        have hadd : j + (n - j) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
      right_inv := fun ⟨j, k⟩ => by
        ext <;> dsimp
        omega }
  have hsig : HasSum (fun p : Σ n : ℕ, Fin (n + 1) =>
      coeff p.2.val (p.1 - p.2.val) * (t * z) ^ p.2.val * (t * w) ^ (p.1 - p.2.val))
      (f (t * z, t * w)) :=
    (equiv.hasSum_iff).mpr h2d
  have hterm : ∀ n : ℕ, ∑ j : Fin (n + 1),
      coeff j.val (n - j.val) * (t * z) ^ j.val * (t * w) ^ (n - j.val) =
      homogPoly coeff n z w * t ^ n := by
    intro n
    unfold homogPoly
    rw [Finset.sum_mul, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < n + 1 := Finset.mem_range.mp hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp hlt
    simp only [hlt, ↓reduceDIte, mul_pow]
    have hpow : t ^ j * t ^ (n - j) = t ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hjn]
    calc
      coeff j (n - j) * (t ^ j * z ^ j) * (t ^ (n - j) * w ^ (n - j))
          = coeff j (n - j) * z ^ j * w ^ (n - j) * (t ^ j * t ^ (n - j)) := by ring
      _ = coeff j (n - j) * z ^ j * w ^ (n - j) * t ^ n := by rw [hpow]
  have hres : HasSum (fun n : ℕ => ∑ j : Fin (n + 1),
      coeff j.val (n - j.val) * (t * z) ^ j.val * (t * w) ^ (n - j.val)) (f (t * z, t * w)) :=
    HasSum.sigma hsig (fun n => hasSum_fintype _)
  simpa [hterm] using hres

lemma slice_hasSum_unitDisk {f : ℂ × ℂ → ℂ} {coeff : ℕ → ℕ → ℂ}
    (hf : IsSchur f) (hcoeff : HasBidiscCoefficients f coeff)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∀ t : ℂ, ‖t‖ < 1 →
      HasSum (fun n : ℕ => homogPoly coeff n z w * t ^ n) (f (t * z, t * w)) := by
  rcases hcoeff with ⟨radius, hrad_pos, hrad_le, hsum⟩
  let g : ℂ → ℂ := fun t => f (t * z, t * w)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have hpt : (t * z, t * w) ∈ unitBidisc := by
      refine ⟨?_, ?_⟩
      · rw [norm_mul]
        calc ‖t‖ * ‖z‖ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg t)
          _ = ‖t‖ := mul_one _
          _ < 1 := ht
      · rw [norm_mul]
        calc ‖t‖ * ‖w‖ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg t)
          _ = ‖t‖ := mul_one _
          _ < 1 := ht
    have hfa : AnalyticAt ℂ f (t * z, t * w) :=
      hf.1.analyticAt (by
        have hopen : IsOpen unitBidisc := by
          unfold unitBidisc
          exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
            (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
        exact hopen.mem_nhds hpt)
    have hlin : DifferentiableAt ℂ (fun s : ℂ => (s * z, s * w)) t :=
      (differentiableAt_id.mul_const z).prodMk (differentiableAt_id.mul_const w)
    exact (hfa.differentiableAt.comp t hlin).differentiableWithinAt
  intro t ht
  let R : NNReal := ⟨(‖t‖ + 1) / 2, by positivity⟩
  have hR_pos : (0 : NNReal) < R := by
    change (0 : ℝ) < (‖t‖ + 1) / 2
    linarith [norm_nonneg t]
  have hR_lt : (R : ℝ) < 1 := by change (‖t‖ + 1) / 2 < 1; linarith
  have ht_lt_R : ‖t‖ < (R : ℝ) := by change ‖t‖ < (‖t‖ + 1) / 2; linarith
  have hball_sub : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right] at hs
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hfps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R) 0 (R : ENNReal) :=
    (hg_diff.mono hball_sub).hasFPowerSeriesOnBall hR_pos
  let rad2 : NNReal := ⟨radius / 2, by positivity⟩
  have hrad2_pos : (0 : NNReal) < rad2 := by
    change (0 : ℝ) < radius / 2; linarith
  have hsmall_fps : HasFPowerSeriesOnBall g
      (FormalMultilinearSeries.ofScalars ℂ (fun n => homogPoly coeff n z w))
      0 (rad2 : ENNReal) := by
    refine ⟨?_, ENNReal.coe_pos.mpr hrad2_pos, ?_⟩
    · have hrad2_eq : (rad2 : ℝ) = radius / 2 := rfl
      have hsumm := (hasSum_homogPoly_small hsum hz hw (t := ((radius / 2 : ℝ) : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)).summable
      have htend : Filter.Tendsto (fun n : ℕ => ‖homogPoly coeff n z w * ((radius / 2 : ℝ) : ℂ) ^ n‖)
          Filter.atTop (nhds 0) := by
        simpa [Nat.cofinite_eq_atTop] using hsumm.norm.tendsto_cofinite_zero
      have hbdd : BddAbove (Set.range fun n : ℕ => ‖homogPoly coeff n z w * ((radius / 2 : ℝ) : ℂ) ^ n‖) :=
        htend.bddAbove_range
      rcases hbdd with ⟨C, hC⟩
      refine FormalMultilinearSeries.le_radius_of_bound _ C (fun n => ?_)
      have hnC : ‖homogPoly coeff n z w * ((radius / 2 : ℝ) : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef,
          FormalMultilinearSeries.coeff_ofScalars, hrad2_eq]
      rwa [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ radius / 2)] at hnC
    · intro y hy
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hrad2_pos)] at hy
      have hy_lt : ‖y‖ < radius := by
        have : (rad2 : ℝ) = radius / 2 := rfl
        linarith
      have hs := hasSum_homogPoly_small hsum hz hw hy_lt
      have hfn : (fun n : ℕ => (FormalMultilinearSeries.ofScalars ℂ (fun m => homogPoly coeff m z w) n) (fun _ => y)) =
          fun n : ℕ => homogPoly coeff n z w * y ^ n := by
        ext n
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
      rw [zero_add, hfn]
      exact hs
  have heq_ser : cauchyPowerSeries g 0 R =
      FormalMultilinearSeries.ofScalars ℂ (fun n => homogPoly coeff n z w) :=
    hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hsmall_fps.hasFPowerSeriesAt
  have ht_mem : t ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hR_pos)]
    exact ht_lt_R
  have hmain := hfps.hasSum ht_mem
  rw [heq_ser, zero_add] at hmain
  have hfn : (fun n : ℕ => (FormalMultilinearSeries.ofScalars ℂ (fun m => homogPoly coeff m z w) n) (fun _ => t)) =
      fun n : ℕ => homogPoly coeff n z w * t ^ n := by
    ext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  rwa [hfn] at hmain

lemma caratheodory_1d_bound {h : ℕ → ℂ}
    (h0 : h 0 = 1)
    (hconv : ∀ t : ℂ, ‖t‖ < 1 → Summable (fun n : ℕ => h n * t ^ n))
    (hre : ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (∑' n : ℕ, h n * t ^ n).re)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖h n‖ ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨ρ, hρ_pos, hρ_lt1, hρ_gt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 2 < ‖h n‖ * ρ ^ n := by
    have htend : Filter.Tendsto (fun r : ℝ => ‖h n‖ * r ^ n) (nhds 1) (nhds (‖h n‖ * 1 ^ n)) :=
      (continuous_const.mul (continuous_pow n)).continuousAt
    rw [one_pow, mul_one] at htend
    have hev := htend.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    let ρ : ℝ := max (1 / 2) (1 - δ / 2)
    refine ⟨ρ, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith), hδ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_lt (by norm_num) (by linarith)))]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  let u : ℂ := if h n = 0 then 1 else starRingEnd ℂ (h n) / (‖h n‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases hhn : h n = 0
    · simp [u, hhn]
    · simp [u, hhn, Complex.norm_real, norm_pos_iff.mpr hhn |>.ne']
  have hu_mul : (u * h n).re = ‖h n‖ := by
    by_cases hhn : h n = 0
    · simp [u, hhn]
    · have hne : (‖h n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hhn)
      have hmul : u * h n = (‖h n‖ : ℂ) := by
        dsimp [u]
        simp only [hhn, ↓reduceIte]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        field_simp [hne]
      rw [hmul, Complex.ofReal_re]
  have hρ_summ : Summable (fun k : ℕ => ‖h k‖ * ρ ^ k) := by
    have hs := (hconv (ρ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρ_lt1)).norm
    have hrewrite : (fun k : ℕ => ‖h k * (ρ : ℂ) ^ k‖) = fun k : ℕ => ‖h k‖ * ρ ^ k := by
      ext k
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    rwa [hrewrite] at hs
  let ε : ℝ := (‖h n‖ * ρ ^ n - 2) / 8
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have htail_tend : Filter.Tendsto (fun M : ℕ => ∑' k : ℕ, ‖h (k + M)‖ * ρ ^ (k + M))
      Filter.atTop (nhds 0) :=
    tendsto_sum_nat_add (fun k : ℕ => ‖h k‖ * ρ ^ k)
  rcases (Metric.tendsto_atTop.mp htail_tend ε hε_pos) with ⟨M, hM⟩
  let Q : ℕ := max (2 * n + 1) (M + n + 1)
  have hQ_pos : 0 < Q := by omega
  have hQ_gt_n : n < Q := by omega
  have hQM : M ≤ Q - n := by omega
  have havg_nonneg : 0 ≤ ∑ j ∈ Finset.range Q,
      (1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re) *
        (∑' k : ℕ, h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re := by
    refine Finset.sum_nonneg fun j _ => ?_
    have h1 : 0 ≤ 1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re := by
      have hle : (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re ≤
          ‖u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))‖ := Complex.re_le_norm _
      rw [norm_mul, hu_norm, norm_rootOfUnity_zpow, mul_one] at hle
      linarith
    have h2 : 0 ≤ (∑' k : ℕ, h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re := by
      refine hre ((ρ : ℂ) * (rootOfUnity Q) ^ j) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, norm_pow,
          norm_rootOfUnity, one_pow, mul_one]
      exact hρ_lt1
    exact mul_nonneg h1 h2
  have hterm_summ : ∀ j ∈ Finset.range Q,
      Summable (fun k : ℕ =>
        (1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re) *
          (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re) := by
    intro j _
    refine Summable.mul_left _ ?_
    have hs := hconv ((ρ : ℂ) * (rootOfUnity Q) ^ j) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, norm_pow,
          norm_rootOfUnity, one_pow, mul_one]
      exact hρ_lt1)
    exact Complex.reCLM.summable hs
  have hswap : ∑ j ∈ Finset.range Q,
      (1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re) *
        (∑' k : ℕ, h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re =
      ∑' k : ℕ, ∑ j ∈ Finset.range Q,
        (1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re) *
          (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re := by
    have hstep : ∀ j ∈ Finset.range Q,
        (1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re) *
          (∑' k : ℕ, h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re =
        ∑' k : ℕ, (1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re) *
          (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re := by
      intro j _
      have hs := hconv ((ρ : ℂ) * (rootOfUnity Q) ^ j) (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, norm_pow,
            norm_rootOfUnity, one_pow, mul_one]
        exact hρ_lt1)
      rw [Complex.re_tsum hs, tsum_mul_left]
    rw [Finset.sum_congr rfl hstep, Summable.tsum_finsetSum hterm_summ]
  rw [hswap] at havg_nonneg
  let F : ℕ → ℝ := fun k => ∑ j ∈ Finset.range Q,
    (1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re) *
      (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re
  have hF_summ : Summable F := summable_sum hterm_summ
  have hF_bound : ∀ k : ℕ, |F k| ≤ 2 * (Q : ℝ) * (‖h k‖ * ρ ^ k) := by
    intro k
    calc
      |F k| ≤ ∑ j ∈ Finset.range Q,
          |(1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re) *
            (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range Q, 2 * (‖h k‖ * ρ ^ k) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have ha : |1 - (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re| ≤ 2 := by
          have hre_abs : |(u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re| ≤ 1 := by
            calc |(u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re|
                ≤ ‖u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))‖ := Complex.abs_re_le_norm _
              _ = 1 := by rw [norm_mul, hu_norm, norm_rootOfUnity_zpow, mul_one]
          rw [abs_le] at hre_abs ⊢
          constructor <;> linarith
        have hb : |(h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re| ≤ ‖h k‖ * ρ ^ k := by
          calc |(h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re|
              ≤ ‖h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k‖ := Complex.abs_re_le_norm _
            _ = ‖h k‖ * ρ ^ k := by
              rw [norm_mul, norm_pow, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hρ_pos.le, norm_pow, norm_rootOfUnity, one_pow, mul_one]
        exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
      _ = 2 * (Q : ℝ) * (‖h k‖ * ρ ^ k) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hF_exact : ∀ k < Q - n, F k =
      if k = 0 then (Q : ℝ)
      else if k = n then -((Q : ℝ) / 2) * (‖h n‖ * ρ ^ n)
      else 0 := by
    intro k hk_lt
    have hre_prod : ∀ a b : ℂ, a.re * b.re = ((a * b + a * starRingEnd ℂ b) / 2).re := by
      intro a b
      simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hFk : F k = (∑ j ∈ Finset.range Q,
        (h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ (k : ℤ)) ^ j -
          (1 / 2 : ℂ) * (u * h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) ^ j +
            u * starRingEnd ℂ (h k) * (ρ : ℂ) ^ k *
              ((rootOfUnity Q) ^ (-( (k : ℤ) + (n : ℤ) ))) ^ j))).re := by
      dsimp [F]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : rootOfUnity Q ≠ 0 := by
        intro h0
        have := norm_rootOfUnity Q
        rw [h0, norm_zero] at this
        norm_num at this
      have hterm1 : (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k) =
          h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ (k : ℤ)) ^ j := by
        rw [mul_pow, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm j k]
        ring
      have hre_mul := hre_prod (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)))
        (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k)
      have hp1 : u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)) *
          (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k) =
          u * h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) ^ j := by
        rw [hterm1]
        have hzpow : (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)) * ((rootOfUnity Q) ^ (k : ℤ)) ^ j =
            ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) ^ j := by
          rw [← zpow_natCast ((rootOfUnity Q) ^ (k : ℤ)) j, ← zpow_mul, ← zpow_add₀ hne,
              ← zpow_natCast ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) j, ← zpow_mul]
          congr 1; push_cast; ring
        calc
          u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)) *
              (h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ (k : ℤ)) ^ j)
              = u * h k * (ρ : ℂ) ^ k *
                  ((rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)) * ((rootOfUnity Q) ^ (k : ℤ)) ^ j) := by ring
          _ = u * h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) ^ j := by rw [hzpow]
      have hp2 : u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)) *
          starRingEnd ℂ (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k) =
          u * starRingEnd ℂ (h k) * (ρ : ℂ) ^ k *
            ((rootOfUnity Q) ^ (-( (k : ℤ) + (n : ℤ) ))) ^ j := by
        rw [mul_pow, ← pow_mul, map_mul, map_mul, map_pow, Complex.conj_ofReal,
            conj_rootOfUnity_pow]
        have hzpow : (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)) *
            (rootOfUnity Q) ^ (-( (j * k : ℕ) : ℤ)) =
            ((rootOfUnity Q) ^ (-( (k : ℤ) + (n : ℤ) ))) ^ j := by
          rw [← zpow_add₀ hne, ← zpow_natCast _ j, ← zpow_mul]
          congr 1; push_cast; ring
        calc
          u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)) *
              (starRingEnd ℂ (h k) * ((ρ : ℂ) ^ k * (rootOfUnity Q) ^ (-( (j * k : ℕ) : ℤ))))
              = u * starRingEnd ℂ (h k) * (ρ : ℂ) ^ k *
                  ((rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ)) *
                    (rootOfUnity Q) ^ (-( (j * k : ℕ) : ℤ))) := by ring
          _ = u * starRingEnd ℂ (h k) * (ρ : ℂ) ^ k *
                ((rootOfUnity Q) ^ (-( (k : ℤ) + (n : ℤ) ))) ^ j := by rw [hzpow]
      have hre_mul' : (u * (rootOfUnity Q) ^ (-( (j * n : ℕ) : ℤ))).re *
          (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re =
          ((u * h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) ^ j +
            u * starRingEnd ℂ (h k) * (ρ : ℂ) ^ k *
              ((rootOfUnity Q) ^ (-( (k : ℤ) + (n : ℤ) ))) ^ j) / 2).re := by
        rw [hre_mul, hp1, hp2]
      have hre_sub : (1 - (u * (rootOfUnity Q) ^ (-( (j : ℤ) * (n : ℤ) ))).re) *
          (h k * ((ρ : ℂ) * (rootOfUnity Q) ^ j) ^ k).re =
          (h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ (k : ℤ)) ^ j).re -
          ((1 / 2 : ℂ) * (u * h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) ^ j +
            u * starRingEnd ℂ (h k) * (ρ : ℂ) ^ k *
              ((rootOfUnity Q) ^ (-( (k : ℤ) + (n : ℤ) ))) ^ j)).re := by
        have hcast_jn : (-( (j : ℤ) * (n : ℤ) )) = -( (j * n : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast_jn, sub_mul, one_mul, hre_mul', hterm1]
        congr 1
        have hdiv : ∀ z : ℂ, z / 2 = (1 / 2 : ℂ) * z := fun z => by ring
        rw [hdiv]
      rw [hre_sub, ← Complex.sub_re]
    rw [hFk]
    have hsplit_sum : ∑ j ∈ Finset.range Q,
        (h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ (k : ℤ)) ^ j -
          (1 / 2 : ℂ) * (u * h k * (ρ : ℂ) ^ k * ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) ^ j +
            u * starRingEnd ℂ (h k) * (ρ : ℂ) ^ k *
              ((rootOfUnity Q) ^ (-( (k : ℤ) + (n : ℤ) ))) ^ j)) =
        (h k * (ρ : ℂ) ^ k * ∑ j ∈ Finset.range Q, ((rootOfUnity Q) ^ (k : ℤ)) ^ j) -
        (1 / 2 : ℂ) * ((u * h k * (ρ : ℂ) ^ k * ∑ j ∈ Finset.range Q, ((rootOfUnity Q) ^ ((k : ℤ) - (n : ℤ))) ^ j) +
          (u * starRingEnd ℂ (h k) * (ρ : ℂ) ^ k * ∑ j ∈ Finset.range Q, ((rootOfUnity Q) ^ (-( (k : ℤ) + (n : ℤ) ))) ^ j)) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.mul_sum]
      · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit_sum]
    rw [sum_rootOfUnity_zpow hQ_pos, sum_rootOfUnity_zpow hQ_pos, sum_rootOfUnity_zpow hQ_pos]
    have hndiv_add : ¬ ((Q : ℤ) ∣ -((k : ℤ) + (n : ℤ))) := by
      rintro ⟨q, hq⟩
      have : 0 < (k : ℤ) + (n : ℤ) ∧ (k : ℤ) + (n : ℤ) < (Q : ℤ) := by omega
      have hq_neg : q ≤ -1 := by
        by_contra h
        have : 0 ≤ q := by omega
        have : 0 ≤ (Q : ℤ) * q := by nlinarith
        omega
      have : (Q : ℤ) * q ≤ -(Q : ℤ) := by nlinarith
      omega
    have hdiv_k : ((Q : ℤ) ∣ (k : ℤ)) ↔ k = 0 := by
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
      · rintro rfl; exact dvd_zero _
    have hdiv_kn : ((Q : ℤ) ∣ (k : ℤ) - (n : ℤ)) ↔ k = n := by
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
      · rintro rfl; simp
    simp only [hndiv_add, hdiv_k, hdiv_kn, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      have hne0 : (0 : ℕ) ≠ n := by omega
      simp [hne0, h0]
    · by_cases hkn : k = n
      · subst hkn
        simp only [hk0, ↓reduceIte, mul_zero, zero_sub, add_zero]
        have hre_uh : ((1 / 2 : ℂ) * (u * h k * (ρ : ℂ) ^ k * (Q : ℂ))).re =
            ((Q : ℝ) / 2) * (‖h k‖ * ρ ^ k) := by
          have h1 : (1 / 2 : ℂ) * (u * h k * (ρ : ℂ) ^ k * (Q : ℂ)) =
              (u * h k) * ((((Q : ℝ) / 2 * ρ ^ k : ℝ) : ℂ)) := by
            push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hu_mul]
          ring
        rw [Complex.neg_re, hre_uh]
        ring
      · simp [hk0, hkn]
  have hsplit := hF_summ.sum_add_tsum_nat_add (Q - n)
  have hhead : ∑ k ∈ Finset.range (Q - n), F k = (Q : ℝ) - ((Q : ℝ) / 2) * (‖h n‖ * ρ ^ n) := by
    have h0_mem : 0 ∈ Finset.range (Q - n) := Finset.mem_range.mpr (by omega)
    have hn_mem : n ∈ Finset.range (Q - n) := Finset.mem_range.mpr (by omega)
    have hrew : ∑ k ∈ Finset.range (Q - n), F k =
        ∑ k ∈ Finset.range (Q - n),
          (if k = 0 then (Q : ℝ) else if k = n then -((Q : ℝ) / 2) * (‖h n‖ * ρ ^ n) else 0) :=
      Finset.sum_congr rfl fun k hk => hF_exact k (Finset.mem_range.mp hk)
    rw [hrew]
    have hne : n ≠ 0 := by omega
    rw [← Finset.add_sum_erase _ _ h0_mem]
    simp only [↓reduceIte]
    have hn_mem' : n ∈ (Finset.range (Q - n)).erase 0 := Finset.mem_erase.mpr ⟨hne, hn_mem⟩
    have hsum_er : ∑ k ∈ (Finset.range (Q - n)).erase 0,
        (if k = 0 then (Q : ℝ) else if k = n then -((Q : ℝ) / 2) * (‖h n‖ * ρ ^ n) else 0) =
        -((Q : ℝ) / 2) * (‖h n‖ * ρ ^ n) := by
      rw [Finset.sum_eq_single n]
      · simp [hne]
      · intro k hk hkn
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        simp [hk0, hkn]
      · intro hnot; exact False.elim (hnot hn_mem')
    rw [hsum_er]
    ring
  have htail_le : ∑' k : ℕ, F (k + (Q - n)) ≤ 2 * (Q : ℝ) * ε := by
    have hts1 : Summable (fun k : ℕ => F (k + (Q - n))) :=
      (summable_nat_add_iff (Q - n)).mpr hF_summ
    have hts2 : Summable (fun k : ℕ => 2 * (Q : ℝ) * (‖h (k + (Q - n))‖ * ρ ^ (k + (Q - n)))) :=
      ((summable_nat_add_iff (Q - n)).mpr hρ_summ).mul_left _
    have hle1 : ∑' k : ℕ, F (k + (Q - n)) ≤
        ∑' k : ℕ, 2 * (Q : ℝ) * (‖h (k + (Q - n))‖ * ρ ^ (k + (Q - n))) :=
      Summable.tsum_le_tsum (fun k => (le_abs_self _).trans (hF_bound (k + (Q - n)))) hts1 hts2
    rw [tsum_mul_left] at hle1
    have hM_val := hM (Q - n) hQM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hM_val
    have hQ_nonneg : (0 : ℝ) ≤ 2 * (Q : ℝ) := by positivity
    exact hle1.trans (mul_le_mul_of_nonneg_left hM_val.le hQ_nonneg)
  have hQ_posR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  have htot : (Q : ℝ) - ((Q : ℝ) / 2) * (‖h n‖ * ρ ^ n) + 2 * (Q : ℝ) * ε ≥ 0 := by
    linarith [havg_nonneg, hsplit, hhead, htail_le]
  have hcontr : (Q : ℝ) * (1 - ‖h n‖ * ρ ^ n / 2 + 2 * ε) < 0 := by
    have hneg : 1 - ‖h n‖ * ρ ^ n / 2 + 2 * ε < 0 := by dsimp [ε]; linarith
    exact mul_neg_of_pos_of_neg hQ_posR hneg
  linarith

end Optim.BohrRadius
