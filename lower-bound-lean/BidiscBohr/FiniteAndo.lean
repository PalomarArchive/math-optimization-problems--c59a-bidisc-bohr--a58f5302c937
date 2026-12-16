module

public import BidiscBohr.RootsOfUnity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import BidiscBohr.SliceCaratheodory

@[expose] public section

namespace Optim.BohrRadius

open scoped Matrix ComplexOrder

abbrev Vec (N : ℕ) := Fin N → ℂ

def vecInner {N : ℕ} (u v : Vec N) : ℂ :=
  ∑ i : Fin N, starRingEnd ℂ (u i) * v i

noncomputable def vecNormSq {N : ℕ} (u : Vec N) : ℝ :=
  ∑ i : Fin N, ‖u i‖ ^ 2

lemma vecInner_self_re {N : ℕ} (u : Vec N) : (vecInner u u).re = vecNormSq u := by
  unfold vecInner vecNormSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma vecInner_mulVec_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (u v : Vec N) :
    vecInner (A *ᵥ u) v = vecInner u (Aᴴ *ᵥ v) := by
  unfold vecInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

noncomputable def psdSqrt {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) :
    Matrix (Fin N) (Fin N) ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
    Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) *
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ

lemma psdSqrt_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).IsHermitian := by
  unfold psdSqrt Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma psdSqrt_mul_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) :
    psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  let U : Matrix (Fin N) (Fin N) ℂ := hA.isHermitian.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hdiag : Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) *
      Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  calc
    U * Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by rw [hdiag]
    _ = A := by
          have hspec := hA.isHermitian.spectral_theorem
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
            RCLike.ofReal_eq_complex_ofReal] using hspec.symm

lemma vecNormSq_mulVec_add_sqrt {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    (hT : (1 - Tᴴ * T).PosSemidef) (u : Vec N) :
    vecNormSq (T *ᵥ u) + vecNormSq (psdSqrt hT *ᵥ u) = vecNormSq u := by
  have hsq : (psdSqrt hT)ᴴ * psdSqrt hT = 1 - Tᴴ * T := by
    rw [(psdSqrt_isHermitian hT).eq, psdSqrt_mul_self hT]
  have h1 : vecInner (T *ᵥ u) (T *ᵥ u) + vecInner (psdSqrt hT *ᵥ u) (psdSqrt hT *ᵥ u) = vecInner u u := by
    rw [vecInner_mulVec_conjTranspose, vecInner_mulVec_conjTranspose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsq]
    unfold vecInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    ring
  have hre := congrArg Complex.re h1
  simpa [Complex.add_re, vecInner_self_re] using hre

abbrev PairVec (N : ℕ) := Vec N × Vec N
abbrev QuadVec (N : ℕ) := PairVec N × PairVec N

def pairInner {N : ℕ} (x y : PairVec N) : ℂ :=
  vecInner x.1 y.1 + vecInner x.2 y.2

def quadInner {N : ℕ} (x y : QuadVec N) : ℂ :=
  pairInner x.1 y.1 + pairInner x.2 y.2

def quadToEuclid (N : ℕ) : QuadVec N ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin N) where
  toFun q := WithLp.toLp 2 fun p =>
    match p.1 with
    | ⟨0, _⟩ => q.1.1 p.2
    | ⟨1, _⟩ => q.1.2 p.2
    | ⟨2, _⟩ => q.2.1 p.2
    | ⟨3, _⟩ => q.2.2 p.2
  invFun e :=
    (((fun i => e.ofLp (0, i)), (fun i => e.ofLp (1, i))), ((fun i => e.ofLp (2, i)), (fun i => e.ofLp (3, i))))
  map_add' _ _ := by
    ext ⟨k, i⟩
    fin_cases k <;> rfl
  map_smul' _ _ := by
    ext ⟨k, i⟩
    fin_cases k <;> rfl
  left_inv q := by
    rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl
  right_inv e := by
    ext ⟨k, i⟩
    fin_cases k <;> rfl

lemma inner_quadToEuclid {N : ℕ} (x y : QuadVec N) :
    @inner ℂ (EuclideanSpace ℂ (Fin 4 × Fin N)) _ (quadToEuclid N x) (quadToEuclid N y) =
      quadInner x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct quadInner pairInner vecInner
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Pi.star_apply, RCLike.star_def, quadToEuclid, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  simp_rw [mul_comm _ (starRingEnd ℂ _)]
  ring

lemma exists_ando_unitary {N : ℕ} (T₁ T₂ : Matrix (Fin N) (Fin N) ℂ)
    (hcomm : T₁ * T₂ = T₂ * T₁)
    (h1 : (1 - T₁ᴴ * T₁).PosSemidef) (h2 : (1 - T₂ᴴ * T₂).PosSemidef) :
    ∃ W : QuadVec N ≃ₗ[ℂ] QuadVec N,
      (∀ x y : QuadVec N, quadInner (W x) (W y) = quadInner x y) ∧
      (∀ h : Vec N,
        W (((psdSqrt h1 *ᵥ (T₂ *ᵥ h)), 0), ((psdSqrt h2 *ᵥ h), 0)) =
          (((psdSqrt h2 *ᵥ (T₁ *ᵥ h)), 0), ((psdSqrt h1 *ᵥ h), 0))) := by
  let E := EuclideanSpace ℂ (Fin 4 × Fin N)
  let A₀ : Vec N →ₗ[ℂ] QuadVec N :=
    { toFun := fun h => (((psdSqrt h1 *ᵥ (T₂ *ᵥ h)), 0), ((psdSqrt h2 *ᵥ h), 0))
      map_add' := fun x y => by simp only [Prod.mk_add_mk, Matrix.mulVec_add, add_zero]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Prod.smul_mk, Matrix.mulVec_smul, smul_zero] }
  let B₀ : Vec N →ₗ[ℂ] QuadVec N :=
    { toFun := fun h => (((psdSqrt h2 *ᵥ (T₁ *ᵥ h)), 0), ((psdSqrt h1 *ᵥ h), 0))
      map_add' := fun x y => by simp only [Prod.mk_add_mk, Matrix.mulVec_add, add_zero]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Prod.smul_mk, Matrix.mulVec_smul, smul_zero] }
  let A : Vec N →ₗ[ℂ] E := (quadToEuclid N).toLinearMap.comp A₀
  let B : Vec N →ₗ[ℂ] E := (quadToEuclid N).toLinearMap.comp B₀
  have hnorm_eq : ∀ h : Vec N, ‖A h‖ = ‖B h‖ := by
    intro h
    have h0norm : vecNormSq (0 : Vec N) = 0 := by simp [vecNormSq]
    have hsqA : ‖A h‖ ^ 2 = vecNormSq h - vecNormSq ((T₁ * T₂) *ᵥ h) := by
      have hre : ‖A h‖ ^ 2 = (@inner ℂ E _ (A h) (A h)).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (A h)).symm
      rw [hre]
      dsimp [A, A₀]
      rw [inner_quadToEuclid]
      unfold quadInner pairInner
      dsimp only
      simp only [Complex.add_re, vecInner_self_re, h0norm, add_zero]
      have ha1 := vecNormSq_mulVec_add_sqrt T₁ h1 (T₂ *ᵥ h)
      have ha2 := vecNormSq_mulVec_add_sqrt T₂ h2 h
      simp only [Matrix.mulVec_mulVec] at ha1 ⊢
      linarith
    have hsqB : ‖B h‖ ^ 2 = vecNormSq h - vecNormSq ((T₂ * T₁) *ᵥ h) := by
      have hre : ‖B h‖ ^ 2 = (@inner ℂ E _ (B h) (B h)).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (B h)).symm
      rw [hre]
      dsimp [B, B₀]
      rw [inner_quadToEuclid]
      unfold quadInner pairInner
      dsimp only
      simp only [Complex.add_re, vecInner_self_re, h0norm, add_zero]
      have hb1 := vecNormSq_mulVec_add_sqrt T₂ h2 (T₁ *ᵥ h)
      have hb2 := vecNormSq_mulVec_add_sqrt T₁ h1 h
      simp only [Matrix.mulVec_mulVec] at hb1 ⊢
      linarith
    have hsq : ‖A h‖ ^ 2 = ‖B h‖ ^ 2 := by rw [hsqA, hsqB, hcomm]
    nlinarith [norm_nonneg (A h), norm_nonneg (B h)]
  let U : Submodule ℂ E := LinearMap.range A
  let V : Submodule ℂ E := LinearMap.range B
  have hker : LinearMap.ker A = LinearMap.ker B := by
    ext h
    simp only [LinearMap.mem_ker]
    constructor <;> intro hh <;> rw [← norm_eq_zero] at hh ⊢
    · rwa [← hnorm_eq]
    · rwa [hnorm_eq]
  have hAB_eq : ∀ h₁ h₂ : Vec N, A h₁ = A h₂ → B h₁ = B h₂ := by
    intro h₁ h₂ heq
    have hsub : h₁ - h₂ ∈ LinearMap.ker A := by
      rw [LinearMap.mem_ker, map_sub, heq, sub_self]
    rw [hker, LinearMap.mem_ker, map_sub] at hsub
    exact sub_eq_zero.mp hsub
  let fUV : U →ₗᵢ[ℂ] V :=
    { toFun := fun u =>
        ⟨B (Classical.choose u.2), ⟨Classical.choose u.2, rfl⟩⟩
      map_add' := fun u₁ u₂ => by
        apply Subtype.ext
        have h₁ : A (Classical.choose u₁.2) = u₁ := Classical.choose_spec u₁.2
        have h₂ : A (Classical.choose u₂.2) = u₂ := Classical.choose_spec u₂.2
        have h₁₂ : A (Classical.choose (u₁ + u₂).2) = (u₁ : E) + (u₂ : E) :=
          Classical.choose_spec (u₁ + u₂).2
        have hAeq : A (Classical.choose (u₁ + u₂).2) = A (Classical.choose u₁.2 + Classical.choose u₂.2) := by
          rw [map_add, h₁, h₂, h₁₂]
        have hBeq := hAB_eq _ _ hAeq
        simpa [map_add] using hBeq
      map_smul' := fun c u => by
        apply Subtype.ext
        have h₁ : A (Classical.choose u.2) = u := Classical.choose_spec u.2
        have hc : A (Classical.choose (c • u).2) = c • (u : E) := Classical.choose_spec (c • u).2
        have hAeq : A (Classical.choose (c • u).2) = A (c • Classical.choose u.2) := by
          rw [map_smul, h₁, hc]
        have hBeq := hAB_eq _ _ hAeq
        simpa [map_smul] using hBeq
      norm_map' := fun u => by
        have hu : A (Classical.choose u.2) = (u : E) := Classical.choose_spec u.2
        change ‖B (Classical.choose u.2)‖ = ‖(u : E)‖
        rw [← hnorm_eq (Classical.choose u.2), hu] }
  have hfUV_surj : Function.Surjective fUV := by
    rintro ⟨_, ⟨h, rfl⟩⟩
    refine ⟨⟨A h, ⟨h, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    have hc : A (Classical.choose (⟨h, rfl⟩ : A h ∈ U)) = A h :=
      Classical.choose_spec (⟨h, rfl⟩ : A h ∈ U)
    exact hAB_eq _ _ hc
  let eUV : U ≃ₗᵢ[ℂ] V := LinearIsometryEquiv.ofSurjective fUV hfUV_surj
  have hdim_UV : Module.finrank ℂ U = Module.finrank ℂ V := eUV.toLinearEquiv.finrank_eq
  have hdim_orth : Module.finrank ℂ Uᗮ = Module.finrank ℂ Vᗮ := by
    have hU := Submodule.finrank_add_finrank_orthogonal U
    have hV := Submodule.finrank_add_finrank_orthogonal V
    omega
  let bU := stdOrthonormalBasis ℂ Uᗮ
  let bV := stdOrthonormalBasis ℂ Vᗮ
  let eOrth : Uᗮ ≃ₗᵢ[ℂ] Vᗮ :=
    (bU.reindex (finCongr hdim_orth)).repr.trans bV.repr.symm
  let toF : E →ₗᵢ[ℂ] E :=
    { toFun := fun x => (eUV (U.orthogonalProjectionOnto x) : E) + (eOrth (Uᗮ.orthogonalProjectionOnto x) : E)
      map_add' := fun x y => by simp only [map_add, Submodule.coe_add]; abel
      map_smul' := fun c x => by simp only [map_smul, Submodule.coe_smul, smul_add, RingHom.id_apply]
      norm_map' := fun x => by
        have hx : x = (U.orthogonalProjectionOnto x : E) + (Uᗮ.orthogonalProjectionOnto x : E) := by
          rw [U.orthogonalProjectionOnto_orthogonal x]
          change x = U.starProjection x + (x - U.starProjection x)
          abel
        have horth1 : @inner ℂ E _ (U.orthogonalProjectionOnto x : E) (Uᗮ.orthogonalProjectionOnto x : E) = 0 :=
          Submodule.inner_right_of_mem_orthogonal (U.orthogonalProjectionOnto x).2 (Uᗮ.orthogonalProjectionOnto x).2
        have horth2 : @inner ℂ E _ (eUV (U.orthogonalProjectionOnto x) : E) (eOrth (Uᗮ.orthogonalProjectionOnto x) : E) = 0 :=
          Submodule.inner_right_of_mem_orthogonal (eUV (U.orthogonalProjectionOnto x)).2 (eOrth (Uᗮ.orthogonalProjectionOnto x)).2
        have hsq1 : ‖(eUV (U.orthogonalProjectionOnto x) : E) + (eOrth (Uᗮ.orthogonalProjectionOnto x) : E)‖ ^ 2 =
            ‖eUV (U.orthogonalProjectionOnto x)‖ ^ 2 + ‖eOrth (Uᗮ.orthogonalProjectionOnto x)‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), horth2, map_zero, mul_zero, add_zero]
          rfl
        have hsq2 : ‖x‖ ^ 2 = ‖U.orthogonalProjectionOnto x‖ ^ 2 + ‖Uᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
          conv_lhs => rw [hx]
          rw [norm_add_sq (𝕜 := ℂ), horth1, map_zero, mul_zero, add_zero]
          rfl
        have hsq : ‖(eUV (U.orthogonalProjectionOnto x) : E) + (eOrth (Uᗮ.orthogonalProjectionOnto x) : E)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [hsq1, hsq2, eUV.norm_map, eOrth.norm_map]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let eE : E ≃ₗᵢ[ℂ] E :=
    LinearIsometryEquiv.ofSurjective toF
      (LinearMap.injective_iff_surjective.mp toF.injective)
  let W : QuadVec N ≃ₗ[ℂ] QuadVec N :=
    (quadToEuclid N).trans (eE.toLinearEquiv.trans (quadToEuclid N).symm)
  refine ⟨W, ?_, ?_⟩
  · intro x y
    rw [← inner_quadToEuclid, ← inner_quadToEuclid]
    simp [W, eE.inner_map_map]
  · intro h
    have hmem : A h ∈ U := ⟨h, rfl⟩
    have hproj1 : U.orthogonalProjectionOnto (A h) = ⟨A h, hmem⟩ :=
      U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A h, hmem⟩
    have hproj2 : Uᗮ.orthogonalProjectionOnto (A h) = 0 := by
      apply Subtype.ext
      rw [U.orthogonalProjectionOnto_orthogonal (A h)]
      change A h - (U.orthogonalProjectionOnto (A h) : E) = 0
      rw [hproj1, sub_self]
    have heE_Ah : eE (A h) = B h := by
      change (eUV (U.orthogonalProjectionOnto (A h)) : E) + (eOrth (Uᗮ.orthogonalProjectionOnto (A h)) : E) = B h
      rw [hproj1, hproj2, map_zero]
      simp only [ZeroMemClass.coe_zero, add_zero]
      change B (Classical.choose hmem) = B h
      exact hAB_eq _ _ (Classical.choose_spec hmem)
    have hW : quadToEuclid N (W (((psdSqrt h1 *ᵥ (T₂ *ᵥ h)), 0), ((psdSqrt h2 *ᵥ h), 0))) =
        quadToEuclid N (((psdSqrt h2 *ᵥ (T₁ *ᵥ h)), 0), ((psdSqrt h1 *ᵥ h), 0)) := by
      simpa [W, A, A₀, B, B₀] using heE_Ah
    exact (quadToEuclid N).injective hW

end Optim.BohrRadius
