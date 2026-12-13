module

public import BidiscBohr.CertFinalBridge
public import BidiscBohr.Cert.AssemblyCheck

@[expose] public section

namespace Optim.BohrRadius

private def mkRepCubeCert (k : Fin 88) (R : ℕ) (hR : R ≤ 91)
    (Au Bu : List (List ℕ)) (sA sB Acols Bcols : List ℕ)
    (Hu Epos Eneg : List (List ℕ)) (dP dQ : List ℕ)
    (hcore : (checkMatRowsBound R certM30 certN Au sA &&
      checkMatRowsBound R certM30 certN Bu sB &&
      eqNatList (packColsFromRows R Au) Acols &&
      eqNatList (packColsFromRows R Bu) Bcols &&
      checkHMat k.val (cubeRHalfList.getD k.val 0) Hu &&
      checkCubeErrNorms k.val dP dQ Epos Eneg) = true)
    (hAB : checkCubeABRows R Bcols (packW76 sB) Au sA Epos Eneg Hu (extractShift0Mat Hu) = true) :
    CubeCert k :=
  have hparts : checkMatRowsBound R certM30 certN Au sA = true ∧
      checkMatRowsBound R certM30 certN Bu sB = true ∧
      eqNatList (packColsFromRows R Au) Acols = true ∧
      eqNatList (packColsFromRows R Bu) Bcols = true ∧
      checkHMat k.val (cubeRHalfList.getD k.val 0) Hu = true ∧
      checkCubeErrNorms k.val dP dQ Epos Eneg = true := by
    simp only [Bool.and_eq_true] at hcore
    rcases hcore with ⟨⟨⟨⟨⟨hA, hB⟩, hAc⟩, hBc⟩, hH⟩, hErr⟩
    exact ⟨hA, hB, hAc, hBc, hH, hErr⟩
  have hHspec : Hu.length = 91 ∧ (∀ r ∈ Hu, r.length = 91) ∧
      (∀ j < 91, (Hu.getD 0 []).getD j 0 = certOH) ∧
      (∀ i < 91, (Hu.getD i []).getD 0 0 = if i = k.val + 3 then certOH + rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0 else certOH) ∧
      (∀ i < 91, ∀ j < 91, (Hu.getD i []).getD j 0 < certM63) := by
    have hdeg : (mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2 ≤ 12 :=
      (mons91_bij _ _).mpr ⟨⟨k.val + 3, by omega⟩, rfl⟩
    have hrH_lt : cubeRHalfList.getD k.val 0 < certOH := by
      rw [cubeRHalfList_eq k]; exact rHalfIntList_lt_certOH _ hdeg
    rcases checkHMat_spec hrH_lt hparts.2.2.2.2.1 with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun i hi => by rw [h4 i hi, cubeRHalfList_eq k], h5⟩
  { R := R, hR := hR, Au := Au, Bu := Bu, sA := sA, sB := sB,
    Acols := Acols, Bcols := Bcols, Hu := Hu, Epos := Epos, Eneg := Eneg, dP := dP, dQ := dQ,
    hA := hparts.1, hB := hparts.2.1, hAc := hparts.2.2.1, hBc := hparts.2.2.2.1,
    hH_len := hHspec.1, hH_rlen := hHspec.2.1, hH_row0 := hHspec.2.2.1,
    hH_col0 := hHspec.2.2.2.1, hH_lt := hHspec.2.2.2.2,
    hErr := hparts.2.2.2.2.2, hAB := hAB }

private def mkSelfCubeCert (k : Fin 88) (R : ℕ) (hR : R ≤ 91)
    (Au Bu : List (List ℕ)) (sA sB Acols Bcols : List ℕ)
    (Hu Epos Eneg : List (List ℕ)) (dP dQ : List ℕ)
    (hcore : (checkMatRowsBound R certM30 certN Au sA &&
      checkMatRowsBound R certM30 certN Bu sB &&
      eqNatList (packColsFromRows R Au) Acols &&
      eqNatList (packColsFromRows R Bu) Bcols &&
      checkHMat k.val (cubeRHalfList.getD k.val 0) Hu &&
      eqMatNat (swapMat91 Hu) Hu &&
      checkCubeErrNorms k.val dP dQ Epos Eneg) = true)
    (hAB : checkCubeABRows R Bcols (packW76 sB) Au sA Epos Eneg Hu (extractShift0Mat Hu) = true) :
    CubeCert k :=
  have hparts : checkMatRowsBound R certM30 certN Au sA = true ∧
      checkMatRowsBound R certM30 certN Bu sB = true ∧
      eqNatList (packColsFromRows R Au) Acols = true ∧
      eqNatList (packColsFromRows R Bu) Bcols = true ∧
      checkHMat k.val (cubeRHalfList.getD k.val 0) Hu = true ∧
      checkCubeErrNorms k.val dP dQ Epos Eneg = true := by
    simp only [Bool.and_eq_true] at hcore
    rcases hcore with ⟨⟨⟨⟨⟨⟨hA, hB⟩, hAc⟩, hBc⟩, hH⟩, _⟩, hErr⟩
    exact ⟨hA, hB, hAc, hBc, hH, hErr⟩
  have hHspec : Hu.length = 91 ∧ (∀ r ∈ Hu, r.length = 91) ∧
      (∀ j < 91, (Hu.getD 0 []).getD j 0 = certOH) ∧
      (∀ i < 91, (Hu.getD i []).getD 0 0 = if i = k.val + 3 then certOH + rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0 else certOH) ∧
      (∀ i < 91, ∀ j < 91, (Hu.getD i []).getD j 0 < certM63) := by
    have hdeg : (mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2 ≤ 12 :=
      (mons91_bij _ _).mpr ⟨⟨k.val + 3, by omega⟩, rfl⟩
    have hrH_lt : cubeRHalfList.getD k.val 0 < certOH := by
      rw [cubeRHalfList_eq k]; exact rHalfIntList_lt_certOH _ hdeg
    rcases checkHMat_spec hrH_lt hparts.2.2.2.2.1 with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun i hi => by rw [h4 i hi, cubeRHalfList_eq k], h5⟩
  { R := R, hR := hR, Au := Au, Bu := Bu, sA := sA, sB := sB,
    Acols := Acols, Bcols := Bcols, Hu := Hu, Epos := Epos, Eneg := Eneg, dP := dP, dQ := dQ,
    hA := hparts.1, hB := hparts.2.1, hAc := hparts.2.2.1, hBc := hparts.2.2.2.1,
    hH_len := hHspec.1, hH_rlen := hHspec.2.1, hH_row0 := hHspec.2.2.1,
    hH_col0 := hHspec.2.2.2.1, hH_lt := hHspec.2.2.2.2,
    hErr := hparts.2.2.2.2.2, hAB := hAB }

private def mkSwapCubeCert (k sk : Fin 88)
    (hsk : swap91 ⟨k.val + 3, by omega⟩ = ⟨sk.val + 3, by omega⟩)
    (Hu_rep : List (List ℕ)) (rep : CubeCert k) (hHu : rep.Hu = Hu_rep)
    (R : ℕ) (hR : R ≤ 91)
    (Au Bu : List (List ℕ)) (sA sB Acols Bcols : List ℕ)
    (Epos Eneg : List (List ℕ)) (dP dQ : List ℕ)
    (hcore : (checkMatRowsBound R certM30 certN Au sA &&
      checkMatRowsBound R certM30 certN Bu sB &&
      eqNatList (packColsFromRows R Au) Acols &&
      eqNatList (packColsFromRows R Bu) Bcols &&
      checkCubeErrNorms sk.val dP dQ Epos Eneg) = true)
    (hAB : checkCubeABRows R Bcols (packW76 sB) Au sA Epos Eneg (swapMat91 Hu_rep) (extractShift0Mat (swapMat91 Hu_rep)) = true) :
    CubeCert sk :=
  have hparts : checkMatRowsBound R certM30 certN Au sA = true ∧
      checkMatRowsBound R certM30 certN Bu sB = true ∧
      eqNatList (packColsFromRows R Au) Acols = true ∧
      eqNatList (packColsFromRows R Bu) Bcols = true ∧
      checkCubeErrNorms sk.val dP dQ Epos Eneg = true := by
    simp only [Bool.and_eq_true] at hcore
    rcases hcore with ⟨⟨⟨⟨hA, hB⟩, hAc⟩, hBc⟩, hErr⟩
    exact ⟨hA, hB, hAc, hBc, hErr⟩
  have hHspec : (swapMat91 Hu_rep).length = 91 ∧ (∀ r ∈ swapMat91 Hu_rep, r.length = 91) ∧
      (∀ j < 91, ((swapMat91 Hu_rep).getD 0 []).getD j 0 = certOH) ∧
      (∀ i < 91, ((swapMat91 Hu_rep).getD i []).getD 0 0 = if i = sk.val + 3 then certOH + rHalfIntList.getD ((mons91 ⟨sk.val + 3, by omega⟩).1 + (mons91 ⟨sk.val + 3, by omega⟩).2) 0 else certOH) ∧
      (∀ i < 91, ∀ j < 91, ((swapMat91 Hu_rep).getD i []).getD j 0 < certM63) := by
    have h1 := rep.hH_len; have h2 := rep.hH_rlen; have h3 := rep.hH_row0; have h4 := rep.hH_col0; have h5 := rep.hH_lt
    rw [hHu] at h1 h2 h3 h4 h5
    exact swapMat91_H_props hsk h1 h2 h3 h4 h5
  { R := R, hR := hR, Au := Au, Bu := Bu, sA := sA, sB := sB,
    Acols := Acols, Bcols := Bcols, Hu := swapMat91 Hu_rep, Epos := Epos, Eneg := Eneg, dP := dP, dQ := dQ,
    hA := hparts.1, hB := hparts.2.1, hAc := hparts.2.2.1, hBc := hparts.2.2.2.1,
    hH_len := hHspec.1, hH_rlen := hHspec.2.1, hH_row0 := hHspec.2.2.1,
    hH_col0 := hHspec.2.2.2.1, hH_lt := hHspec.2.2.2.2,
    hErr := hparts.2.2.2.2, hAB := hAB }

private def cubeCert_0 : CubeCert ⟨0, by omega⟩ := mkRepCubeCert ⟨0, by omega⟩ Cert.Shard00.R_0 (by decide) Cert.Shard00.Au_0 Cert.Shard00.Bu_0 Cert.Shard00.sA_0 Cert.Shard00.sB_0 Cert.Shard00.Acols_0 Cert.Shard00.Bcols_0 Cert.Shard00.Hu_0 Cert.Shard00.Epos_0 Cert.Shard00.Eneg_0 Cert.Shard00.dP_0 Cert.Shard00.dQ_0 Cert.Shard00.ok_core_0 Cert.Shard00.ok_AB_0
private def cubeCert_1 : CubeCert ⟨1, by omega⟩ := mkSelfCubeCert ⟨1, by omega⟩ Cert.Shard20.R_1 (by decide) Cert.Shard20.Au_1 Cert.Shard20.Bu_1 Cert.Shard20.sA_1 Cert.Shard20.sB_1 Cert.Shard20.Acols_1 Cert.Shard20.Bcols_1 Cert.Shard20.Hu_1 Cert.Shard20.Epos_1 Cert.Shard20.Eneg_1 Cert.Shard20.dP_1 Cert.Shard20.dQ_1 Cert.Shard20.ok_core_1 Cert.Shard20.ok_AB_1
private def cubeCert_2 : CubeCert ⟨2, by omega⟩ := mkSwapCubeCert ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) Cert.Shard00.Hu_0 cubeCert_0 rfl Cert.Shard00.R_2 (by decide) Cert.Shard00.Au_2 Cert.Shard00.Bu_2 Cert.Shard00.sA_2 Cert.Shard00.sB_2 Cert.Shard00.Acols_2 Cert.Shard00.Bcols_2 Cert.Shard00.Epos_2 Cert.Shard00.Eneg_2 Cert.Shard00.dP_2 Cert.Shard00.dQ_2 Cert.Shard00.ok_core_2 Cert.Shard00.ok_AB_2
private def cubeCert_3 : CubeCert ⟨3, by omega⟩ := mkRepCubeCert ⟨3, by omega⟩ Cert.Shard00.R_3 (by decide) Cert.Shard00.Au_3 Cert.Shard00.Bu_3 Cert.Shard00.sA_3 Cert.Shard00.sB_3 Cert.Shard00.Acols_3 Cert.Shard00.Bcols_3 Cert.Shard00.Hu_3 Cert.Shard00.Epos_3 Cert.Shard00.Eneg_3 Cert.Shard00.dP_3 Cert.Shard00.dQ_3 Cert.Shard00.ok_core_3 Cert.Shard00.ok_AB_3
private def cubeCert_4 : CubeCert ⟨4, by omega⟩ := mkRepCubeCert ⟨4, by omega⟩ Cert.Shard01.R_4 (by decide) Cert.Shard01.Au_4 Cert.Shard01.Bu_4 Cert.Shard01.sA_4 Cert.Shard01.sB_4 Cert.Shard01.Acols_4 Cert.Shard01.Bcols_4 Cert.Shard01.Hu_4 Cert.Shard01.Epos_4 Cert.Shard01.Eneg_4 Cert.Shard01.dP_4 Cert.Shard01.dQ_4 Cert.Shard01.ok_core_4 Cert.Shard01.ok_AB_4
private def cubeCert_5 : CubeCert ⟨5, by omega⟩ := mkSwapCubeCert ⟨4, by omega⟩ ⟨5, by omega⟩ (by decide) Cert.Shard01.Hu_4 cubeCert_4 rfl Cert.Shard01.R_5 (by decide) Cert.Shard01.Au_5 Cert.Shard01.Bu_5 Cert.Shard01.sA_5 Cert.Shard01.sB_5 Cert.Shard01.Acols_5 Cert.Shard01.Bcols_5 Cert.Shard01.Epos_5 Cert.Shard01.Eneg_5 Cert.Shard01.dP_5 Cert.Shard01.dQ_5 Cert.Shard01.ok_core_5 Cert.Shard01.ok_AB_5
private def cubeCert_6 : CubeCert ⟨6, by omega⟩ := mkSwapCubeCert ⟨3, by omega⟩ ⟨6, by omega⟩ (by decide) Cert.Shard00.Hu_3 cubeCert_3 rfl Cert.Shard00.R_6 (by decide) Cert.Shard00.Au_6 Cert.Shard00.Bu_6 Cert.Shard00.sA_6 Cert.Shard00.sB_6 Cert.Shard00.Acols_6 Cert.Shard00.Bcols_6 Cert.Shard00.Epos_6 Cert.Shard00.Eneg_6 Cert.Shard00.dP_6 Cert.Shard00.dQ_6 Cert.Shard00.ok_core_6 Cert.Shard00.ok_AB_6
private def cubeCert_7 : CubeCert ⟨7, by omega⟩ := mkRepCubeCert ⟨7, by omega⟩ Cert.Shard01.R_7 (by decide) Cert.Shard01.Au_7 Cert.Shard01.Bu_7 Cert.Shard01.sA_7 Cert.Shard01.sB_7 Cert.Shard01.Acols_7 Cert.Shard01.Bcols_7 Cert.Shard01.Hu_7 Cert.Shard01.Epos_7 Cert.Shard01.Eneg_7 Cert.Shard01.dP_7 Cert.Shard01.dQ_7 Cert.Shard01.ok_core_7 Cert.Shard01.ok_AB_7
private def cubeCert_8 : CubeCert ⟨8, by omega⟩ := mkRepCubeCert ⟨8, by omega⟩ Cert.Shard02.R_8 (by decide) Cert.Shard02.Au_8 Cert.Shard02.Bu_8 Cert.Shard02.sA_8 Cert.Shard02.sB_8 Cert.Shard02.Acols_8 Cert.Shard02.Bcols_8 Cert.Shard02.Hu_8 Cert.Shard02.Epos_8 Cert.Shard02.Eneg_8 Cert.Shard02.dP_8 Cert.Shard02.dQ_8 Cert.Shard02.ok_core_8 Cert.Shard02.ok_AB_8
private def cubeCert_9 : CubeCert ⟨9, by omega⟩ := mkSelfCubeCert ⟨9, by omega⟩ Cert.Shard20.R_9 (by decide) Cert.Shard20.Au_9 Cert.Shard20.Bu_9 Cert.Shard20.sA_9 Cert.Shard20.sB_9 Cert.Shard20.Acols_9 Cert.Shard20.Bcols_9 Cert.Shard20.Hu_9 Cert.Shard20.Epos_9 Cert.Shard20.Eneg_9 Cert.Shard20.dP_9 Cert.Shard20.dQ_9 Cert.Shard20.ok_core_9 Cert.Shard20.ok_AB_9
private def cubeCert_10 : CubeCert ⟨10, by omega⟩ := mkSwapCubeCert ⟨8, by omega⟩ ⟨10, by omega⟩ (by decide) Cert.Shard02.Hu_8 cubeCert_8 rfl Cert.Shard02.R_10 (by decide) Cert.Shard02.Au_10 Cert.Shard02.Bu_10 Cert.Shard02.sA_10 Cert.Shard02.sB_10 Cert.Shard02.Acols_10 Cert.Shard02.Bcols_10 Cert.Shard02.Epos_10 Cert.Shard02.Eneg_10 Cert.Shard02.dP_10 Cert.Shard02.dQ_10 Cert.Shard02.ok_core_10 Cert.Shard02.ok_AB_10
private def cubeCert_11 : CubeCert ⟨11, by omega⟩ := mkSwapCubeCert ⟨7, by omega⟩ ⟨11, by omega⟩ (by decide) Cert.Shard01.Hu_7 cubeCert_7 rfl Cert.Shard01.R_11 (by decide) Cert.Shard01.Au_11 Cert.Shard01.Bu_11 Cert.Shard01.sA_11 Cert.Shard01.sB_11 Cert.Shard01.Acols_11 Cert.Shard01.Bcols_11 Cert.Shard01.Epos_11 Cert.Shard01.Eneg_11 Cert.Shard01.dP_11 Cert.Shard01.dQ_11 Cert.Shard01.ok_core_11 Cert.Shard01.ok_AB_11
private def cubeCert_12 : CubeCert ⟨12, by omega⟩ := mkRepCubeCert ⟨12, by omega⟩ Cert.Shard02.R_12 (by decide) Cert.Shard02.Au_12 Cert.Shard02.Bu_12 Cert.Shard02.sA_12 Cert.Shard02.sB_12 Cert.Shard02.Acols_12 Cert.Shard02.Bcols_12 Cert.Shard02.Hu_12 Cert.Shard02.Epos_12 Cert.Shard02.Eneg_12 Cert.Shard02.dP_12 Cert.Shard02.dQ_12 Cert.Shard02.ok_core_12 Cert.Shard02.ok_AB_12
private def cubeCert_13 : CubeCert ⟨13, by omega⟩ := mkRepCubeCert ⟨13, by omega⟩ Cert.Shard03.R_13 (by decide) Cert.Shard03.Au_13 Cert.Shard03.Bu_13 Cert.Shard03.sA_13 Cert.Shard03.sB_13 Cert.Shard03.Acols_13 Cert.Shard03.Bcols_13 Cert.Shard03.Hu_13 Cert.Shard03.Epos_13 Cert.Shard03.Eneg_13 Cert.Shard03.dP_13 Cert.Shard03.dQ_13 Cert.Shard03.ok_core_13 Cert.Shard03.ok_AB_13
private def cubeCert_14 : CubeCert ⟨14, by omega⟩ := mkRepCubeCert ⟨14, by omega⟩ Cert.Shard03.R_14 (by decide) Cert.Shard03.Au_14 Cert.Shard03.Bu_14 Cert.Shard03.sA_14 Cert.Shard03.sB_14 Cert.Shard03.Acols_14 Cert.Shard03.Bcols_14 Cert.Shard03.Hu_14 Cert.Shard03.Epos_14 Cert.Shard03.Eneg_14 Cert.Shard03.dP_14 Cert.Shard03.dQ_14 Cert.Shard03.ok_core_14 Cert.Shard03.ok_AB_14
private def cubeCert_15 : CubeCert ⟨15, by omega⟩ := mkSwapCubeCert ⟨14, by omega⟩ ⟨15, by omega⟩ (by decide) Cert.Shard03.Hu_14 cubeCert_14 rfl Cert.Shard03.R_15 (by decide) Cert.Shard03.Au_15 Cert.Shard03.Bu_15 Cert.Shard03.sA_15 Cert.Shard03.sB_15 Cert.Shard03.Acols_15 Cert.Shard03.Bcols_15 Cert.Shard03.Epos_15 Cert.Shard03.Eneg_15 Cert.Shard03.dP_15 Cert.Shard03.dQ_15 Cert.Shard03.ok_core_15 Cert.Shard03.ok_AB_15
private def cubeCert_16 : CubeCert ⟨16, by omega⟩ := mkSwapCubeCert ⟨13, by omega⟩ ⟨16, by omega⟩ (by decide) Cert.Shard03.Hu_13 cubeCert_13 rfl Cert.Shard03.R_16 (by decide) Cert.Shard03.Au_16 Cert.Shard03.Bu_16 Cert.Shard03.sA_16 Cert.Shard03.sB_16 Cert.Shard03.Acols_16 Cert.Shard03.Bcols_16 Cert.Shard03.Epos_16 Cert.Shard03.Eneg_16 Cert.Shard03.dP_16 Cert.Shard03.dQ_16 Cert.Shard03.ok_core_16 Cert.Shard03.ok_AB_16
private def cubeCert_17 : CubeCert ⟨17, by omega⟩ := mkSwapCubeCert ⟨12, by omega⟩ ⟨17, by omega⟩ (by decide) Cert.Shard02.Hu_12 cubeCert_12 rfl Cert.Shard02.R_17 (by decide) Cert.Shard02.Au_17 Cert.Shard02.Bu_17 Cert.Shard02.sA_17 Cert.Shard02.sB_17 Cert.Shard02.Acols_17 Cert.Shard02.Bcols_17 Cert.Shard02.Epos_17 Cert.Shard02.Eneg_17 Cert.Shard02.dP_17 Cert.Shard02.dQ_17 Cert.Shard02.ok_core_17 Cert.Shard02.ok_AB_17
private def cubeCert_18 : CubeCert ⟨18, by omega⟩ := mkRepCubeCert ⟨18, by omega⟩ Cert.Shard04.R_18 (by decide) Cert.Shard04.Au_18 Cert.Shard04.Bu_18 Cert.Shard04.sA_18 Cert.Shard04.sB_18 Cert.Shard04.Acols_18 Cert.Shard04.Bcols_18 Cert.Shard04.Hu_18 Cert.Shard04.Epos_18 Cert.Shard04.Eneg_18 Cert.Shard04.dP_18 Cert.Shard04.dQ_18 Cert.Shard04.ok_core_18 Cert.Shard04.ok_AB_18
private def cubeCert_19 : CubeCert ⟨19, by omega⟩ := mkRepCubeCert ⟨19, by omega⟩ Cert.Shard04.R_19 (by decide) Cert.Shard04.Au_19 Cert.Shard04.Bu_19 Cert.Shard04.sA_19 Cert.Shard04.sB_19 Cert.Shard04.Acols_19 Cert.Shard04.Bcols_19 Cert.Shard04.Hu_19 Cert.Shard04.Epos_19 Cert.Shard04.Eneg_19 Cert.Shard04.dP_19 Cert.Shard04.dQ_19 Cert.Shard04.ok_core_19 Cert.Shard04.ok_AB_19
private def cubeCert_20 : CubeCert ⟨20, by omega⟩ := mkRepCubeCert ⟨20, by omega⟩ Cert.Shard05.R_20 (by decide) Cert.Shard05.Au_20 Cert.Shard05.Bu_20 Cert.Shard05.sA_20 Cert.Shard05.sB_20 Cert.Shard05.Acols_20 Cert.Shard05.Bcols_20 Cert.Shard05.Hu_20 Cert.Shard05.Epos_20 Cert.Shard05.Eneg_20 Cert.Shard05.dP_20 Cert.Shard05.dQ_20 Cert.Shard05.ok_core_20 Cert.Shard05.ok_AB_20
private def cubeCert_21 : CubeCert ⟨21, by omega⟩ := mkSelfCubeCert ⟨21, by omega⟩ Cert.Shard21.R_21 (by decide) Cert.Shard21.Au_21 Cert.Shard21.Bu_21 Cert.Shard21.sA_21 Cert.Shard21.sB_21 Cert.Shard21.Acols_21 Cert.Shard21.Bcols_21 Cert.Shard21.Hu_21 Cert.Shard21.Epos_21 Cert.Shard21.Eneg_21 Cert.Shard21.dP_21 Cert.Shard21.dQ_21 Cert.Shard21.ok_core_21 Cert.Shard21.ok_AB_21
private def cubeCert_22 : CubeCert ⟨22, by omega⟩ := mkSwapCubeCert ⟨20, by omega⟩ ⟨22, by omega⟩ (by decide) Cert.Shard05.Hu_20 cubeCert_20 rfl Cert.Shard05.R_22 (by decide) Cert.Shard05.Au_22 Cert.Shard05.Bu_22 Cert.Shard05.sA_22 Cert.Shard05.sB_22 Cert.Shard05.Acols_22 Cert.Shard05.Bcols_22 Cert.Shard05.Epos_22 Cert.Shard05.Eneg_22 Cert.Shard05.dP_22 Cert.Shard05.dQ_22 Cert.Shard05.ok_core_22 Cert.Shard05.ok_AB_22
private def cubeCert_23 : CubeCert ⟨23, by omega⟩ := mkSwapCubeCert ⟨19, by omega⟩ ⟨23, by omega⟩ (by decide) Cert.Shard04.Hu_19 cubeCert_19 rfl Cert.Shard04.R_23 (by decide) Cert.Shard04.Au_23 Cert.Shard04.Bu_23 Cert.Shard04.sA_23 Cert.Shard04.sB_23 Cert.Shard04.Acols_23 Cert.Shard04.Bcols_23 Cert.Shard04.Epos_23 Cert.Shard04.Eneg_23 Cert.Shard04.dP_23 Cert.Shard04.dQ_23 Cert.Shard04.ok_core_23 Cert.Shard04.ok_AB_23
private def cubeCert_24 : CubeCert ⟨24, by omega⟩ := mkSwapCubeCert ⟨18, by omega⟩ ⟨24, by omega⟩ (by decide) Cert.Shard04.Hu_18 cubeCert_18 rfl Cert.Shard04.R_24 (by decide) Cert.Shard04.Au_24 Cert.Shard04.Bu_24 Cert.Shard04.sA_24 Cert.Shard04.sB_24 Cert.Shard04.Acols_24 Cert.Shard04.Bcols_24 Cert.Shard04.Epos_24 Cert.Shard04.Eneg_24 Cert.Shard04.dP_24 Cert.Shard04.dQ_24 Cert.Shard04.ok_core_24 Cert.Shard04.ok_AB_24
private def cubeCert_25 : CubeCert ⟨25, by omega⟩ := mkRepCubeCert ⟨25, by omega⟩ Cert.Shard05.R_25 (by decide) Cert.Shard05.Au_25 Cert.Shard05.Bu_25 Cert.Shard05.sA_25 Cert.Shard05.sB_25 Cert.Shard05.Acols_25 Cert.Shard05.Bcols_25 Cert.Shard05.Hu_25 Cert.Shard05.Epos_25 Cert.Shard05.Eneg_25 Cert.Shard05.dP_25 Cert.Shard05.dQ_25 Cert.Shard05.ok_core_25 Cert.Shard05.ok_AB_25
private def cubeCert_26 : CubeCert ⟨26, by omega⟩ := mkRepCubeCert ⟨26, by omega⟩ Cert.Shard06.R_26 (by decide) Cert.Shard06.Au_26 Cert.Shard06.Bu_26 Cert.Shard06.sA_26 Cert.Shard06.sB_26 Cert.Shard06.Acols_26 Cert.Shard06.Bcols_26 Cert.Shard06.Hu_26 Cert.Shard06.Epos_26 Cert.Shard06.Eneg_26 Cert.Shard06.dP_26 Cert.Shard06.dQ_26 Cert.Shard06.ok_core_26 Cert.Shard06.ok_AB_26
private def cubeCert_27 : CubeCert ⟨27, by omega⟩ := mkRepCubeCert ⟨27, by omega⟩ Cert.Shard06.R_27 (by decide) Cert.Shard06.Au_27 Cert.Shard06.Bu_27 Cert.Shard06.sA_27 Cert.Shard06.sB_27 Cert.Shard06.Acols_27 Cert.Shard06.Bcols_27 Cert.Shard06.Hu_27 Cert.Shard06.Epos_27 Cert.Shard06.Eneg_27 Cert.Shard06.dP_27 Cert.Shard06.dQ_27 Cert.Shard06.ok_core_27 Cert.Shard06.ok_AB_27
private def cubeCert_28 : CubeCert ⟨28, by omega⟩ := mkRepCubeCert ⟨28, by omega⟩ Cert.Shard07.R_28 (by decide) Cert.Shard07.Au_28 Cert.Shard07.Bu_28 Cert.Shard07.sA_28 Cert.Shard07.sB_28 Cert.Shard07.Acols_28 Cert.Shard07.Bcols_28 Cert.Shard07.Hu_28 Cert.Shard07.Epos_28 Cert.Shard07.Eneg_28 Cert.Shard07.dP_28 Cert.Shard07.dQ_28 Cert.Shard07.ok_core_28 Cert.Shard07.ok_AB_28
private def cubeCert_29 : CubeCert ⟨29, by omega⟩ := mkSwapCubeCert ⟨28, by omega⟩ ⟨29, by omega⟩ (by decide) Cert.Shard07.Hu_28 cubeCert_28 rfl Cert.Shard07.R_29 (by decide) Cert.Shard07.Au_29 Cert.Shard07.Bu_29 Cert.Shard07.sA_29 Cert.Shard07.sB_29 Cert.Shard07.Acols_29 Cert.Shard07.Bcols_29 Cert.Shard07.Epos_29 Cert.Shard07.Eneg_29 Cert.Shard07.dP_29 Cert.Shard07.dQ_29 Cert.Shard07.ok_core_29 Cert.Shard07.ok_AB_29
private def cubeCert_30 : CubeCert ⟨30, by omega⟩ := mkSwapCubeCert ⟨27, by omega⟩ ⟨30, by omega⟩ (by decide) Cert.Shard06.Hu_27 cubeCert_27 rfl Cert.Shard06.R_30 (by decide) Cert.Shard06.Au_30 Cert.Shard06.Bu_30 Cert.Shard06.sA_30 Cert.Shard06.sB_30 Cert.Shard06.Acols_30 Cert.Shard06.Bcols_30 Cert.Shard06.Epos_30 Cert.Shard06.Eneg_30 Cert.Shard06.dP_30 Cert.Shard06.dQ_30 Cert.Shard06.ok_core_30 Cert.Shard06.ok_AB_30
private def cubeCert_31 : CubeCert ⟨31, by omega⟩ := mkSwapCubeCert ⟨26, by omega⟩ ⟨31, by omega⟩ (by decide) Cert.Shard06.Hu_26 cubeCert_26 rfl Cert.Shard06.R_31 (by decide) Cert.Shard06.Au_31 Cert.Shard06.Bu_31 Cert.Shard06.sA_31 Cert.Shard06.sB_31 Cert.Shard06.Acols_31 Cert.Shard06.Bcols_31 Cert.Shard06.Epos_31 Cert.Shard06.Eneg_31 Cert.Shard06.dP_31 Cert.Shard06.dQ_31 Cert.Shard06.ok_core_31 Cert.Shard06.ok_AB_31
private def cubeCert_32 : CubeCert ⟨32, by omega⟩ := mkSwapCubeCert ⟨25, by omega⟩ ⟨32, by omega⟩ (by decide) Cert.Shard05.Hu_25 cubeCert_25 rfl Cert.Shard05.R_32 (by decide) Cert.Shard05.Au_32 Cert.Shard05.Bu_32 Cert.Shard05.sA_32 Cert.Shard05.sB_32 Cert.Shard05.Acols_32 Cert.Shard05.Bcols_32 Cert.Shard05.Epos_32 Cert.Shard05.Eneg_32 Cert.Shard05.dP_32 Cert.Shard05.dQ_32 Cert.Shard05.ok_core_32 Cert.Shard05.ok_AB_32
private def cubeCert_33 : CubeCert ⟨33, by omega⟩ := mkRepCubeCert ⟨33, by omega⟩ Cert.Shard07.R_33 (by decide) Cert.Shard07.Au_33 Cert.Shard07.Bu_33 Cert.Shard07.sA_33 Cert.Shard07.sB_33 Cert.Shard07.Acols_33 Cert.Shard07.Bcols_33 Cert.Shard07.Hu_33 Cert.Shard07.Epos_33 Cert.Shard07.Eneg_33 Cert.Shard07.dP_33 Cert.Shard07.dQ_33 Cert.Shard07.ok_core_33 Cert.Shard07.ok_AB_33
private def cubeCert_34 : CubeCert ⟨34, by omega⟩ := mkRepCubeCert ⟨34, by omega⟩ Cert.Shard08.R_34 (by decide) Cert.Shard08.Au_34 Cert.Shard08.Bu_34 Cert.Shard08.sA_34 Cert.Shard08.sB_34 Cert.Shard08.Acols_34 Cert.Shard08.Bcols_34 Cert.Shard08.Hu_34 Cert.Shard08.Epos_34 Cert.Shard08.Eneg_34 Cert.Shard08.dP_34 Cert.Shard08.dQ_34 Cert.Shard08.ok_core_34 Cert.Shard08.ok_AB_34
private def cubeCert_35 : CubeCert ⟨35, by omega⟩ := mkRepCubeCert ⟨35, by omega⟩ Cert.Shard08.R_35 (by decide) Cert.Shard08.Au_35 Cert.Shard08.Bu_35 Cert.Shard08.sA_35 Cert.Shard08.sB_35 Cert.Shard08.Acols_35 Cert.Shard08.Bcols_35 Cert.Shard08.Hu_35 Cert.Shard08.Epos_35 Cert.Shard08.Eneg_35 Cert.Shard08.dP_35 Cert.Shard08.dQ_35 Cert.Shard08.ok_core_35 Cert.Shard08.ok_AB_35
private def cubeCert_36 : CubeCert ⟨36, by omega⟩ := mkRepCubeCert ⟨36, by omega⟩ Cert.Shard09.R_36 (by decide) Cert.Shard09.Au_36 Cert.Shard09.Bu_36 Cert.Shard09.sA_36 Cert.Shard09.sB_36 Cert.Shard09.Acols_36 Cert.Shard09.Bcols_36 Cert.Shard09.Hu_36 Cert.Shard09.Epos_36 Cert.Shard09.Eneg_36 Cert.Shard09.dP_36 Cert.Shard09.dQ_36 Cert.Shard09.ok_core_36 Cert.Shard09.ok_AB_36
private def cubeCert_37 : CubeCert ⟨37, by omega⟩ := mkSelfCubeCert ⟨37, by omega⟩ Cert.Shard21.R_37 (by decide) Cert.Shard21.Au_37 Cert.Shard21.Bu_37 Cert.Shard21.sA_37 Cert.Shard21.sB_37 Cert.Shard21.Acols_37 Cert.Shard21.Bcols_37 Cert.Shard21.Hu_37 Cert.Shard21.Epos_37 Cert.Shard21.Eneg_37 Cert.Shard21.dP_37 Cert.Shard21.dQ_37 Cert.Shard21.ok_core_37 Cert.Shard21.ok_AB_37
private def cubeCert_38 : CubeCert ⟨38, by omega⟩ := mkSwapCubeCert ⟨36, by omega⟩ ⟨38, by omega⟩ (by decide) Cert.Shard09.Hu_36 cubeCert_36 rfl Cert.Shard09.R_38 (by decide) Cert.Shard09.Au_38 Cert.Shard09.Bu_38 Cert.Shard09.sA_38 Cert.Shard09.sB_38 Cert.Shard09.Acols_38 Cert.Shard09.Bcols_38 Cert.Shard09.Epos_38 Cert.Shard09.Eneg_38 Cert.Shard09.dP_38 Cert.Shard09.dQ_38 Cert.Shard09.ok_core_38 Cert.Shard09.ok_AB_38
private def cubeCert_39 : CubeCert ⟨39, by omega⟩ := mkSwapCubeCert ⟨35, by omega⟩ ⟨39, by omega⟩ (by decide) Cert.Shard08.Hu_35 cubeCert_35 rfl Cert.Shard08.R_39 (by decide) Cert.Shard08.Au_39 Cert.Shard08.Bu_39 Cert.Shard08.sA_39 Cert.Shard08.sB_39 Cert.Shard08.Acols_39 Cert.Shard08.Bcols_39 Cert.Shard08.Epos_39 Cert.Shard08.Eneg_39 Cert.Shard08.dP_39 Cert.Shard08.dQ_39 Cert.Shard08.ok_core_39 Cert.Shard08.ok_AB_39
private def cubeCert_40 : CubeCert ⟨40, by omega⟩ := mkSwapCubeCert ⟨34, by omega⟩ ⟨40, by omega⟩ (by decide) Cert.Shard08.Hu_34 cubeCert_34 rfl Cert.Shard08.R_40 (by decide) Cert.Shard08.Au_40 Cert.Shard08.Bu_40 Cert.Shard08.sA_40 Cert.Shard08.sB_40 Cert.Shard08.Acols_40 Cert.Shard08.Bcols_40 Cert.Shard08.Epos_40 Cert.Shard08.Eneg_40 Cert.Shard08.dP_40 Cert.Shard08.dQ_40 Cert.Shard08.ok_core_40 Cert.Shard08.ok_AB_40
private def cubeCert_41 : CubeCert ⟨41, by omega⟩ := mkSwapCubeCert ⟨33, by omega⟩ ⟨41, by omega⟩ (by decide) Cert.Shard07.Hu_33 cubeCert_33 rfl Cert.Shard07.R_41 (by decide) Cert.Shard07.Au_41 Cert.Shard07.Bu_41 Cert.Shard07.sA_41 Cert.Shard07.sB_41 Cert.Shard07.Acols_41 Cert.Shard07.Bcols_41 Cert.Shard07.Epos_41 Cert.Shard07.Eneg_41 Cert.Shard07.dP_41 Cert.Shard07.dQ_41 Cert.Shard07.ok_core_41 Cert.Shard07.ok_AB_41
private def cubeCert_42 : CubeCert ⟨42, by omega⟩ := mkRepCubeCert ⟨42, by omega⟩ Cert.Shard09.R_42 (by decide) Cert.Shard09.Au_42 Cert.Shard09.Bu_42 Cert.Shard09.sA_42 Cert.Shard09.sB_42 Cert.Shard09.Acols_42 Cert.Shard09.Bcols_42 Cert.Shard09.Hu_42 Cert.Shard09.Epos_42 Cert.Shard09.Eneg_42 Cert.Shard09.dP_42 Cert.Shard09.dQ_42 Cert.Shard09.ok_core_42 Cert.Shard09.ok_AB_42
private def cubeCert_43 : CubeCert ⟨43, by omega⟩ := mkRepCubeCert ⟨43, by omega⟩ Cert.Shard10.R_43 (by decide) Cert.Shard10.Au_43 Cert.Shard10.Bu_43 Cert.Shard10.sA_43 Cert.Shard10.sB_43 Cert.Shard10.Acols_43 Cert.Shard10.Bcols_43 Cert.Shard10.Hu_43 Cert.Shard10.Epos_43 Cert.Shard10.Eneg_43 Cert.Shard10.dP_43 Cert.Shard10.dQ_43 Cert.Shard10.ok_core_43 Cert.Shard10.ok_AB_43
private def cubeCert_44 : CubeCert ⟨44, by omega⟩ := mkRepCubeCert ⟨44, by omega⟩ Cert.Shard10.R_44 (by decide) Cert.Shard10.Au_44 Cert.Shard10.Bu_44 Cert.Shard10.sA_44 Cert.Shard10.sB_44 Cert.Shard10.Acols_44 Cert.Shard10.Bcols_44 Cert.Shard10.Hu_44 Cert.Shard10.Epos_44 Cert.Shard10.Eneg_44 Cert.Shard10.dP_44 Cert.Shard10.dQ_44 Cert.Shard10.ok_core_44 Cert.Shard10.ok_AB_44
private def cubeCert_45 : CubeCert ⟨45, by omega⟩ := mkRepCubeCert ⟨45, by omega⟩ Cert.Shard11.R_45 (by decide) Cert.Shard11.Au_45 Cert.Shard11.Bu_45 Cert.Shard11.sA_45 Cert.Shard11.sB_45 Cert.Shard11.Acols_45 Cert.Shard11.Bcols_45 Cert.Shard11.Hu_45 Cert.Shard11.Epos_45 Cert.Shard11.Eneg_45 Cert.Shard11.dP_45 Cert.Shard11.dQ_45 Cert.Shard11.ok_core_45 Cert.Shard11.ok_AB_45
private def cubeCert_46 : CubeCert ⟨46, by omega⟩ := mkRepCubeCert ⟨46, by omega⟩ Cert.Shard11.R_46 (by decide) Cert.Shard11.Au_46 Cert.Shard11.Bu_46 Cert.Shard11.sA_46 Cert.Shard11.sB_46 Cert.Shard11.Acols_46 Cert.Shard11.Bcols_46 Cert.Shard11.Hu_46 Cert.Shard11.Epos_46 Cert.Shard11.Eneg_46 Cert.Shard11.dP_46 Cert.Shard11.dQ_46 Cert.Shard11.ok_core_46 Cert.Shard11.ok_AB_46
private def cubeCert_47 : CubeCert ⟨47, by omega⟩ := mkSwapCubeCert ⟨46, by omega⟩ ⟨47, by omega⟩ (by decide) Cert.Shard11.Hu_46 cubeCert_46 rfl Cert.Shard11.R_47 (by decide) Cert.Shard11.Au_47 Cert.Shard11.Bu_47 Cert.Shard11.sA_47 Cert.Shard11.sB_47 Cert.Shard11.Acols_47 Cert.Shard11.Bcols_47 Cert.Shard11.Epos_47 Cert.Shard11.Eneg_47 Cert.Shard11.dP_47 Cert.Shard11.dQ_47 Cert.Shard11.ok_core_47 Cert.Shard11.ok_AB_47
private def cubeCert_48 : CubeCert ⟨48, by omega⟩ := mkSwapCubeCert ⟨45, by omega⟩ ⟨48, by omega⟩ (by decide) Cert.Shard11.Hu_45 cubeCert_45 rfl Cert.Shard11.R_48 (by decide) Cert.Shard11.Au_48 Cert.Shard11.Bu_48 Cert.Shard11.sA_48 Cert.Shard11.sB_48 Cert.Shard11.Acols_48 Cert.Shard11.Bcols_48 Cert.Shard11.Epos_48 Cert.Shard11.Eneg_48 Cert.Shard11.dP_48 Cert.Shard11.dQ_48 Cert.Shard11.ok_core_48 Cert.Shard11.ok_AB_48
private def cubeCert_49 : CubeCert ⟨49, by omega⟩ := mkSwapCubeCert ⟨44, by omega⟩ ⟨49, by omega⟩ (by decide) Cert.Shard10.Hu_44 cubeCert_44 rfl Cert.Shard10.R_49 (by decide) Cert.Shard10.Au_49 Cert.Shard10.Bu_49 Cert.Shard10.sA_49 Cert.Shard10.sB_49 Cert.Shard10.Acols_49 Cert.Shard10.Bcols_49 Cert.Shard10.Epos_49 Cert.Shard10.Eneg_49 Cert.Shard10.dP_49 Cert.Shard10.dQ_49 Cert.Shard10.ok_core_49 Cert.Shard10.ok_AB_49
private def cubeCert_50 : CubeCert ⟨50, by omega⟩ := mkSwapCubeCert ⟨43, by omega⟩ ⟨50, by omega⟩ (by decide) Cert.Shard10.Hu_43 cubeCert_43 rfl Cert.Shard10.R_50 (by decide) Cert.Shard10.Au_50 Cert.Shard10.Bu_50 Cert.Shard10.sA_50 Cert.Shard10.sB_50 Cert.Shard10.Acols_50 Cert.Shard10.Bcols_50 Cert.Shard10.Epos_50 Cert.Shard10.Eneg_50 Cert.Shard10.dP_50 Cert.Shard10.dQ_50 Cert.Shard10.ok_core_50 Cert.Shard10.ok_AB_50
private def cubeCert_51 : CubeCert ⟨51, by omega⟩ := mkSwapCubeCert ⟨42, by omega⟩ ⟨51, by omega⟩ (by decide) Cert.Shard09.Hu_42 cubeCert_42 rfl Cert.Shard09.R_51 (by decide) Cert.Shard09.Au_51 Cert.Shard09.Bu_51 Cert.Shard09.sA_51 Cert.Shard09.sB_51 Cert.Shard09.Acols_51 Cert.Shard09.Bcols_51 Cert.Shard09.Epos_51 Cert.Shard09.Eneg_51 Cert.Shard09.dP_51 Cert.Shard09.dQ_51 Cert.Shard09.ok_core_51 Cert.Shard09.ok_AB_51
private def cubeCert_52 : CubeCert ⟨52, by omega⟩ := mkRepCubeCert ⟨52, by omega⟩ Cert.Shard12.R_52 (by decide) Cert.Shard12.Au_52 Cert.Shard12.Bu_52 Cert.Shard12.sA_52 Cert.Shard12.sB_52 Cert.Shard12.Acols_52 Cert.Shard12.Bcols_52 Cert.Shard12.Hu_52 Cert.Shard12.Epos_52 Cert.Shard12.Eneg_52 Cert.Shard12.dP_52 Cert.Shard12.dQ_52 Cert.Shard12.ok_core_52 Cert.Shard12.ok_AB_52
private def cubeCert_53 : CubeCert ⟨53, by omega⟩ := mkRepCubeCert ⟨53, by omega⟩ Cert.Shard12.R_53 (by decide) Cert.Shard12.Au_53 Cert.Shard12.Bu_53 Cert.Shard12.sA_53 Cert.Shard12.sB_53 Cert.Shard12.Acols_53 Cert.Shard12.Bcols_53 Cert.Shard12.Hu_53 Cert.Shard12.Epos_53 Cert.Shard12.Eneg_53 Cert.Shard12.dP_53 Cert.Shard12.dQ_53 Cert.Shard12.ok_core_53 Cert.Shard12.ok_AB_53
private def cubeCert_54 : CubeCert ⟨54, by omega⟩ := mkRepCubeCert ⟨54, by omega⟩ Cert.Shard13.R_54 (by decide) Cert.Shard13.Au_54 Cert.Shard13.Bu_54 Cert.Shard13.sA_54 Cert.Shard13.sB_54 Cert.Shard13.Acols_54 Cert.Shard13.Bcols_54 Cert.Shard13.Hu_54 Cert.Shard13.Epos_54 Cert.Shard13.Eneg_54 Cert.Shard13.dP_54 Cert.Shard13.dQ_54 Cert.Shard13.ok_core_54 Cert.Shard13.ok_AB_54
private def cubeCert_55 : CubeCert ⟨55, by omega⟩ := mkRepCubeCert ⟨55, by omega⟩ Cert.Shard13.R_55 (by decide) Cert.Shard13.Au_55 Cert.Shard13.Bu_55 Cert.Shard13.sA_55 Cert.Shard13.sB_55 Cert.Shard13.Acols_55 Cert.Shard13.Bcols_55 Cert.Shard13.Hu_55 Cert.Shard13.Epos_55 Cert.Shard13.Eneg_55 Cert.Shard13.dP_55 Cert.Shard13.dQ_55 Cert.Shard13.ok_core_55 Cert.Shard13.ok_AB_55
private def cubeCert_56 : CubeCert ⟨56, by omega⟩ := mkRepCubeCert ⟨56, by omega⟩ Cert.Shard14.R_56 (by decide) Cert.Shard14.Au_56 Cert.Shard14.Bu_56 Cert.Shard14.sA_56 Cert.Shard14.sB_56 Cert.Shard14.Acols_56 Cert.Shard14.Bcols_56 Cert.Shard14.Hu_56 Cert.Shard14.Epos_56 Cert.Shard14.Eneg_56 Cert.Shard14.dP_56 Cert.Shard14.dQ_56 Cert.Shard14.ok_core_56 Cert.Shard14.ok_AB_56
private def cubeCert_57 : CubeCert ⟨57, by omega⟩ := mkSelfCubeCert ⟨57, by omega⟩ Cert.Shard21.R_57 (by decide) Cert.Shard21.Au_57 Cert.Shard21.Bu_57 Cert.Shard21.sA_57 Cert.Shard21.sB_57 Cert.Shard21.Acols_57 Cert.Shard21.Bcols_57 Cert.Shard21.Hu_57 Cert.Shard21.Epos_57 Cert.Shard21.Eneg_57 Cert.Shard21.dP_57 Cert.Shard21.dQ_57 Cert.Shard21.ok_core_57 Cert.Shard21.ok_AB_57
private def cubeCert_58 : CubeCert ⟨58, by omega⟩ := mkSwapCubeCert ⟨56, by omega⟩ ⟨58, by omega⟩ (by decide) Cert.Shard14.Hu_56 cubeCert_56 rfl Cert.Shard14.R_58 (by decide) Cert.Shard14.Au_58 Cert.Shard14.Bu_58 Cert.Shard14.sA_58 Cert.Shard14.sB_58 Cert.Shard14.Acols_58 Cert.Shard14.Bcols_58 Cert.Shard14.Epos_58 Cert.Shard14.Eneg_58 Cert.Shard14.dP_58 Cert.Shard14.dQ_58 Cert.Shard14.ok_core_58 Cert.Shard14.ok_AB_58
private def cubeCert_59 : CubeCert ⟨59, by omega⟩ := mkSwapCubeCert ⟨55, by omega⟩ ⟨59, by omega⟩ (by decide) Cert.Shard13.Hu_55 cubeCert_55 rfl Cert.Shard13.R_59 (by decide) Cert.Shard13.Au_59 Cert.Shard13.Bu_59 Cert.Shard13.sA_59 Cert.Shard13.sB_59 Cert.Shard13.Acols_59 Cert.Shard13.Bcols_59 Cert.Shard13.Epos_59 Cert.Shard13.Eneg_59 Cert.Shard13.dP_59 Cert.Shard13.dQ_59 Cert.Shard13.ok_core_59 Cert.Shard13.ok_AB_59
private def cubeCert_60 : CubeCert ⟨60, by omega⟩ := mkSwapCubeCert ⟨54, by omega⟩ ⟨60, by omega⟩ (by decide) Cert.Shard13.Hu_54 cubeCert_54 rfl Cert.Shard13.R_60 (by decide) Cert.Shard13.Au_60 Cert.Shard13.Bu_60 Cert.Shard13.sA_60 Cert.Shard13.sB_60 Cert.Shard13.Acols_60 Cert.Shard13.Bcols_60 Cert.Shard13.Epos_60 Cert.Shard13.Eneg_60 Cert.Shard13.dP_60 Cert.Shard13.dQ_60 Cert.Shard13.ok_core_60 Cert.Shard13.ok_AB_60
private def cubeCert_61 : CubeCert ⟨61, by omega⟩ := mkSwapCubeCert ⟨53, by omega⟩ ⟨61, by omega⟩ (by decide) Cert.Shard12.Hu_53 cubeCert_53 rfl Cert.Shard12.R_61 (by decide) Cert.Shard12.Au_61 Cert.Shard12.Bu_61 Cert.Shard12.sA_61 Cert.Shard12.sB_61 Cert.Shard12.Acols_61 Cert.Shard12.Bcols_61 Cert.Shard12.Epos_61 Cert.Shard12.Eneg_61 Cert.Shard12.dP_61 Cert.Shard12.dQ_61 Cert.Shard12.ok_core_61 Cert.Shard12.ok_AB_61
private def cubeCert_62 : CubeCert ⟨62, by omega⟩ := mkSwapCubeCert ⟨52, by omega⟩ ⟨62, by omega⟩ (by decide) Cert.Shard12.Hu_52 cubeCert_52 rfl Cert.Shard12.R_62 (by decide) Cert.Shard12.Au_62 Cert.Shard12.Bu_62 Cert.Shard12.sA_62 Cert.Shard12.sB_62 Cert.Shard12.Acols_62 Cert.Shard12.Bcols_62 Cert.Shard12.Epos_62 Cert.Shard12.Eneg_62 Cert.Shard12.dP_62 Cert.Shard12.dQ_62 Cert.Shard12.ok_core_62 Cert.Shard12.ok_AB_62
private def cubeCert_63 : CubeCert ⟨63, by omega⟩ := mkRepCubeCert ⟨63, by omega⟩ Cert.Shard14.R_63 (by decide) Cert.Shard14.Au_63 Cert.Shard14.Bu_63 Cert.Shard14.sA_63 Cert.Shard14.sB_63 Cert.Shard14.Acols_63 Cert.Shard14.Bcols_63 Cert.Shard14.Hu_63 Cert.Shard14.Epos_63 Cert.Shard14.Eneg_63 Cert.Shard14.dP_63 Cert.Shard14.dQ_63 Cert.Shard14.ok_core_63 Cert.Shard14.ok_AB_63
private def cubeCert_64 : CubeCert ⟨64, by omega⟩ := mkRepCubeCert ⟨64, by omega⟩ Cert.Shard15.R_64 (by decide) Cert.Shard15.Au_64 Cert.Shard15.Bu_64 Cert.Shard15.sA_64 Cert.Shard15.sB_64 Cert.Shard15.Acols_64 Cert.Shard15.Bcols_64 Cert.Shard15.Hu_64 Cert.Shard15.Epos_64 Cert.Shard15.Eneg_64 Cert.Shard15.dP_64 Cert.Shard15.dQ_64 Cert.Shard15.ok_core_64 Cert.Shard15.ok_AB_64
private def cubeCert_65 : CubeCert ⟨65, by omega⟩ := mkRepCubeCert ⟨65, by omega⟩ Cert.Shard15.R_65 (by decide) Cert.Shard15.Au_65 Cert.Shard15.Bu_65 Cert.Shard15.sA_65 Cert.Shard15.sB_65 Cert.Shard15.Acols_65 Cert.Shard15.Bcols_65 Cert.Shard15.Hu_65 Cert.Shard15.Epos_65 Cert.Shard15.Eneg_65 Cert.Shard15.dP_65 Cert.Shard15.dQ_65 Cert.Shard15.ok_core_65 Cert.Shard15.ok_AB_65
private def cubeCert_66 : CubeCert ⟨66, by omega⟩ := mkRepCubeCert ⟨66, by omega⟩ Cert.Shard16.R_66 (by decide) Cert.Shard16.Au_66 Cert.Shard16.Bu_66 Cert.Shard16.sA_66 Cert.Shard16.sB_66 Cert.Shard16.Acols_66 Cert.Shard16.Bcols_66 Cert.Shard16.Hu_66 Cert.Shard16.Epos_66 Cert.Shard16.Eneg_66 Cert.Shard16.dP_66 Cert.Shard16.dQ_66 Cert.Shard16.ok_core_66 Cert.Shard16.ok_AB_66
private def cubeCert_67 : CubeCert ⟨67, by omega⟩ := mkRepCubeCert ⟨67, by omega⟩ Cert.Shard16.R_67 (by decide) Cert.Shard16.Au_67 Cert.Shard16.Bu_67 Cert.Shard16.sA_67 Cert.Shard16.sB_67 Cert.Shard16.Acols_67 Cert.Shard16.Bcols_67 Cert.Shard16.Hu_67 Cert.Shard16.Epos_67 Cert.Shard16.Eneg_67 Cert.Shard16.dP_67 Cert.Shard16.dQ_67 Cert.Shard16.ok_core_67 Cert.Shard16.ok_AB_67
private def cubeCert_68 : CubeCert ⟨68, by omega⟩ := mkRepCubeCert ⟨68, by omega⟩ Cert.Shard17.R_68 (by decide) Cert.Shard17.Au_68 Cert.Shard17.Bu_68 Cert.Shard17.sA_68 Cert.Shard17.sB_68 Cert.Shard17.Acols_68 Cert.Shard17.Bcols_68 Cert.Shard17.Hu_68 Cert.Shard17.Epos_68 Cert.Shard17.Eneg_68 Cert.Shard17.dP_68 Cert.Shard17.dQ_68 Cert.Shard17.ok_core_68 Cert.Shard17.ok_AB_68
private def cubeCert_69 : CubeCert ⟨69, by omega⟩ := mkSwapCubeCert ⟨68, by omega⟩ ⟨69, by omega⟩ (by decide) Cert.Shard17.Hu_68 cubeCert_68 rfl Cert.Shard17.R_69 (by decide) Cert.Shard17.Au_69 Cert.Shard17.Bu_69 Cert.Shard17.sA_69 Cert.Shard17.sB_69 Cert.Shard17.Acols_69 Cert.Shard17.Bcols_69 Cert.Shard17.Epos_69 Cert.Shard17.Eneg_69 Cert.Shard17.dP_69 Cert.Shard17.dQ_69 Cert.Shard17.ok_core_69 Cert.Shard17.ok_AB_69
private def cubeCert_70 : CubeCert ⟨70, by omega⟩ := mkSwapCubeCert ⟨67, by omega⟩ ⟨70, by omega⟩ (by decide) Cert.Shard16.Hu_67 cubeCert_67 rfl Cert.Shard16.R_70 (by decide) Cert.Shard16.Au_70 Cert.Shard16.Bu_70 Cert.Shard16.sA_70 Cert.Shard16.sB_70 Cert.Shard16.Acols_70 Cert.Shard16.Bcols_70 Cert.Shard16.Epos_70 Cert.Shard16.Eneg_70 Cert.Shard16.dP_70 Cert.Shard16.dQ_70 Cert.Shard16.ok_core_70 Cert.Shard16.ok_AB_70
private def cubeCert_71 : CubeCert ⟨71, by omega⟩ := mkSwapCubeCert ⟨66, by omega⟩ ⟨71, by omega⟩ (by decide) Cert.Shard16.Hu_66 cubeCert_66 rfl Cert.Shard16.R_71 (by decide) Cert.Shard16.Au_71 Cert.Shard16.Bu_71 Cert.Shard16.sA_71 Cert.Shard16.sB_71 Cert.Shard16.Acols_71 Cert.Shard16.Bcols_71 Cert.Shard16.Epos_71 Cert.Shard16.Eneg_71 Cert.Shard16.dP_71 Cert.Shard16.dQ_71 Cert.Shard16.ok_core_71 Cert.Shard16.ok_AB_71
private def cubeCert_72 : CubeCert ⟨72, by omega⟩ := mkSwapCubeCert ⟨65, by omega⟩ ⟨72, by omega⟩ (by decide) Cert.Shard15.Hu_65 cubeCert_65 rfl Cert.Shard15.R_72 (by decide) Cert.Shard15.Au_72 Cert.Shard15.Bu_72 Cert.Shard15.sA_72 Cert.Shard15.sB_72 Cert.Shard15.Acols_72 Cert.Shard15.Bcols_72 Cert.Shard15.Epos_72 Cert.Shard15.Eneg_72 Cert.Shard15.dP_72 Cert.Shard15.dQ_72 Cert.Shard15.ok_core_72 Cert.Shard15.ok_AB_72
private def cubeCert_73 : CubeCert ⟨73, by omega⟩ := mkSwapCubeCert ⟨64, by omega⟩ ⟨73, by omega⟩ (by decide) Cert.Shard15.Hu_64 cubeCert_64 rfl Cert.Shard15.R_73 (by decide) Cert.Shard15.Au_73 Cert.Shard15.Bu_73 Cert.Shard15.sA_73 Cert.Shard15.sB_73 Cert.Shard15.Acols_73 Cert.Shard15.Bcols_73 Cert.Shard15.Epos_73 Cert.Shard15.Eneg_73 Cert.Shard15.dP_73 Cert.Shard15.dQ_73 Cert.Shard15.ok_core_73 Cert.Shard15.ok_AB_73
private def cubeCert_74 : CubeCert ⟨74, by omega⟩ := mkSwapCubeCert ⟨63, by omega⟩ ⟨74, by omega⟩ (by decide) Cert.Shard14.Hu_63 cubeCert_63 rfl Cert.Shard14.R_74 (by decide) Cert.Shard14.Au_74 Cert.Shard14.Bu_74 Cert.Shard14.sA_74 Cert.Shard14.sB_74 Cert.Shard14.Acols_74 Cert.Shard14.Bcols_74 Cert.Shard14.Epos_74 Cert.Shard14.Eneg_74 Cert.Shard14.dP_74 Cert.Shard14.dQ_74 Cert.Shard14.ok_core_74 Cert.Shard14.ok_AB_74
private def cubeCert_75 : CubeCert ⟨75, by omega⟩ := mkRepCubeCert ⟨75, by omega⟩ Cert.Shard17.R_75 (by decide) Cert.Shard17.Au_75 Cert.Shard17.Bu_75 Cert.Shard17.sA_75 Cert.Shard17.sB_75 Cert.Shard17.Acols_75 Cert.Shard17.Bcols_75 Cert.Shard17.Hu_75 Cert.Shard17.Epos_75 Cert.Shard17.Eneg_75 Cert.Shard17.dP_75 Cert.Shard17.dQ_75 Cert.Shard17.ok_core_75 Cert.Shard17.ok_AB_75
private def cubeCert_76 : CubeCert ⟨76, by omega⟩ := mkRepCubeCert ⟨76, by omega⟩ Cert.Shard18.R_76 (by decide) Cert.Shard18.Au_76 Cert.Shard18.Bu_76 Cert.Shard18.sA_76 Cert.Shard18.sB_76 Cert.Shard18.Acols_76 Cert.Shard18.Bcols_76 Cert.Shard18.Hu_76 Cert.Shard18.Epos_76 Cert.Shard18.Eneg_76 Cert.Shard18.dP_76 Cert.Shard18.dQ_76 Cert.Shard18.ok_core_76 Cert.Shard18.ok_AB_76
private def cubeCert_77 : CubeCert ⟨77, by omega⟩ := mkRepCubeCert ⟨77, by omega⟩ Cert.Shard18.R_77 (by decide) Cert.Shard18.Au_77 Cert.Shard18.Bu_77 Cert.Shard18.sA_77 Cert.Shard18.sB_77 Cert.Shard18.Acols_77 Cert.Shard18.Bcols_77 Cert.Shard18.Hu_77 Cert.Shard18.Epos_77 Cert.Shard18.Eneg_77 Cert.Shard18.dP_77 Cert.Shard18.dQ_77 Cert.Shard18.ok_core_77 Cert.Shard18.ok_AB_77
private def cubeCert_78 : CubeCert ⟨78, by omega⟩ := mkRepCubeCert ⟨78, by omega⟩ Cert.Shard19.R_78 (by decide) Cert.Shard19.Au_78 Cert.Shard19.Bu_78 Cert.Shard19.sA_78 Cert.Shard19.sB_78 Cert.Shard19.Acols_78 Cert.Shard19.Bcols_78 Cert.Shard19.Hu_78 Cert.Shard19.Epos_78 Cert.Shard19.Eneg_78 Cert.Shard19.dP_78 Cert.Shard19.dQ_78 Cert.Shard19.ok_core_78 Cert.Shard19.ok_AB_78
private def cubeCert_79 : CubeCert ⟨79, by omega⟩ := mkRepCubeCert ⟨79, by omega⟩ Cert.Shard19.R_79 (by decide) Cert.Shard19.Au_79 Cert.Shard19.Bu_79 Cert.Shard19.sA_79 Cert.Shard19.sB_79 Cert.Shard19.Acols_79 Cert.Shard19.Bcols_79 Cert.Shard19.Hu_79 Cert.Shard19.Epos_79 Cert.Shard19.Eneg_79 Cert.Shard19.dP_79 Cert.Shard19.dQ_79 Cert.Shard19.ok_core_79 Cert.Shard19.ok_AB_79
private def cubeCert_80 : CubeCert ⟨80, by omega⟩ := mkRepCubeCert ⟨80, by omega⟩ Cert.Shard20.R_80 (by decide) Cert.Shard20.Au_80 Cert.Shard20.Bu_80 Cert.Shard20.sA_80 Cert.Shard20.sB_80 Cert.Shard20.Acols_80 Cert.Shard20.Bcols_80 Cert.Shard20.Hu_80 Cert.Shard20.Epos_80 Cert.Shard20.Eneg_80 Cert.Shard20.dP_80 Cert.Shard20.dQ_80 Cert.Shard20.ok_core_80 Cert.Shard20.ok_AB_80
private def cubeCert_81 : CubeCert ⟨81, by omega⟩ := mkSelfCubeCert ⟨81, by omega⟩ Cert.Shard21.R_81 (by decide) Cert.Shard21.Au_81 Cert.Shard21.Bu_81 Cert.Shard21.sA_81 Cert.Shard21.sB_81 Cert.Shard21.Acols_81 Cert.Shard21.Bcols_81 Cert.Shard21.Hu_81 Cert.Shard21.Epos_81 Cert.Shard21.Eneg_81 Cert.Shard21.dP_81 Cert.Shard21.dQ_81 Cert.Shard21.ok_core_81 Cert.Shard21.ok_AB_81
private def cubeCert_82 : CubeCert ⟨82, by omega⟩ := mkSwapCubeCert ⟨80, by omega⟩ ⟨82, by omega⟩ (by decide) Cert.Shard20.Hu_80 cubeCert_80 rfl Cert.Shard20.R_82 (by decide) Cert.Shard20.Au_82 Cert.Shard20.Bu_82 Cert.Shard20.sA_82 Cert.Shard20.sB_82 Cert.Shard20.Acols_82 Cert.Shard20.Bcols_82 Cert.Shard20.Epos_82 Cert.Shard20.Eneg_82 Cert.Shard20.dP_82 Cert.Shard20.dQ_82 Cert.Shard20.ok_core_82 Cert.Shard20.ok_AB_82
private def cubeCert_83 : CubeCert ⟨83, by omega⟩ := mkSwapCubeCert ⟨79, by omega⟩ ⟨83, by omega⟩ (by decide) Cert.Shard19.Hu_79 cubeCert_79 rfl Cert.Shard19.R_83 (by decide) Cert.Shard19.Au_83 Cert.Shard19.Bu_83 Cert.Shard19.sA_83 Cert.Shard19.sB_83 Cert.Shard19.Acols_83 Cert.Shard19.Bcols_83 Cert.Shard19.Epos_83 Cert.Shard19.Eneg_83 Cert.Shard19.dP_83 Cert.Shard19.dQ_83 Cert.Shard19.ok_core_83 Cert.Shard19.ok_AB_83
private def cubeCert_84 : CubeCert ⟨84, by omega⟩ := mkSwapCubeCert ⟨78, by omega⟩ ⟨84, by omega⟩ (by decide) Cert.Shard19.Hu_78 cubeCert_78 rfl Cert.Shard19.R_84 (by decide) Cert.Shard19.Au_84 Cert.Shard19.Bu_84 Cert.Shard19.sA_84 Cert.Shard19.sB_84 Cert.Shard19.Acols_84 Cert.Shard19.Bcols_84 Cert.Shard19.Epos_84 Cert.Shard19.Eneg_84 Cert.Shard19.dP_84 Cert.Shard19.dQ_84 Cert.Shard19.ok_core_84 Cert.Shard19.ok_AB_84
private def cubeCert_85 : CubeCert ⟨85, by omega⟩ := mkSwapCubeCert ⟨77, by omega⟩ ⟨85, by omega⟩ (by decide) Cert.Shard18.Hu_77 cubeCert_77 rfl Cert.Shard18.R_85 (by decide) Cert.Shard18.Au_85 Cert.Shard18.Bu_85 Cert.Shard18.sA_85 Cert.Shard18.sB_85 Cert.Shard18.Acols_85 Cert.Shard18.Bcols_85 Cert.Shard18.Epos_85 Cert.Shard18.Eneg_85 Cert.Shard18.dP_85 Cert.Shard18.dQ_85 Cert.Shard18.ok_core_85 Cert.Shard18.ok_AB_85
private def cubeCert_86 : CubeCert ⟨86, by omega⟩ := mkSwapCubeCert ⟨76, by omega⟩ ⟨86, by omega⟩ (by decide) Cert.Shard18.Hu_76 cubeCert_76 rfl Cert.Shard18.R_86 (by decide) Cert.Shard18.Au_86 Cert.Shard18.Bu_86 Cert.Shard18.sA_86 Cert.Shard18.sB_86 Cert.Shard18.Acols_86 Cert.Shard18.Bcols_86 Cert.Shard18.Epos_86 Cert.Shard18.Eneg_86 Cert.Shard18.dP_86 Cert.Shard18.dQ_86 Cert.Shard18.ok_core_86 Cert.Shard18.ok_AB_86
private def cubeCert_87 : CubeCert ⟨87, by omega⟩ := mkSwapCubeCert ⟨75, by omega⟩ ⟨87, by omega⟩ (by decide) Cert.Shard17.Hu_75 cubeCert_75 rfl Cert.Shard17.R_87 (by decide) Cert.Shard17.Au_87 Cert.Shard17.Bu_87 Cert.Shard17.sA_87 Cert.Shard17.sB_87 Cert.Shard17.Acols_87 Cert.Shard17.Bcols_87 Cert.Shard17.Epos_87 Cert.Shard17.Eneg_87 Cert.Shard17.dP_87 Cert.Shard17.dQ_87 Cert.Shard17.ok_core_87 Cert.Shard17.ok_AB_87

private def allCubes : (k : Fin 88) → CubeCert k
  | ⟨0, _⟩ => cubeCert_0
  | ⟨1, _⟩ => cubeCert_1
  | ⟨2, _⟩ => cubeCert_2
  | ⟨3, _⟩ => cubeCert_3
  | ⟨4, _⟩ => cubeCert_4
  | ⟨5, _⟩ => cubeCert_5
  | ⟨6, _⟩ => cubeCert_6
  | ⟨7, _⟩ => cubeCert_7
  | ⟨8, _⟩ => cubeCert_8
  | ⟨9, _⟩ => cubeCert_9
  | ⟨10, _⟩ => cubeCert_10
  | ⟨11, _⟩ => cubeCert_11
  | ⟨12, _⟩ => cubeCert_12
  | ⟨13, _⟩ => cubeCert_13
  | ⟨14, _⟩ => cubeCert_14
  | ⟨15, _⟩ => cubeCert_15
  | ⟨16, _⟩ => cubeCert_16
  | ⟨17, _⟩ => cubeCert_17
  | ⟨18, _⟩ => cubeCert_18
  | ⟨19, _⟩ => cubeCert_19
  | ⟨20, _⟩ => cubeCert_20
  | ⟨21, _⟩ => cubeCert_21
  | ⟨22, _⟩ => cubeCert_22
  | ⟨23, _⟩ => cubeCert_23
  | ⟨24, _⟩ => cubeCert_24
  | ⟨25, _⟩ => cubeCert_25
  | ⟨26, _⟩ => cubeCert_26
  | ⟨27, _⟩ => cubeCert_27
  | ⟨28, _⟩ => cubeCert_28
  | ⟨29, _⟩ => cubeCert_29
  | ⟨30, _⟩ => cubeCert_30
  | ⟨31, _⟩ => cubeCert_31
  | ⟨32, _⟩ => cubeCert_32
  | ⟨33, _⟩ => cubeCert_33
  | ⟨34, _⟩ => cubeCert_34
  | ⟨35, _⟩ => cubeCert_35
  | ⟨36, _⟩ => cubeCert_36
  | ⟨37, _⟩ => cubeCert_37
  | ⟨38, _⟩ => cubeCert_38
  | ⟨39, _⟩ => cubeCert_39
  | ⟨40, _⟩ => cubeCert_40
  | ⟨41, _⟩ => cubeCert_41
  | ⟨42, _⟩ => cubeCert_42
  | ⟨43, _⟩ => cubeCert_43
  | ⟨44, _⟩ => cubeCert_44
  | ⟨45, _⟩ => cubeCert_45
  | ⟨46, _⟩ => cubeCert_46
  | ⟨47, _⟩ => cubeCert_47
  | ⟨48, _⟩ => cubeCert_48
  | ⟨49, _⟩ => cubeCert_49
  | ⟨50, _⟩ => cubeCert_50
  | ⟨51, _⟩ => cubeCert_51
  | ⟨52, _⟩ => cubeCert_52
  | ⟨53, _⟩ => cubeCert_53
  | ⟨54, _⟩ => cubeCert_54
  | ⟨55, _⟩ => cubeCert_55
  | ⟨56, _⟩ => cubeCert_56
  | ⟨57, _⟩ => cubeCert_57
  | ⟨58, _⟩ => cubeCert_58
  | ⟨59, _⟩ => cubeCert_59
  | ⟨60, _⟩ => cubeCert_60
  | ⟨61, _⟩ => cubeCert_61
  | ⟨62, _⟩ => cubeCert_62
  | ⟨63, _⟩ => cubeCert_63
  | ⟨64, _⟩ => cubeCert_64
  | ⟨65, _⟩ => cubeCert_65
  | ⟨66, _⟩ => cubeCert_66
  | ⟨67, _⟩ => cubeCert_67
  | ⟨68, _⟩ => cubeCert_68
  | ⟨69, _⟩ => cubeCert_69
  | ⟨70, _⟩ => cubeCert_70
  | ⟨71, _⟩ => cubeCert_71
  | ⟨72, _⟩ => cubeCert_72
  | ⟨73, _⟩ => cubeCert_73
  | ⟨74, _⟩ => cubeCert_74
  | ⟨75, _⟩ => cubeCert_75
  | ⟨76, _⟩ => cubeCert_76
  | ⟨77, _⟩ => cubeCert_77
  | ⟨78, _⟩ => cubeCert_78
  | ⟨79, _⟩ => cubeCert_79
  | ⟨80, _⟩ => cubeCert_80
  | ⟨81, _⟩ => cubeCert_81
  | ⟨82, _⟩ => cubeCert_82
  | ⟨83, _⟩ => cubeCert_83
  | ⟨84, _⟩ => cubeCert_84
  | ⟨85, _⟩ => cubeCert_85
  | ⟨86, _⟩ => cubeCert_86
  | ⟨87, _⟩ => cubeCert_87
  | ⟨_ + 88, h⟩ => absurd h (by omega)

private lemma sumVecList_len (vs : List (List ℕ)) (hlen : ∀ v ∈ vs, v.length = 91) :
    (Cert.AssemblyCheck.sumVecList vs).length = 91 := by
  induction vs with
  | nil => simp [Cert.AssemblyCheck.sumVecList, certN]
  | cons v vr ih =>
    simp only [Cert.AssemblyCheck.sumVecList, zipAddNat_len]
    rw [hlen v (by simp), ih (fun u hu => hlen u (by simp [hu])), min_self]

private lemma sumVecList_getD (vs : List (List ℕ)) (hlen : ∀ v ∈ vs, v.length = 91) (i : ℕ) (hi : i < 91) :
    (Cert.AssemblyCheck.sumVecList vs).getD i 0 = (vs.map (fun v => v.getD i 0)).sum := by
  induction vs with
  | nil =>
    simp only [Cert.AssemblyCheck.sumVecList, List.map_nil, List.sum_nil]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, certN, hi, ↓reduceIte, Option.getD_some]
  | cons v vr ih =>
    simp only [Cert.AssemblyCheck.sumVecList, List.map_cons, List.sum_cons]
    have hvl : v.length = 91 := hlen v (by simp)
    have hrl : (Cert.AssemblyCheck.sumVecList vr).length = 91 :=
      sumVecList_len vr (fun u hu => hlen u (by simp [hu]))
    rw [zipAddNat_getD v _ i (by omega), ih (fun u hu => hlen u (by simp [hu]))]

private def shardOrder : List (Fin 88) := [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨11, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨17, by omega⟩, ⟨13, by omega⟩, ⟨16, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩, ⟨18, by omega⟩, ⟨24, by omega⟩, ⟨19, by omega⟩, ⟨23, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨25, by omega⟩, ⟨32, by omega⟩, ⟨26, by omega⟩, ⟨31, by omega⟩, ⟨27, by omega⟩, ⟨30, by omega⟩, ⟨28, by omega⟩, ⟨29, by omega⟩, ⟨33, by omega⟩, ⟨41, by omega⟩, ⟨34, by omega⟩, ⟨40, by omega⟩, ⟨35, by omega⟩, ⟨39, by omega⟩, ⟨36, by omega⟩, ⟨38, by omega⟩, ⟨42, by omega⟩, ⟨51, by omega⟩, ⟨43, by omega⟩, ⟨50, by omega⟩, ⟨44, by omega⟩, ⟨49, by omega⟩, ⟨45, by omega⟩, ⟨48, by omega⟩, ⟨46, by omega⟩, ⟨47, by omega⟩, ⟨52, by omega⟩, ⟨62, by omega⟩, ⟨53, by omega⟩, ⟨61, by omega⟩, ⟨54, by omega⟩, ⟨60, by omega⟩, ⟨55, by omega⟩, ⟨59, by omega⟩, ⟨56, by omega⟩, ⟨58, by omega⟩, ⟨63, by omega⟩, ⟨74, by omega⟩, ⟨64, by omega⟩, ⟨73, by omega⟩, ⟨65, by omega⟩, ⟨72, by omega⟩, ⟨66, by omega⟩, ⟨71, by omega⟩, ⟨67, by omega⟩, ⟨70, by omega⟩, ⟨68, by omega⟩, ⟨69, by omega⟩, ⟨75, by omega⟩, ⟨87, by omega⟩, ⟨76, by omega⟩, ⟨86, by omega⟩, ⟨77, by omega⟩, ⟨85, by omega⟩, ⟨78, by omega⟩, ⟨84, by omega⟩, ⟨79, by omega⟩, ⟨83, by omega⟩, ⟨80, by omega⟩, ⟨82, by omega⟩, ⟨1, by omega⟩, ⟨9, by omega⟩, ⟨21, by omega⟩, ⟨37, by omega⟩, ⟨57, by omega⟩, ⟨81, by omega⟩]

private lemma shardOrder_nodup : shardOrder.Nodup := by decide
private lemma shardOrder_complete : (List.finRange 88).all (fun k => shardOrder.contains k) = true := by decide

private lemma list_sum_toFinset {α : Type*} [DecidableEq α] (l : List α) (h : l.Nodup) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    rw [Finset.sum_insert (by simp [h.1]), ih h.2]

private lemma sum_fin88_eq_shardOrder (f : Fin 88 → ℕ) :
    ∑ k : Fin 88, f k = (shardOrder.map f).sum := by
  have hto : shardOrder.toFinset = (Finset.univ : Finset (Fin 88)) := by
    ext k; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    have h := List.all_eq_true.mp shardOrder_complete k (List.mem_finRange k)
    exact List.contains_iff_mem.mp h
  rw [← hto, list_sum_toFinset shardOrder shardOrder_nodup f]

private lemma shardSQ_spec {c0 c1 c2 c3 : Fin 88} {shPos shSAB : List ℕ}
    (hSQ : (eqNatList (zipAdd4Nat
      (cubePosRows (allCubes c0).R (allCubes c0).Acols (allCubes c0).Bcols (allCubes c0).Au (allCubes c0).Bu (allCubes c0).dP (allCubes c0).dQ)
      (cubePosRows (allCubes c1).R (allCubes c1).Acols (allCubes c1).Bcols (allCubes c1).Au (allCubes c1).Bu (allCubes c1).dP (allCubes c1).dQ)
      (cubePosRows (allCubes c2).R (allCubes c2).Acols (allCubes c2).Bcols (allCubes c2).Au (allCubes c2).Bu (allCubes c2).dP (allCubes c2).dQ)
      (cubePosRows (allCubes c3).R (allCubes c3).Acols (allCubes c3).Bcols (allCubes c3).Au (allCubes c3).Bu (allCubes c3).dP (allCubes c3).dQ)) shPos &&
     eqNatList (zipAdd4Nat
      (zipAddNat (allCubes c0).sA (allCubes c0).sB) (zipAddNat (allCubes c1).sA (allCubes c1).sB)
      (zipAddNat (allCubes c2).sA (allCubes c2).sB) (zipAddNat (allCubes c3).sA (allCubes c3).sB)) shSAB) = true) :
    shPos.length = 91 ∧ shSAB.length = 91 ∧
    (∀ i : Fin 91, shPos.getD i.val 0 =
      (cubePosRows (allCubes c0).R (allCubes c0).Acols (allCubes c0).Bcols (allCubes c0).Au (allCubes c0).Bu (allCubes c0).dP (allCubes c0).dQ).getD i.val 0 +
      (cubePosRows (allCubes c1).R (allCubes c1).Acols (allCubes c1).Bcols (allCubes c1).Au (allCubes c1).Bu (allCubes c1).dP (allCubes c1).dQ).getD i.val 0 +
      (cubePosRows (allCubes c2).R (allCubes c2).Acols (allCubes c2).Bcols (allCubes c2).Au (allCubes c2).Bu (allCubes c2).dP (allCubes c2).dQ).getD i.val 0 +
      (cubePosRows (allCubes c3).R (allCubes c3).Acols (allCubes c3).Bcols (allCubes c3).Au (allCubes c3).Bu (allCubes c3).dP (allCubes c3).dQ).getD i.val 0) ∧
    (∀ i : Fin 91, shSAB.getD i.val 0 =
      ((allCubes c0).sA.getD i.val 0 + (allCubes c0).sB.getD i.val 0) +
      ((allCubes c1).sA.getD i.val 0 + (allCubes c1).sB.getD i.val 0) +
      ((allCubes c2).sA.getD i.val 0 + (allCubes c2).sB.getD i.val 0) +
      ((allCubes c3).sA.getD i.val 0 + (allCubes c3).sB.getD i.val 0)) := by
  rcases Bool.and_eq_true _ _ |>.mp hSQ with ⟨hP, hS⟩
  have hPeq := eqNatList_eq hP
  have hSeq := eqNatList_eq hS
  have hcl : ∀ c : Fin 88, (cubePosRows (allCubes c).R (allCubes c).Acols (allCubes c).Bcols (allCubes c).Au (allCubes c).Bu (allCubes c).dP (allCubes c).dQ).length = 91 := fun c => by
    rcases checkMatRowsBound_spec (allCubes c).hA with ⟨h1, _, _, _, _⟩
    rcases checkMatRowsBound_spec (allCubes c).hB with ⟨h2, _, _, _, _⟩
    rcases checkCubeErrNorms_spec (allCubes c).hErr with ⟨_, _, h3, h4, _, _, _, _, _⟩
    exact cubePosRows_len _ _ _ _ _ _ _ h1 h2 h3 h4
  have hsl : ∀ c : Fin 88, (allCubes c).sA.length = 91 ∧ (allCubes c).sB.length = 91 := fun c =>
    ⟨(checkMatRowsBound_spec (allCubes c).hA).2.1, (checkMatRowsBound_spec (allCubes c).hB).2.1⟩
  have hzl : ∀ c : Fin 88, (zipAddNat (allCubes c).sA (allCubes c).sB).length = 91 := fun c => by
    rw [zipAddNat_len, (hsl c).1, (hsl c).2, min_self]
  refine ⟨by rw [← hPeq, zipAdd4Nat_len, hcl c0, hcl c1, hcl c2, hcl c3]; decide,
          by rw [← hSeq, zipAdd4Nat_len, hzl c0, hzl c1, hzl c2, hzl c3]; decide, ?_, ?_⟩
  · intro i
    rw [← hPeq, zipAdd4Nat_getD _ _ _ _ i.val (by rw [hcl c0, hcl c1, hcl c2, hcl c3]; omega)]
  · intro i
    rw [← hSeq, zipAdd4Nat_getD _ _ _ _ i.val (by rw [hzl c0, hzl c1, hzl c2, hzl c3]; omega)]
    rw [zipAddNat_getD _ _ i.val (by rw [(hsl c0).1, (hsl c0).2]; omega),
        zipAddNat_getD _ _ i.val (by rw [(hsl c1).1, (hsl c1).2]; omega),
        zipAddNat_getD _ _ i.val (by rw [(hsl c2).1, (hsl c2).2]; omega),
        zipAddNat_getD _ _ i.val (by rw [(hsl c3).1, (hsl c3).2]; omega)]

private lemma allCubes_H_swap (k : Fin 88) (i j : Fin 91) (hk' : (swap91 ⟨k.val + 3, by omega⟩).val - 3 < 88) :
    ((allCubes ⟨(swap91 ⟨k.val + 3, by omega⟩).val - 3, hk'⟩).Hu.getD (swap91 i).val []).getD (swap91 j).val 0 =
    ((allCubes k).Hu.getD i.val []).getD j.val 0 := by
  match k with
  | ⟨0, _⟩ => have hidx : (⟨(swap91 ⟨0 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨2, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨0, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨0, by omega⟩).hH_len (allCubes ⟨0, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨1, _⟩ => have hidx : (⟨(swap91 ⟨1 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨1, by omega⟩ := Fin.ext rfl; rw [hidx]; have hself : swapMat91 Cert.Shard20.Hu_1 = Cert.Shard20.Hu_1 := eqMatNat_eq (by have hc := Cert.Shard20.ok_core_1; simp only [Bool.and_eq_true] at hc; exact hc.1.2); have h1 := swapMat91_getD Cert.Shard20.Hu_1 (allCubes ⟨1, by omega⟩).hH_len (allCubes ⟨1, by omega⟩).hH_rlen i j; rw [hself] at h1; exact h1.symm
  | ⟨2, _⟩ => have hidx : (⟨(swap91 ⟨2 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨0, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨0, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨0, by omega⟩).hH_len (allCubes ⟨0, by omega⟩).hH_rlen i j]
  | ⟨3, _⟩ => have hidx : (⟨(swap91 ⟨3 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨6, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨3, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨3, by omega⟩).hH_len (allCubes ⟨3, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨4, _⟩ => have hidx : (⟨(swap91 ⟨4 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨5, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨4, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨4, by omega⟩).hH_len (allCubes ⟨4, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨5, _⟩ => have hidx : (⟨(swap91 ⟨5 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨4, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨4, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨4, by omega⟩).hH_len (allCubes ⟨4, by omega⟩).hH_rlen i j]
  | ⟨6, _⟩ => have hidx : (⟨(swap91 ⟨6 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨3, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨3, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨3, by omega⟩).hH_len (allCubes ⟨3, by omega⟩).hH_rlen i j]
  | ⟨7, _⟩ => have hidx : (⟨(swap91 ⟨7 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨11, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨7, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨7, by omega⟩).hH_len (allCubes ⟨7, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨8, _⟩ => have hidx : (⟨(swap91 ⟨8 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨10, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨8, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨8, by omega⟩).hH_len (allCubes ⟨8, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨9, _⟩ => have hidx : (⟨(swap91 ⟨9 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨9, by omega⟩ := Fin.ext rfl; rw [hidx]; have hself : swapMat91 Cert.Shard20.Hu_9 = Cert.Shard20.Hu_9 := eqMatNat_eq (by have hc := Cert.Shard20.ok_core_9; simp only [Bool.and_eq_true] at hc; exact hc.1.2); have h1 := swapMat91_getD Cert.Shard20.Hu_9 (allCubes ⟨9, by omega⟩).hH_len (allCubes ⟨9, by omega⟩).hH_rlen i j; rw [hself] at h1; exact h1.symm
  | ⟨10, _⟩ => have hidx : (⟨(swap91 ⟨10 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨8, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨8, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨8, by omega⟩).hH_len (allCubes ⟨8, by omega⟩).hH_rlen i j]
  | ⟨11, _⟩ => have hidx : (⟨(swap91 ⟨11 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨7, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨7, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨7, by omega⟩).hH_len (allCubes ⟨7, by omega⟩).hH_rlen i j]
  | ⟨12, _⟩ => have hidx : (⟨(swap91 ⟨12 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨17, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨12, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨12, by omega⟩).hH_len (allCubes ⟨12, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨13, _⟩ => have hidx : (⟨(swap91 ⟨13 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨16, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨13, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨13, by omega⟩).hH_len (allCubes ⟨13, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨14, _⟩ => have hidx : (⟨(swap91 ⟨14 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨15, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨14, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨14, by omega⟩).hH_len (allCubes ⟨14, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨15, _⟩ => have hidx : (⟨(swap91 ⟨15 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨14, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨14, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨14, by omega⟩).hH_len (allCubes ⟨14, by omega⟩).hH_rlen i j]
  | ⟨16, _⟩ => have hidx : (⟨(swap91 ⟨16 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨13, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨13, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨13, by omega⟩).hH_len (allCubes ⟨13, by omega⟩).hH_rlen i j]
  | ⟨17, _⟩ => have hidx : (⟨(swap91 ⟨17 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨12, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨12, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨12, by omega⟩).hH_len (allCubes ⟨12, by omega⟩).hH_rlen i j]
  | ⟨18, _⟩ => have hidx : (⟨(swap91 ⟨18 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨24, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨18, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨18, by omega⟩).hH_len (allCubes ⟨18, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨19, _⟩ => have hidx : (⟨(swap91 ⟨19 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨23, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨19, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨19, by omega⟩).hH_len (allCubes ⟨19, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨20, _⟩ => have hidx : (⟨(swap91 ⟨20 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨22, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨20, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨20, by omega⟩).hH_len (allCubes ⟨20, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨21, _⟩ => have hidx : (⟨(swap91 ⟨21 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨21, by omega⟩ := Fin.ext rfl; rw [hidx]; have hself : swapMat91 Cert.Shard21.Hu_21 = Cert.Shard21.Hu_21 := eqMatNat_eq (by have hc := Cert.Shard21.ok_core_21; simp only [Bool.and_eq_true] at hc; exact hc.1.2); have h1 := swapMat91_getD Cert.Shard21.Hu_21 (allCubes ⟨21, by omega⟩).hH_len (allCubes ⟨21, by omega⟩).hH_rlen i j; rw [hself] at h1; exact h1.symm
  | ⟨22, _⟩ => have hidx : (⟨(swap91 ⟨22 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨20, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨20, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨20, by omega⟩).hH_len (allCubes ⟨20, by omega⟩).hH_rlen i j]
  | ⟨23, _⟩ => have hidx : (⟨(swap91 ⟨23 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨19, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨19, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨19, by omega⟩).hH_len (allCubes ⟨19, by omega⟩).hH_rlen i j]
  | ⟨24, _⟩ => have hidx : (⟨(swap91 ⟨24 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨18, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨18, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨18, by omega⟩).hH_len (allCubes ⟨18, by omega⟩).hH_rlen i j]
  | ⟨25, _⟩ => have hidx : (⟨(swap91 ⟨25 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨32, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨25, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨25, by omega⟩).hH_len (allCubes ⟨25, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨26, _⟩ => have hidx : (⟨(swap91 ⟨26 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨31, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨26, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨26, by omega⟩).hH_len (allCubes ⟨26, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨27, _⟩ => have hidx : (⟨(swap91 ⟨27 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨30, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨27, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨27, by omega⟩).hH_len (allCubes ⟨27, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨28, _⟩ => have hidx : (⟨(swap91 ⟨28 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨29, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨28, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨28, by omega⟩).hH_len (allCubes ⟨28, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨29, _⟩ => have hidx : (⟨(swap91 ⟨29 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨28, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨28, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨28, by omega⟩).hH_len (allCubes ⟨28, by omega⟩).hH_rlen i j]
  | ⟨30, _⟩ => have hidx : (⟨(swap91 ⟨30 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨27, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨27, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨27, by omega⟩).hH_len (allCubes ⟨27, by omega⟩).hH_rlen i j]
  | ⟨31, _⟩ => have hidx : (⟨(swap91 ⟨31 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨26, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨26, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨26, by omega⟩).hH_len (allCubes ⟨26, by omega⟩).hH_rlen i j]
  | ⟨32, _⟩ => have hidx : (⟨(swap91 ⟨32 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨25, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨25, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨25, by omega⟩).hH_len (allCubes ⟨25, by omega⟩).hH_rlen i j]
  | ⟨33, _⟩ => have hidx : (⟨(swap91 ⟨33 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨41, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨33, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨33, by omega⟩).hH_len (allCubes ⟨33, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨34, _⟩ => have hidx : (⟨(swap91 ⟨34 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨40, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨34, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨34, by omega⟩).hH_len (allCubes ⟨34, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨35, _⟩ => have hidx : (⟨(swap91 ⟨35 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨39, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨35, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨35, by omega⟩).hH_len (allCubes ⟨35, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨36, _⟩ => have hidx : (⟨(swap91 ⟨36 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨38, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨36, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨36, by omega⟩).hH_len (allCubes ⟨36, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨37, _⟩ => have hidx : (⟨(swap91 ⟨37 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨37, by omega⟩ := Fin.ext rfl; rw [hidx]; have hself : swapMat91 Cert.Shard21.Hu_37 = Cert.Shard21.Hu_37 := eqMatNat_eq (by have hc := Cert.Shard21.ok_core_37; simp only [Bool.and_eq_true] at hc; exact hc.1.2); have h1 := swapMat91_getD Cert.Shard21.Hu_37 (allCubes ⟨37, by omega⟩).hH_len (allCubes ⟨37, by omega⟩).hH_rlen i j; rw [hself] at h1; exact h1.symm
  | ⟨38, _⟩ => have hidx : (⟨(swap91 ⟨38 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨36, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨36, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨36, by omega⟩).hH_len (allCubes ⟨36, by omega⟩).hH_rlen i j]
  | ⟨39, _⟩ => have hidx : (⟨(swap91 ⟨39 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨35, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨35, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨35, by omega⟩).hH_len (allCubes ⟨35, by omega⟩).hH_rlen i j]
  | ⟨40, _⟩ => have hidx : (⟨(swap91 ⟨40 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨34, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨34, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨34, by omega⟩).hH_len (allCubes ⟨34, by omega⟩).hH_rlen i j]
  | ⟨41, _⟩ => have hidx : (⟨(swap91 ⟨41 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨33, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨33, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨33, by omega⟩).hH_len (allCubes ⟨33, by omega⟩).hH_rlen i j]
  | ⟨42, _⟩ => have hidx : (⟨(swap91 ⟨42 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨51, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨42, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨42, by omega⟩).hH_len (allCubes ⟨42, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨43, _⟩ => have hidx : (⟨(swap91 ⟨43 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨50, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨43, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨43, by omega⟩).hH_len (allCubes ⟨43, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨44, _⟩ => have hidx : (⟨(swap91 ⟨44 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨49, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨44, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨44, by omega⟩).hH_len (allCubes ⟨44, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨45, _⟩ => have hidx : (⟨(swap91 ⟨45 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨48, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨45, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨45, by omega⟩).hH_len (allCubes ⟨45, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨46, _⟩ => have hidx : (⟨(swap91 ⟨46 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨47, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨46, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨46, by omega⟩).hH_len (allCubes ⟨46, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨47, _⟩ => have hidx : (⟨(swap91 ⟨47 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨46, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨46, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨46, by omega⟩).hH_len (allCubes ⟨46, by omega⟩).hH_rlen i j]
  | ⟨48, _⟩ => have hidx : (⟨(swap91 ⟨48 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨45, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨45, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨45, by omega⟩).hH_len (allCubes ⟨45, by omega⟩).hH_rlen i j]
  | ⟨49, _⟩ => have hidx : (⟨(swap91 ⟨49 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨44, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨44, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨44, by omega⟩).hH_len (allCubes ⟨44, by omega⟩).hH_rlen i j]
  | ⟨50, _⟩ => have hidx : (⟨(swap91 ⟨50 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨43, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨43, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨43, by omega⟩).hH_len (allCubes ⟨43, by omega⟩).hH_rlen i j]
  | ⟨51, _⟩ => have hidx : (⟨(swap91 ⟨51 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨42, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨42, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨42, by omega⟩).hH_len (allCubes ⟨42, by omega⟩).hH_rlen i j]
  | ⟨52, _⟩ => have hidx : (⟨(swap91 ⟨52 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨62, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨52, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨52, by omega⟩).hH_len (allCubes ⟨52, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨53, _⟩ => have hidx : (⟨(swap91 ⟨53 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨61, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨53, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨53, by omega⟩).hH_len (allCubes ⟨53, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨54, _⟩ => have hidx : (⟨(swap91 ⟨54 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨60, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨54, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨54, by omega⟩).hH_len (allCubes ⟨54, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨55, _⟩ => have hidx : (⟨(swap91 ⟨55 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨59, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨55, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨55, by omega⟩).hH_len (allCubes ⟨55, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨56, _⟩ => have hidx : (⟨(swap91 ⟨56 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨58, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨56, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨56, by omega⟩).hH_len (allCubes ⟨56, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨57, _⟩ => have hidx : (⟨(swap91 ⟨57 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨57, by omega⟩ := Fin.ext rfl; rw [hidx]; have hself : swapMat91 Cert.Shard21.Hu_57 = Cert.Shard21.Hu_57 := eqMatNat_eq (by have hc := Cert.Shard21.ok_core_57; simp only [Bool.and_eq_true] at hc; exact hc.1.2); have h1 := swapMat91_getD Cert.Shard21.Hu_57 (allCubes ⟨57, by omega⟩).hH_len (allCubes ⟨57, by omega⟩).hH_rlen i j; rw [hself] at h1; exact h1.symm
  | ⟨58, _⟩ => have hidx : (⟨(swap91 ⟨58 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨56, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨56, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨56, by omega⟩).hH_len (allCubes ⟨56, by omega⟩).hH_rlen i j]
  | ⟨59, _⟩ => have hidx : (⟨(swap91 ⟨59 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨55, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨55, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨55, by omega⟩).hH_len (allCubes ⟨55, by omega⟩).hH_rlen i j]
  | ⟨60, _⟩ => have hidx : (⟨(swap91 ⟨60 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨54, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨54, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨54, by omega⟩).hH_len (allCubes ⟨54, by omega⟩).hH_rlen i j]
  | ⟨61, _⟩ => have hidx : (⟨(swap91 ⟨61 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨53, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨53, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨53, by omega⟩).hH_len (allCubes ⟨53, by omega⟩).hH_rlen i j]
  | ⟨62, _⟩ => have hidx : (⟨(swap91 ⟨62 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨52, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨52, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨52, by omega⟩).hH_len (allCubes ⟨52, by omega⟩).hH_rlen i j]
  | ⟨63, _⟩ => have hidx : (⟨(swap91 ⟨63 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨74, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨63, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨63, by omega⟩).hH_len (allCubes ⟨63, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨64, _⟩ => have hidx : (⟨(swap91 ⟨64 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨73, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨64, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨64, by omega⟩).hH_len (allCubes ⟨64, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨65, _⟩ => have hidx : (⟨(swap91 ⟨65 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨72, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨65, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨65, by omega⟩).hH_len (allCubes ⟨65, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨66, _⟩ => have hidx : (⟨(swap91 ⟨66 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨71, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨66, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨66, by omega⟩).hH_len (allCubes ⟨66, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨67, _⟩ => have hidx : (⟨(swap91 ⟨67 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨70, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨67, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨67, by omega⟩).hH_len (allCubes ⟨67, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨68, _⟩ => have hidx : (⟨(swap91 ⟨68 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨69, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨68, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨68, by omega⟩).hH_len (allCubes ⟨68, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨69, _⟩ => have hidx : (⟨(swap91 ⟨69 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨68, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨68, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨68, by omega⟩).hH_len (allCubes ⟨68, by omega⟩).hH_rlen i j]
  | ⟨70, _⟩ => have hidx : (⟨(swap91 ⟨70 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨67, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨67, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨67, by omega⟩).hH_len (allCubes ⟨67, by omega⟩).hH_rlen i j]
  | ⟨71, _⟩ => have hidx : (⟨(swap91 ⟨71 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨66, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨66, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨66, by omega⟩).hH_len (allCubes ⟨66, by omega⟩).hH_rlen i j]
  | ⟨72, _⟩ => have hidx : (⟨(swap91 ⟨72 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨65, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨65, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨65, by omega⟩).hH_len (allCubes ⟨65, by omega⟩).hH_rlen i j]
  | ⟨73, _⟩ => have hidx : (⟨(swap91 ⟨73 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨64, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨64, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨64, by omega⟩).hH_len (allCubes ⟨64, by omega⟩).hH_rlen i j]
  | ⟨74, _⟩ => have hidx : (⟨(swap91 ⟨74 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨63, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨63, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨63, by omega⟩).hH_len (allCubes ⟨63, by omega⟩).hH_rlen i j]
  | ⟨75, _⟩ => have hidx : (⟨(swap91 ⟨75 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨87, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨75, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨75, by omega⟩).hH_len (allCubes ⟨75, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨76, _⟩ => have hidx : (⟨(swap91 ⟨76 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨86, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨76, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨76, by omega⟩).hH_len (allCubes ⟨76, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨77, _⟩ => have hidx : (⟨(swap91 ⟨77 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨85, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨77, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨77, by omega⟩).hH_len (allCubes ⟨77, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨78, _⟩ => have hidx : (⟨(swap91 ⟨78 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨84, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨78, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨78, by omega⟩).hH_len (allCubes ⟨78, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨79, _⟩ => have hidx : (⟨(swap91 ⟨79 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨83, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨79, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨79, by omega⟩).hH_len (allCubes ⟨79, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨80, _⟩ => have hidx : (⟨(swap91 ⟨80 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨82, by omega⟩ := Fin.ext rfl; rw [hidx]; change ((swapMat91 (allCubes ⟨80, by omega⟩).Hu).getD (swap91 i).val []).getD (swap91 j).val 0 = _; rw [swapMat91_getD _ (allCubes ⟨80, by omega⟩).hH_len (allCubes ⟨80, by omega⟩).hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
  | ⟨81, _⟩ => have hidx : (⟨(swap91 ⟨81 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨81, by omega⟩ := Fin.ext rfl; rw [hidx]; have hself : swapMat91 Cert.Shard21.Hu_81 = Cert.Shard21.Hu_81 := eqMatNat_eq (by have hc := Cert.Shard21.ok_core_81; simp only [Bool.and_eq_true] at hc; exact hc.1.2); have h1 := swapMat91_getD Cert.Shard21.Hu_81 (allCubes ⟨81, by omega⟩).hH_len (allCubes ⟨81, by omega⟩).hH_rlen i j; rw [hself] at h1; exact h1.symm
  | ⟨82, _⟩ => have hidx : (⟨(swap91 ⟨82 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨80, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨80, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨80, by omega⟩).hH_len (allCubes ⟨80, by omega⟩).hH_rlen i j]
  | ⟨83, _⟩ => have hidx : (⟨(swap91 ⟨83 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨79, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨79, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨79, by omega⟩).hH_len (allCubes ⟨79, by omega⟩).hH_rlen i j]
  | ⟨84, _⟩ => have hidx : (⟨(swap91 ⟨84 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨78, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨78, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨78, by omega⟩).hH_len (allCubes ⟨78, by omega⟩).hH_rlen i j]
  | ⟨85, _⟩ => have hidx : (⟨(swap91 ⟨85 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨77, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨77, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨77, by omega⟩).hH_len (allCubes ⟨77, by omega⟩).hH_rlen i j]
  | ⟨86, _⟩ => have hidx : (⟨(swap91 ⟨86 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨76, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨76, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨76, by omega⟩).hH_len (allCubes ⟨76, by omega⟩).hH_rlen i j]
  | ⟨87, _⟩ => have hidx : (⟨(swap91 ⟨87 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨75, by omega⟩ := Fin.ext rfl; rw [hidx]; change _ = ((swapMat91 (allCubes ⟨75, by omega⟩).Hu).getD i.val []).getD j.val 0; rw [swapMat91_getD _ (allCubes ⟨75, by omega⟩).hH_len (allCubes ⟨75, by omega⟩).hH_rlen i j]
  | ⟨_ + 88, h⟩ => exact absurd h (by omega)

theorem bohrRadius_c59a_certified :
    IsBohrAdmissible (2101 / 6938) ∧ (2101 / 6938 : ℝ) ≤ bohrRadius := by
  have hmain := Cert.MainData.ok_main
  simp only [Bool.and_eq_true] at hmain
  rcases hmain with ⟨⟨⟨hZ0, hL⟩, hLc⟩, hResDom⟩
  have hass := Cert.AssemblyCheck.ok_assembly
  simp only [Bool.and_eq_true] at hass
  rcases hass with ⟨⟨htotP_b, htotS_b⟩, hGlobal⟩
  have htotP_eq := eqNatList_eq htotP_b
  have htotS_eq := eqNatList_eq htotS_b
  rcases shardSQ_spec (c0 := ⟨0, by omega⟩) (c1 := ⟨2, by omega⟩) (c2 := ⟨3, by omega⟩) (c3 := ⟨6, by omega⟩) Cert.Shard00.ok_SQ with ⟨hPl0, hSl0, hPe0, hSe0⟩
  rcases shardSQ_spec (c0 := ⟨4, by omega⟩) (c1 := ⟨5, by omega⟩) (c2 := ⟨7, by omega⟩) (c3 := ⟨11, by omega⟩) Cert.Shard01.ok_SQ with ⟨hPl1, hSl1, hPe1, hSe1⟩
  rcases shardSQ_spec (c0 := ⟨8, by omega⟩) (c1 := ⟨10, by omega⟩) (c2 := ⟨12, by omega⟩) (c3 := ⟨17, by omega⟩) Cert.Shard02.ok_SQ with ⟨hPl2, hSl2, hPe2, hSe2⟩
  rcases shardSQ_spec (c0 := ⟨13, by omega⟩) (c1 := ⟨16, by omega⟩) (c2 := ⟨14, by omega⟩) (c3 := ⟨15, by omega⟩) Cert.Shard03.ok_SQ with ⟨hPl3, hSl3, hPe3, hSe3⟩
  rcases shardSQ_spec (c0 := ⟨18, by omega⟩) (c1 := ⟨24, by omega⟩) (c2 := ⟨19, by omega⟩) (c3 := ⟨23, by omega⟩) Cert.Shard04.ok_SQ with ⟨hPl4, hSl4, hPe4, hSe4⟩
  rcases shardSQ_spec (c0 := ⟨20, by omega⟩) (c1 := ⟨22, by omega⟩) (c2 := ⟨25, by omega⟩) (c3 := ⟨32, by omega⟩) Cert.Shard05.ok_SQ with ⟨hPl5, hSl5, hPe5, hSe5⟩
  rcases shardSQ_spec (c0 := ⟨26, by omega⟩) (c1 := ⟨31, by omega⟩) (c2 := ⟨27, by omega⟩) (c3 := ⟨30, by omega⟩) Cert.Shard06.ok_SQ with ⟨hPl6, hSl6, hPe6, hSe6⟩
  rcases shardSQ_spec (c0 := ⟨28, by omega⟩) (c1 := ⟨29, by omega⟩) (c2 := ⟨33, by omega⟩) (c3 := ⟨41, by omega⟩) Cert.Shard07.ok_SQ with ⟨hPl7, hSl7, hPe7, hSe7⟩
  rcases shardSQ_spec (c0 := ⟨34, by omega⟩) (c1 := ⟨40, by omega⟩) (c2 := ⟨35, by omega⟩) (c3 := ⟨39, by omega⟩) Cert.Shard08.ok_SQ with ⟨hPl8, hSl8, hPe8, hSe8⟩
  rcases shardSQ_spec (c0 := ⟨36, by omega⟩) (c1 := ⟨38, by omega⟩) (c2 := ⟨42, by omega⟩) (c3 := ⟨51, by omega⟩) Cert.Shard09.ok_SQ with ⟨hPl9, hSl9, hPe9, hSe9⟩
  rcases shardSQ_spec (c0 := ⟨43, by omega⟩) (c1 := ⟨50, by omega⟩) (c2 := ⟨44, by omega⟩) (c3 := ⟨49, by omega⟩) Cert.Shard10.ok_SQ with ⟨hPl10, hSl10, hPe10, hSe10⟩
  rcases shardSQ_spec (c0 := ⟨45, by omega⟩) (c1 := ⟨48, by omega⟩) (c2 := ⟨46, by omega⟩) (c3 := ⟨47, by omega⟩) Cert.Shard11.ok_SQ with ⟨hPl11, hSl11, hPe11, hSe11⟩
  rcases shardSQ_spec (c0 := ⟨52, by omega⟩) (c1 := ⟨62, by omega⟩) (c2 := ⟨53, by omega⟩) (c3 := ⟨61, by omega⟩) Cert.Shard12.ok_SQ with ⟨hPl12, hSl12, hPe12, hSe12⟩
  rcases shardSQ_spec (c0 := ⟨54, by omega⟩) (c1 := ⟨60, by omega⟩) (c2 := ⟨55, by omega⟩) (c3 := ⟨59, by omega⟩) Cert.Shard13.ok_SQ with ⟨hPl13, hSl13, hPe13, hSe13⟩
  rcases shardSQ_spec (c0 := ⟨56, by omega⟩) (c1 := ⟨58, by omega⟩) (c2 := ⟨63, by omega⟩) (c3 := ⟨74, by omega⟩) Cert.Shard14.ok_SQ with ⟨hPl14, hSl14, hPe14, hSe14⟩
  rcases shardSQ_spec (c0 := ⟨64, by omega⟩) (c1 := ⟨73, by omega⟩) (c2 := ⟨65, by omega⟩) (c3 := ⟨72, by omega⟩) Cert.Shard15.ok_SQ with ⟨hPl15, hSl15, hPe15, hSe15⟩
  rcases shardSQ_spec (c0 := ⟨66, by omega⟩) (c1 := ⟨71, by omega⟩) (c2 := ⟨67, by omega⟩) (c3 := ⟨70, by omega⟩) Cert.Shard16.ok_SQ with ⟨hPl16, hSl16, hPe16, hSe16⟩
  rcases shardSQ_spec (c0 := ⟨68, by omega⟩) (c1 := ⟨69, by omega⟩) (c2 := ⟨75, by omega⟩) (c3 := ⟨87, by omega⟩) Cert.Shard17.ok_SQ with ⟨hPl17, hSl17, hPe17, hSe17⟩
  rcases shardSQ_spec (c0 := ⟨76, by omega⟩) (c1 := ⟨86, by omega⟩) (c2 := ⟨77, by omega⟩) (c3 := ⟨85, by omega⟩) Cert.Shard18.ok_SQ with ⟨hPl18, hSl18, hPe18, hSe18⟩
  rcases shardSQ_spec (c0 := ⟨78, by omega⟩) (c1 := ⟨84, by omega⟩) (c2 := ⟨79, by omega⟩) (c3 := ⟨83, by omega⟩) Cert.Shard19.ok_SQ with ⟨hPl19, hSl19, hPe19, hSe19⟩
  rcases shardSQ_spec (c0 := ⟨80, by omega⟩) (c1 := ⟨82, by omega⟩) (c2 := ⟨1, by omega⟩) (c3 := ⟨9, by omega⟩) Cert.Shard20.ok_SQ with ⟨hPl20, hSl20, hPe20, hSe20⟩
  rcases shardSQ_spec (c0 := ⟨21, by omega⟩) (c1 := ⟨37, by omega⟩) (c2 := ⟨57, by omega⟩) (c3 := ⟨81, by omega⟩) Cert.Shard21.ok_SQ with ⟨hPl21, hSl21, hPe21, hSe21⟩
  have hAllPl : ∀ v ∈ Cert.AssemblyCheck.allShardPosRows, v.length = 91 := by
    intro v hv; simp only [Cert.AssemblyCheck.allShardPosRows, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPl0
    · exact hPl1
    · exact hPl2
    · exact hPl3
    · exact hPl4
    · exact hPl5
    · exact hPl6
    · exact hPl7
    · exact hPl8
    · exact hPl9
    · exact hPl10
    · exact hPl11
    · exact hPl12
    · exact hPl13
    · exact hPl14
    · exact hPl15
    · exact hPl16
    · exact hPl17
    · exact hPl18
    · exact hPl19
    · exact hPl20
    · exact hPl21
  have hAllSl : ∀ v ∈ Cert.AssemblyCheck.allShardSAB, v.length = 91 := by
    intro v hv; simp only [Cert.AssemblyCheck.allShardSAB, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSl0
    · exact hSl1
    · exact hSl2
    · exact hSl3
    · exact hSl4
    · exact hSl5
    · exact hSl6
    · exact hSl7
    · exact hSl8
    · exact hSl9
    · exact hSl10
    · exact hSl11
    · exact hSl12
    · exact hSl13
    · exact hSl14
    · exact hSl15
    · exact hSl16
    · exact hSl17
    · exact hSl18
    · exact hSl19
    · exact hSl20
    · exact hSl21
  have htotP_len : Cert.AssemblyCheck.totPosRows.length = 91 := by
    rw [← htotP_eq]; exact sumVecList_len _ hAllPl
  have htotS_len : Cert.AssemblyCheck.totSAB.length = 91 := by
    rw [← htotS_eq]; exact sumVecList_len _ hAllSl
  have htotP_fn : ∀ i : Fin 91, Cert.AssemblyCheck.totPosRows.getD i.val 0 =
      ∑ k : Fin 88, (cubePosRows (allCubes k).R (allCubes k).Acols (allCubes k).Bcols
        (allCubes k).Au (allCubes k).Bu (allCubes k).dP (allCubes k).dQ).getD i.val 0 := by
    intro i
    rw [← htotP_eq, sumVecList_getD _ hAllPl i.val i.isLt, sum_fin88_eq_shardOrder]
    simp only [Cert.AssemblyCheck.allShardPosRows, shardOrder, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hPe0 i, hPe1 i, hPe2 i, hPe3 i, hPe4 i, hPe5 i, hPe6 i, hPe7 i, hPe8 i, hPe9 i, hPe10 i, hPe11 i, hPe12 i, hPe13 i, hPe14 i, hPe15 i, hPe16 i, hPe17 i, hPe18 i, hPe19 i, hPe20 i, hPe21 i, add_assoc, add_zero]
  have htotS_fn : ∀ i : Fin 91, Cert.AssemblyCheck.totSAB.getD i.val 0 =
      ∑ k : Fin 88, ((allCubes k).sA.getD i.val 0 + (allCubes k).sB.getD i.val 0) := by
    intro i
    rw [← htotS_eq, sumVecList_getD _ hAllSl i.val i.isLt, sum_fin88_eq_shardOrder]
    simp only [Cert.AssemblyCheck.allShardSAB, shardOrder, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hSe0 i, hSe1 i, hSe2 i, hSe3 i, hSe4 i, hSe5 i, hSe6 i, hSe7 i, hSe8 i, hSe9 i, hSe10 i, hSe11 i, hSe12 i, hSe13 i, hSe14 i, hSe15 i, hSe16 i, hSe17 i, hSe18 i, hSe19 i, hSe20 i, hSe21 i, add_assoc, add_zero]
  exact main_bohr_from_verified_cert allCubes allCubes_H_swap
    Cert.MainData.Z0u Cert.MainData.Lu Cert.MainData.ResPos Cert.MainData.ResNeg
    Cert.MainData.sL Cert.MainData.Lcols Cert.AssemblyCheck.totPosRows Cert.AssemblyCheck.totSAB
    hZ0 hL hLc hResDom htotP_len htotP_fn htotS_len htotS_fn hGlobal

end Optim.BohrRadius
