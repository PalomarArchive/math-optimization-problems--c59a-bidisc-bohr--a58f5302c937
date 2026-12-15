module

public import BidiscBohr.CertFinalBridge
public import BidiscBohr.Cert.AssemblyCheck

@[expose] public section

namespace Optim.BohrRadius

private def mkCubeCertFromCore (k : Fin 88) (R : ℕ) (Au Bu : List (List ℕ))
    (sA sB Acols Bcols : List ℕ) (Hu Epos Eneg : List (List ℕ)) (dP dQ : List ℕ)
    (hcore : CubeCoreValid k.val R Au Bu sA sB Acols Bcols Hu Epos Eneg dP dQ)
    (hHspec : Hu.length = 91 ∧ (∀ r ∈ Hu, r.length = 91) ∧
      (∀ j < 91, (Hu.getD 0 []).getD j 0 = certOH) ∧
      (∀ i < 91, (Hu.getD i []).getD 0 0 = if i = k.val + 3 then certOH + rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0 else certOH) ∧
      (∀ i < 91, ∀ j < 91, (Hu.getD i []).getD j 0 < certM63)) :
    CubeCert k :=
  { R := R, hR := hcore.1, Au := Au, Bu := Bu, sA := sA, sB := sB,
    Acols := Acols, Bcols := Bcols, Hu := Hu, Epos := Epos, Eneg := Eneg, dP := dP, dQ := dQ,
    hA := hcore.2.1, hB := hcore.2.2.1, hAc := hcore.2.2.2.1, hBc := hcore.2.2.2.2.1,
    hH_len := hHspec.1, hH_rlen := hHspec.2.1, hH_row0 := hHspec.2.2.1,
    hH_col0 := hHspec.2.2.2.1, hH_lt := hHspec.2.2.2.2,
    hErr := hcore.2.2.2.2.2.1, hAB := hcore.2.2.2.2.2.2 }

private lemma mkHSpecFromCheck (k : Fin 88) {Hu : List (List ℕ)}
    (hH : checkHMat k.val (cubeRHalfList.getD k.val 0) Hu = true) :
    Hu.length = 91 ∧ (∀ r ∈ Hu, r.length = 91) ∧
    (∀ j < 91, (Hu.getD 0 []).getD j 0 = certOH) ∧
    (∀ i < 91, (Hu.getD i []).getD 0 0 = if i = k.val + 3 then certOH + rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0 else certOH) ∧
    (∀ i < 91, ∀ j < 91, (Hu.getD i []).getD j 0 < certM63) := by
  have hdeg : (mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2 ≤ 12 :=
    (mons91_bij _ _).mpr ⟨⟨k.val + 3, by omega⟩, rfl⟩
  have hrH_lt : cubeRHalfList.getD k.val 0 < certOH := by
    rw [cubeRHalfList_eq k]; exact rHalfIntList_lt_certOH _ hdeg
  rcases checkHMat_spec hrH_lt hH with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, fun i hi => by rw [h4 i hi, cubeRHalfList_eq k], h5⟩

private lemma mkPairCubes (k sk : Fin 88)
    (hsk : swap91 ⟨k.val + 3, by omega⟩ = ⟨sk.val + 3, by omega⟩)
    {shPos shSAB : List ℕ} (h : PairShardValid k.val sk.val shPos shSAB) :
    ∃ (c1 : CubeCert k) (c2 : CubeCert sk),
      c2.Hu = swapMat91 c1.Hu ∧
      shPos.length = 91 ∧ shSAB.length = 91 ∧
      (∀ i : Fin 91, shPos.getD i.val 0 =
        (cubePosRows c1.R c1.Acols c1.Bcols c1.Au c1.Bu c1.dP c1.dQ).getD i.val 0 +
        (cubePosRows c2.R c2.Acols c2.Bcols c2.Au c2.Bu c2.dP c2.dQ).getD i.val 0) ∧
      (∀ i : Fin 91, shSAB.getD i.val 0 =
        (c1.sA.getD i.val 0 + c1.sB.getD i.val 0) +
        (c2.sA.getD i.val 0 + c2.sB.getD i.val 0)) := by
  rcases h with ⟨R1, Au1, Bu1, sA1, sB1, Ac1, Bc1, Hu1, Ep1, En1, dP1, dQ1,
                 R2, Au2, Bu2, sA2, sB2, Ac2, Bc2, Ep2, En2, dP2, dQ2,
                 hc1, hH1, hc2, hPos, hSAB⟩
  have hHs1 := mkHSpecFromCheck k hH1
  have hHs2 := swapMat91_H_props hsk hHs1.1 hHs1.2.1 hHs1.2.2.1 hHs1.2.2.2.1 hHs1.2.2.2.2
  let c1 : CubeCert k := mkCubeCertFromCore k R1 Au1 Bu1 sA1 sB1 Ac1 Bc1 Hu1 Ep1 En1 dP1 dQ1 hc1 hHs1
  let c2 : CubeCert sk := mkCubeCertFromCore sk R2 Au2 Bu2 sA2 sB2 Ac2 Bc2 (swapMat91 Hu1) Ep2 En2 dP2 dQ2 hc2 hHs2
  have hPeq := eqNatList_eq hPos
  have hSeq := eqNatList_eq hSAB
  have hcl1 : (cubePosRows R1 Ac1 Bc1 Au1 Bu1 dP1 dQ1).length = 91 := by
    rcases checkMatRowsBound_spec c1.hA with ⟨h1, _, _, _, _⟩
    rcases checkMatRowsBound_spec c1.hB with ⟨h2, _, _, _, _⟩
    rcases checkCubeErrNorms_spec c1.hErr with ⟨_, _, h3, h4, _, _, _, _, _⟩
    exact cubePosRows_len _ _ _ _ _ _ _ h1 h2 h3 h4
  have hcl2 : (cubePosRows R2 Ac2 Bc2 Au2 Bu2 dP2 dQ2).length = 91 := by
    rcases checkMatRowsBound_spec c2.hA with ⟨h1, _, _, _, _⟩
    rcases checkMatRowsBound_spec c2.hB with ⟨h2, _, _, _, _⟩
    rcases checkCubeErrNorms_spec c2.hErr with ⟨_, _, h3, h4, _, _, _, _, _⟩
    exact cubePosRows_len _ _ _ _ _ _ _ h1 h2 h3 h4
  have hsA1 : sA1.length = 91 := (checkMatRowsBound_spec c1.hA).2.1
  have hsB1 : sB1.length = 91 := (checkMatRowsBound_spec c1.hB).2.1
  have hsA2 : sA2.length = 91 := (checkMatRowsBound_spec c2.hA).2.1
  have hsB2 : sB2.length = 91 := (checkMatRowsBound_spec c2.hB).2.1
  have hzl1 : (zipAddNat sA1 sB1).length = 91 := by rw [zipAddNat_len, hsA1, hsB1, min_self]
  have hzl2 : (zipAddNat sA2 sB2).length = 91 := by rw [zipAddNat_len, hsA2, hsB2, min_self]
  refine ⟨c1, c2, rfl,
          by rw [← hPeq, zipAddNat_len, hcl1, hcl2, min_self],
          by rw [← hSeq, zipAddNat_len, hzl1, hzl2, min_self], ?_, ?_⟩
  · intro i
    rw [← hPeq, zipAddNat_getD _ _ i.val (by rw [hcl1, hcl2]; omega)]
    rfl
  · intro i
    rw [← hSeq, zipAddNat_getD _ _ i.val (by rw [hzl1, hzl2]; omega),
        zipAddNat_getD _ _ i.val (by rw [hsA1, hsB1]; omega),
        zipAddNat_getD _ _ i.val (by rw [hsA2, hsB2]; omega)]
    rfl

private lemma mkSelfCube (k : Fin 88)
    {shPos shSAB : List ℕ} (h : SelfShardValid k.val shPos shSAB) :
    ∃ (c : CubeCert k),
      swapMat91 c.Hu = c.Hu ∧
      shPos.length = 91 ∧ shSAB.length = 91 ∧
      (∀ i : Fin 91, shPos.getD i.val 0 =
        (cubePosRows c.R c.Acols c.Bcols c.Au c.Bu c.dP c.dQ).getD i.val 0) ∧
      (∀ i : Fin 91, shSAB.getD i.val 0 = c.sA.getD i.val 0 + c.sB.getD i.val 0) := by
  rcases h with ⟨R, Au, Bu, sA, sB, Ac, Bc, Hu, Ep, En, dP, dQ, hc, hH, hHsw, hPos, hSAB⟩
  have hHs := mkHSpecFromCheck k hH
  let c : CubeCert k := mkCubeCertFromCore k R Au Bu sA sB Ac Bc Hu Ep En dP dQ hc hHs
  have hPeq := eqNatList_eq hPos
  have hSeq := eqNatList_eq hSAB
  have hcl : (cubePosRows R Ac Bc Au Bu dP dQ).length = 91 := by
    rcases checkMatRowsBound_spec c.hA with ⟨h1, _, _, _, _⟩
    rcases checkMatRowsBound_spec c.hB with ⟨h2, _, _, _, _⟩
    rcases checkCubeErrNorms_spec c.hErr with ⟨_, _, h3, h4, _, _, _, _, _⟩
    exact cubePosRows_len _ _ _ _ _ _ _ h1 h2 h3 h4
  have hsA : sA.length = 91 := (checkMatRowsBound_spec c.hA).2.1
  have hsB : sB.length = 91 := (checkMatRowsBound_spec c.hB).2.1
  refine ⟨c, eqMatNat_eq hHsw, by rw [← hPeq, hcl], by rw [← hSeq, zipAddNat_len, hsA, hsB, min_self], ?_, ?_⟩
  · intro i; rw [← hPeq]; rfl
  · intro i; rw [← hSeq, zipAddNat_getD _ _ i.val (by rw [hsA, hsB]; omega)]; rfl

private lemma add_pair_eq {a b c d e : ℕ} (h1 : a = b + c) (h2 : d = e) :
    a + d = b + (c + e) := by rw [h1, h2, Nat.add_assoc]

private lemma add_one_eq {a b d e : ℕ} (h1 : a = b) (h2 : d = e) :
    a + d = b + e := by rw [h1, h2]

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
  rcases mkPairCubes ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) Cert.Pair00.ok_shard with ⟨c_0, c_2, hsw_0, hPl_0, hSl_0, hPe_0, hSe_0⟩
  rcases mkPairCubes ⟨3, by omega⟩ ⟨6, by omega⟩ (by decide) Cert.Pair01.ok_shard with ⟨c_3, c_6, hsw_3, hPl_1, hSl_1, hPe_1, hSe_1⟩
  rcases mkPairCubes ⟨4, by omega⟩ ⟨5, by omega⟩ (by decide) Cert.Pair02.ok_shard with ⟨c_4, c_5, hsw_4, hPl_2, hSl_2, hPe_2, hSe_2⟩
  rcases mkPairCubes ⟨7, by omega⟩ ⟨11, by omega⟩ (by decide) Cert.Pair03.ok_shard with ⟨c_7, c_11, hsw_7, hPl_3, hSl_3, hPe_3, hSe_3⟩
  rcases mkPairCubes ⟨8, by omega⟩ ⟨10, by omega⟩ (by decide) Cert.Pair04.ok_shard with ⟨c_8, c_10, hsw_8, hPl_4, hSl_4, hPe_4, hSe_4⟩
  rcases mkPairCubes ⟨12, by omega⟩ ⟨17, by omega⟩ (by decide) Cert.Pair05.ok_shard with ⟨c_12, c_17, hsw_12, hPl_5, hSl_5, hPe_5, hSe_5⟩
  rcases mkPairCubes ⟨13, by omega⟩ ⟨16, by omega⟩ (by decide) Cert.Pair06.ok_shard with ⟨c_13, c_16, hsw_13, hPl_6, hSl_6, hPe_6, hSe_6⟩
  rcases mkPairCubes ⟨14, by omega⟩ ⟨15, by omega⟩ (by decide) Cert.Pair07.ok_shard with ⟨c_14, c_15, hsw_14, hPl_7, hSl_7, hPe_7, hSe_7⟩
  rcases mkPairCubes ⟨18, by omega⟩ ⟨24, by omega⟩ (by decide) Cert.Pair08.ok_shard with ⟨c_18, c_24, hsw_18, hPl_8, hSl_8, hPe_8, hSe_8⟩
  rcases mkPairCubes ⟨19, by omega⟩ ⟨23, by omega⟩ (by decide) Cert.Pair09.ok_shard with ⟨c_19, c_23, hsw_19, hPl_9, hSl_9, hPe_9, hSe_9⟩
  rcases mkPairCubes ⟨20, by omega⟩ ⟨22, by omega⟩ (by decide) Cert.Pair10.ok_shard with ⟨c_20, c_22, hsw_20, hPl_10, hSl_10, hPe_10, hSe_10⟩
  rcases mkPairCubes ⟨25, by omega⟩ ⟨32, by omega⟩ (by decide) Cert.Pair11.ok_shard with ⟨c_25, c_32, hsw_25, hPl_11, hSl_11, hPe_11, hSe_11⟩
  rcases mkPairCubes ⟨26, by omega⟩ ⟨31, by omega⟩ (by decide) Cert.Pair12.ok_shard with ⟨c_26, c_31, hsw_26, hPl_12, hSl_12, hPe_12, hSe_12⟩
  rcases mkPairCubes ⟨27, by omega⟩ ⟨30, by omega⟩ (by decide) Cert.Pair13.ok_shard with ⟨c_27, c_30, hsw_27, hPl_13, hSl_13, hPe_13, hSe_13⟩
  rcases mkPairCubes ⟨28, by omega⟩ ⟨29, by omega⟩ (by decide) Cert.Pair14.ok_shard with ⟨c_28, c_29, hsw_28, hPl_14, hSl_14, hPe_14, hSe_14⟩
  rcases mkPairCubes ⟨33, by omega⟩ ⟨41, by omega⟩ (by decide) Cert.Pair15.ok_shard with ⟨c_33, c_41, hsw_33, hPl_15, hSl_15, hPe_15, hSe_15⟩
  rcases mkPairCubes ⟨34, by omega⟩ ⟨40, by omega⟩ (by decide) Cert.Pair16.ok_shard with ⟨c_34, c_40, hsw_34, hPl_16, hSl_16, hPe_16, hSe_16⟩
  rcases mkPairCubes ⟨35, by omega⟩ ⟨39, by omega⟩ (by decide) Cert.Pair17.ok_shard with ⟨c_35, c_39, hsw_35, hPl_17, hSl_17, hPe_17, hSe_17⟩
  rcases mkPairCubes ⟨36, by omega⟩ ⟨38, by omega⟩ (by decide) Cert.Pair18.ok_shard with ⟨c_36, c_38, hsw_36, hPl_18, hSl_18, hPe_18, hSe_18⟩
  rcases mkPairCubes ⟨42, by omega⟩ ⟨51, by omega⟩ (by decide) Cert.Pair19.ok_shard with ⟨c_42, c_51, hsw_42, hPl_19, hSl_19, hPe_19, hSe_19⟩
  rcases mkPairCubes ⟨43, by omega⟩ ⟨50, by omega⟩ (by decide) Cert.Pair20.ok_shard with ⟨c_43, c_50, hsw_43, hPl_20, hSl_20, hPe_20, hSe_20⟩
  rcases mkPairCubes ⟨44, by omega⟩ ⟨49, by omega⟩ (by decide) Cert.Pair21.ok_shard with ⟨c_44, c_49, hsw_44, hPl_21, hSl_21, hPe_21, hSe_21⟩
  rcases mkPairCubes ⟨45, by omega⟩ ⟨48, by omega⟩ (by decide) Cert.Pair22.ok_shard with ⟨c_45, c_48, hsw_45, hPl_22, hSl_22, hPe_22, hSe_22⟩
  rcases mkPairCubes ⟨46, by omega⟩ ⟨47, by omega⟩ (by decide) Cert.Pair23.ok_shard with ⟨c_46, c_47, hsw_46, hPl_23, hSl_23, hPe_23, hSe_23⟩
  rcases mkPairCubes ⟨52, by omega⟩ ⟨62, by omega⟩ (by decide) Cert.Pair24.ok_shard with ⟨c_52, c_62, hsw_52, hPl_24, hSl_24, hPe_24, hSe_24⟩
  rcases mkPairCubes ⟨53, by omega⟩ ⟨61, by omega⟩ (by decide) Cert.Pair25.ok_shard with ⟨c_53, c_61, hsw_53, hPl_25, hSl_25, hPe_25, hSe_25⟩
  rcases mkPairCubes ⟨54, by omega⟩ ⟨60, by omega⟩ (by decide) Cert.Pair26.ok_shard with ⟨c_54, c_60, hsw_54, hPl_26, hSl_26, hPe_26, hSe_26⟩
  rcases mkPairCubes ⟨55, by omega⟩ ⟨59, by omega⟩ (by decide) Cert.Pair27.ok_shard with ⟨c_55, c_59, hsw_55, hPl_27, hSl_27, hPe_27, hSe_27⟩
  rcases mkPairCubes ⟨56, by omega⟩ ⟨58, by omega⟩ (by decide) Cert.Pair28.ok_shard with ⟨c_56, c_58, hsw_56, hPl_28, hSl_28, hPe_28, hSe_28⟩
  rcases mkPairCubes ⟨63, by omega⟩ ⟨74, by omega⟩ (by decide) Cert.Pair29.ok_shard with ⟨c_63, c_74, hsw_63, hPl_29, hSl_29, hPe_29, hSe_29⟩
  rcases mkPairCubes ⟨64, by omega⟩ ⟨73, by omega⟩ (by decide) Cert.Pair30.ok_shard with ⟨c_64, c_73, hsw_64, hPl_30, hSl_30, hPe_30, hSe_30⟩
  rcases mkPairCubes ⟨65, by omega⟩ ⟨72, by omega⟩ (by decide) Cert.Pair31.ok_shard with ⟨c_65, c_72, hsw_65, hPl_31, hSl_31, hPe_31, hSe_31⟩
  rcases mkPairCubes ⟨66, by omega⟩ ⟨71, by omega⟩ (by decide) Cert.Pair32.ok_shard with ⟨c_66, c_71, hsw_66, hPl_32, hSl_32, hPe_32, hSe_32⟩
  rcases mkPairCubes ⟨67, by omega⟩ ⟨70, by omega⟩ (by decide) Cert.Pair33.ok_shard with ⟨c_67, c_70, hsw_67, hPl_33, hSl_33, hPe_33, hSe_33⟩
  rcases mkPairCubes ⟨68, by omega⟩ ⟨69, by omega⟩ (by decide) Cert.Pair34.ok_shard with ⟨c_68, c_69, hsw_68, hPl_34, hSl_34, hPe_34, hSe_34⟩
  rcases mkPairCubes ⟨75, by omega⟩ ⟨87, by omega⟩ (by decide) Cert.Pair35.ok_shard with ⟨c_75, c_87, hsw_75, hPl_35, hSl_35, hPe_35, hSe_35⟩
  rcases mkPairCubes ⟨76, by omega⟩ ⟨86, by omega⟩ (by decide) Cert.Pair36.ok_shard with ⟨c_76, c_86, hsw_76, hPl_36, hSl_36, hPe_36, hSe_36⟩
  rcases mkPairCubes ⟨77, by omega⟩ ⟨85, by omega⟩ (by decide) Cert.Pair37.ok_shard with ⟨c_77, c_85, hsw_77, hPl_37, hSl_37, hPe_37, hSe_37⟩
  rcases mkPairCubes ⟨78, by omega⟩ ⟨84, by omega⟩ (by decide) Cert.Pair38.ok_shard with ⟨c_78, c_84, hsw_78, hPl_38, hSl_38, hPe_38, hSe_38⟩
  rcases mkPairCubes ⟨79, by omega⟩ ⟨83, by omega⟩ (by decide) Cert.Pair39.ok_shard with ⟨c_79, c_83, hsw_79, hPl_39, hSl_39, hPe_39, hSe_39⟩
  rcases mkPairCubes ⟨80, by omega⟩ ⟨82, by omega⟩ (by decide) Cert.Pair40.ok_shard with ⟨c_80, c_82, hsw_80, hPl_40, hSl_40, hPe_40, hSe_40⟩
  rcases mkSelfCube ⟨1, by omega⟩ Cert.Self00.ok_shard with ⟨c_1, hsf_1, hPl_41, hSl_41, hPe_41, hSe_41⟩
  rcases mkSelfCube ⟨9, by omega⟩ Cert.Self01.ok_shard with ⟨c_9, hsf_9, hPl_42, hSl_42, hPe_42, hSe_42⟩
  rcases mkSelfCube ⟨21, by omega⟩ Cert.Self02.ok_shard with ⟨c_21, hsf_21, hPl_43, hSl_43, hPe_43, hSe_43⟩
  rcases mkSelfCube ⟨37, by omega⟩ Cert.Self03.ok_shard with ⟨c_37, hsf_37, hPl_44, hSl_44, hPe_44, hSe_44⟩
  rcases mkSelfCube ⟨57, by omega⟩ Cert.Self04.ok_shard with ⟨c_57, hsf_57, hPl_45, hSl_45, hPe_45, hSe_45⟩
  rcases mkSelfCube ⟨81, by omega⟩ Cert.Self05.ok_shard with ⟨c_81, hsf_81, hPl_46, hSl_46, hPe_46, hSe_46⟩
  let allCubes : (k : Fin 88) → CubeCert k := fun k => match k with
    | ⟨0, _⟩ => c_0
    | ⟨1, _⟩ => c_1
    | ⟨2, _⟩ => c_2
    | ⟨3, _⟩ => c_3
    | ⟨4, _⟩ => c_4
    | ⟨5, _⟩ => c_5
    | ⟨6, _⟩ => c_6
    | ⟨7, _⟩ => c_7
    | ⟨8, _⟩ => c_8
    | ⟨9, _⟩ => c_9
    | ⟨10, _⟩ => c_10
    | ⟨11, _⟩ => c_11
    | ⟨12, _⟩ => c_12
    | ⟨13, _⟩ => c_13
    | ⟨14, _⟩ => c_14
    | ⟨15, _⟩ => c_15
    | ⟨16, _⟩ => c_16
    | ⟨17, _⟩ => c_17
    | ⟨18, _⟩ => c_18
    | ⟨19, _⟩ => c_19
    | ⟨20, _⟩ => c_20
    | ⟨21, _⟩ => c_21
    | ⟨22, _⟩ => c_22
    | ⟨23, _⟩ => c_23
    | ⟨24, _⟩ => c_24
    | ⟨25, _⟩ => c_25
    | ⟨26, _⟩ => c_26
    | ⟨27, _⟩ => c_27
    | ⟨28, _⟩ => c_28
    | ⟨29, _⟩ => c_29
    | ⟨30, _⟩ => c_30
    | ⟨31, _⟩ => c_31
    | ⟨32, _⟩ => c_32
    | ⟨33, _⟩ => c_33
    | ⟨34, _⟩ => c_34
    | ⟨35, _⟩ => c_35
    | ⟨36, _⟩ => c_36
    | ⟨37, _⟩ => c_37
    | ⟨38, _⟩ => c_38
    | ⟨39, _⟩ => c_39
    | ⟨40, _⟩ => c_40
    | ⟨41, _⟩ => c_41
    | ⟨42, _⟩ => c_42
    | ⟨43, _⟩ => c_43
    | ⟨44, _⟩ => c_44
    | ⟨45, _⟩ => c_45
    | ⟨46, _⟩ => c_46
    | ⟨47, _⟩ => c_47
    | ⟨48, _⟩ => c_48
    | ⟨49, _⟩ => c_49
    | ⟨50, _⟩ => c_50
    | ⟨51, _⟩ => c_51
    | ⟨52, _⟩ => c_52
    | ⟨53, _⟩ => c_53
    | ⟨54, _⟩ => c_54
    | ⟨55, _⟩ => c_55
    | ⟨56, _⟩ => c_56
    | ⟨57, _⟩ => c_57
    | ⟨58, _⟩ => c_58
    | ⟨59, _⟩ => c_59
    | ⟨60, _⟩ => c_60
    | ⟨61, _⟩ => c_61
    | ⟨62, _⟩ => c_62
    | ⟨63, _⟩ => c_63
    | ⟨64, _⟩ => c_64
    | ⟨65, _⟩ => c_65
    | ⟨66, _⟩ => c_66
    | ⟨67, _⟩ => c_67
    | ⟨68, _⟩ => c_68
    | ⟨69, _⟩ => c_69
    | ⟨70, _⟩ => c_70
    | ⟨71, _⟩ => c_71
    | ⟨72, _⟩ => c_72
    | ⟨73, _⟩ => c_73
    | ⟨74, _⟩ => c_74
    | ⟨75, _⟩ => c_75
    | ⟨76, _⟩ => c_76
    | ⟨77, _⟩ => c_77
    | ⟨78, _⟩ => c_78
    | ⟨79, _⟩ => c_79
    | ⟨80, _⟩ => c_80
    | ⟨81, _⟩ => c_81
    | ⟨82, _⟩ => c_82
    | ⟨83, _⟩ => c_83
    | ⟨84, _⟩ => c_84
    | ⟨85, _⟩ => c_85
    | ⟨86, _⟩ => c_86
    | ⟨87, _⟩ => c_87
    | ⟨_ + 88, h⟩ => absurd h (by omega)
  have allCubes_H_swap : ∀ (k : Fin 88) (i j : Fin 91) (hk' : (swap91 ⟨k.val + 3, by omega⟩).val - 3 < 88),
      ((allCubes ⟨(swap91 ⟨k.val + 3, by omega⟩).val - 3, hk'⟩).Hu.getD (swap91 i).val []).getD (swap91 j).val 0 =
      ((allCubes k).Hu.getD i.val []).getD j.val 0 := by
    intro k i j hk'
    match k with
    | ⟨0, _⟩ => have hidx : (⟨(swap91 ⟨0 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨2, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_2.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_0.Hu.getD i.val []).getD j.val 0; rw [hsw_0, swapMat91_getD _ c_0.hH_len c_0.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨1, _⟩ => have hidx : (⟨(swap91 ⟨1 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨1, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_1.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_1.Hu.getD i.val []).getD j.val 0; have h1 := swapMat91_getD c_1.Hu c_1.hH_len c_1.hH_rlen i j; rw [hsf_1] at h1; exact h1.symm
    | ⟨2, _⟩ => have hidx : (⟨(swap91 ⟨2 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨0, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_0.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_2.Hu.getD i.val []).getD j.val 0; rw [hsw_0, swapMat91_getD _ c_0.hH_len c_0.hH_rlen i j]
    | ⟨3, _⟩ => have hidx : (⟨(swap91 ⟨3 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨6, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_6.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_3.Hu.getD i.val []).getD j.val 0; rw [hsw_3, swapMat91_getD _ c_3.hH_len c_3.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨4, _⟩ => have hidx : (⟨(swap91 ⟨4 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨5, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_5.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_4.Hu.getD i.val []).getD j.val 0; rw [hsw_4, swapMat91_getD _ c_4.hH_len c_4.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨5, _⟩ => have hidx : (⟨(swap91 ⟨5 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨4, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_4.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_5.Hu.getD i.val []).getD j.val 0; rw [hsw_4, swapMat91_getD _ c_4.hH_len c_4.hH_rlen i j]
    | ⟨6, _⟩ => have hidx : (⟨(swap91 ⟨6 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨3, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_3.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_6.Hu.getD i.val []).getD j.val 0; rw [hsw_3, swapMat91_getD _ c_3.hH_len c_3.hH_rlen i j]
    | ⟨7, _⟩ => have hidx : (⟨(swap91 ⟨7 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨11, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_11.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_7.Hu.getD i.val []).getD j.val 0; rw [hsw_7, swapMat91_getD _ c_7.hH_len c_7.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨8, _⟩ => have hidx : (⟨(swap91 ⟨8 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨10, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_10.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_8.Hu.getD i.val []).getD j.val 0; rw [hsw_8, swapMat91_getD _ c_8.hH_len c_8.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨9, _⟩ => have hidx : (⟨(swap91 ⟨9 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨9, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_9.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_9.Hu.getD i.val []).getD j.val 0; have h1 := swapMat91_getD c_9.Hu c_9.hH_len c_9.hH_rlen i j; rw [hsf_9] at h1; exact h1.symm
    | ⟨10, _⟩ => have hidx : (⟨(swap91 ⟨10 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨8, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_8.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_10.Hu.getD i.val []).getD j.val 0; rw [hsw_8, swapMat91_getD _ c_8.hH_len c_8.hH_rlen i j]
    | ⟨11, _⟩ => have hidx : (⟨(swap91 ⟨11 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨7, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_7.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_11.Hu.getD i.val []).getD j.val 0; rw [hsw_7, swapMat91_getD _ c_7.hH_len c_7.hH_rlen i j]
    | ⟨12, _⟩ => have hidx : (⟨(swap91 ⟨12 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨17, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_17.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_12.Hu.getD i.val []).getD j.val 0; rw [hsw_12, swapMat91_getD _ c_12.hH_len c_12.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨13, _⟩ => have hidx : (⟨(swap91 ⟨13 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨16, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_16.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_13.Hu.getD i.val []).getD j.val 0; rw [hsw_13, swapMat91_getD _ c_13.hH_len c_13.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨14, _⟩ => have hidx : (⟨(swap91 ⟨14 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨15, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_15.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_14.Hu.getD i.val []).getD j.val 0; rw [hsw_14, swapMat91_getD _ c_14.hH_len c_14.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨15, _⟩ => have hidx : (⟨(swap91 ⟨15 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨14, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_14.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_15.Hu.getD i.val []).getD j.val 0; rw [hsw_14, swapMat91_getD _ c_14.hH_len c_14.hH_rlen i j]
    | ⟨16, _⟩ => have hidx : (⟨(swap91 ⟨16 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨13, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_13.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_16.Hu.getD i.val []).getD j.val 0; rw [hsw_13, swapMat91_getD _ c_13.hH_len c_13.hH_rlen i j]
    | ⟨17, _⟩ => have hidx : (⟨(swap91 ⟨17 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨12, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_12.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_17.Hu.getD i.val []).getD j.val 0; rw [hsw_12, swapMat91_getD _ c_12.hH_len c_12.hH_rlen i j]
    | ⟨18, _⟩ => have hidx : (⟨(swap91 ⟨18 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨24, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_24.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_18.Hu.getD i.val []).getD j.val 0; rw [hsw_18, swapMat91_getD _ c_18.hH_len c_18.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨19, _⟩ => have hidx : (⟨(swap91 ⟨19 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨23, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_23.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_19.Hu.getD i.val []).getD j.val 0; rw [hsw_19, swapMat91_getD _ c_19.hH_len c_19.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨20, _⟩ => have hidx : (⟨(swap91 ⟨20 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨22, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_22.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_20.Hu.getD i.val []).getD j.val 0; rw [hsw_20, swapMat91_getD _ c_20.hH_len c_20.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨21, _⟩ => have hidx : (⟨(swap91 ⟨21 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨21, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_21.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_21.Hu.getD i.val []).getD j.val 0; have h1 := swapMat91_getD c_21.Hu c_21.hH_len c_21.hH_rlen i j; rw [hsf_21] at h1; exact h1.symm
    | ⟨22, _⟩ => have hidx : (⟨(swap91 ⟨22 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨20, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_20.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_22.Hu.getD i.val []).getD j.val 0; rw [hsw_20, swapMat91_getD _ c_20.hH_len c_20.hH_rlen i j]
    | ⟨23, _⟩ => have hidx : (⟨(swap91 ⟨23 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨19, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_19.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_23.Hu.getD i.val []).getD j.val 0; rw [hsw_19, swapMat91_getD _ c_19.hH_len c_19.hH_rlen i j]
    | ⟨24, _⟩ => have hidx : (⟨(swap91 ⟨24 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨18, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_18.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_24.Hu.getD i.val []).getD j.val 0; rw [hsw_18, swapMat91_getD _ c_18.hH_len c_18.hH_rlen i j]
    | ⟨25, _⟩ => have hidx : (⟨(swap91 ⟨25 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨32, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_32.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_25.Hu.getD i.val []).getD j.val 0; rw [hsw_25, swapMat91_getD _ c_25.hH_len c_25.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨26, _⟩ => have hidx : (⟨(swap91 ⟨26 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨31, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_31.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_26.Hu.getD i.val []).getD j.val 0; rw [hsw_26, swapMat91_getD _ c_26.hH_len c_26.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨27, _⟩ => have hidx : (⟨(swap91 ⟨27 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨30, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_30.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_27.Hu.getD i.val []).getD j.val 0; rw [hsw_27, swapMat91_getD _ c_27.hH_len c_27.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨28, _⟩ => have hidx : (⟨(swap91 ⟨28 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨29, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_29.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_28.Hu.getD i.val []).getD j.val 0; rw [hsw_28, swapMat91_getD _ c_28.hH_len c_28.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨29, _⟩ => have hidx : (⟨(swap91 ⟨29 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨28, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_28.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_29.Hu.getD i.val []).getD j.val 0; rw [hsw_28, swapMat91_getD _ c_28.hH_len c_28.hH_rlen i j]
    | ⟨30, _⟩ => have hidx : (⟨(swap91 ⟨30 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨27, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_27.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_30.Hu.getD i.val []).getD j.val 0; rw [hsw_27, swapMat91_getD _ c_27.hH_len c_27.hH_rlen i j]
    | ⟨31, _⟩ => have hidx : (⟨(swap91 ⟨31 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨26, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_26.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_31.Hu.getD i.val []).getD j.val 0; rw [hsw_26, swapMat91_getD _ c_26.hH_len c_26.hH_rlen i j]
    | ⟨32, _⟩ => have hidx : (⟨(swap91 ⟨32 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨25, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_25.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_32.Hu.getD i.val []).getD j.val 0; rw [hsw_25, swapMat91_getD _ c_25.hH_len c_25.hH_rlen i j]
    | ⟨33, _⟩ => have hidx : (⟨(swap91 ⟨33 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨41, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_41.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_33.Hu.getD i.val []).getD j.val 0; rw [hsw_33, swapMat91_getD _ c_33.hH_len c_33.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨34, _⟩ => have hidx : (⟨(swap91 ⟨34 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨40, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_40.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_34.Hu.getD i.val []).getD j.val 0; rw [hsw_34, swapMat91_getD _ c_34.hH_len c_34.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨35, _⟩ => have hidx : (⟨(swap91 ⟨35 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨39, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_39.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_35.Hu.getD i.val []).getD j.val 0; rw [hsw_35, swapMat91_getD _ c_35.hH_len c_35.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨36, _⟩ => have hidx : (⟨(swap91 ⟨36 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨38, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_38.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_36.Hu.getD i.val []).getD j.val 0; rw [hsw_36, swapMat91_getD _ c_36.hH_len c_36.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨37, _⟩ => have hidx : (⟨(swap91 ⟨37 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨37, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_37.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_37.Hu.getD i.val []).getD j.val 0; have h1 := swapMat91_getD c_37.Hu c_37.hH_len c_37.hH_rlen i j; rw [hsf_37] at h1; exact h1.symm
    | ⟨38, _⟩ => have hidx : (⟨(swap91 ⟨38 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨36, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_36.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_38.Hu.getD i.val []).getD j.val 0; rw [hsw_36, swapMat91_getD _ c_36.hH_len c_36.hH_rlen i j]
    | ⟨39, _⟩ => have hidx : (⟨(swap91 ⟨39 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨35, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_35.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_39.Hu.getD i.val []).getD j.val 0; rw [hsw_35, swapMat91_getD _ c_35.hH_len c_35.hH_rlen i j]
    | ⟨40, _⟩ => have hidx : (⟨(swap91 ⟨40 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨34, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_34.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_40.Hu.getD i.val []).getD j.val 0; rw [hsw_34, swapMat91_getD _ c_34.hH_len c_34.hH_rlen i j]
    | ⟨41, _⟩ => have hidx : (⟨(swap91 ⟨41 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨33, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_33.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_41.Hu.getD i.val []).getD j.val 0; rw [hsw_33, swapMat91_getD _ c_33.hH_len c_33.hH_rlen i j]
    | ⟨42, _⟩ => have hidx : (⟨(swap91 ⟨42 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨51, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_51.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_42.Hu.getD i.val []).getD j.val 0; rw [hsw_42, swapMat91_getD _ c_42.hH_len c_42.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨43, _⟩ => have hidx : (⟨(swap91 ⟨43 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨50, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_50.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_43.Hu.getD i.val []).getD j.val 0; rw [hsw_43, swapMat91_getD _ c_43.hH_len c_43.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨44, _⟩ => have hidx : (⟨(swap91 ⟨44 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨49, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_49.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_44.Hu.getD i.val []).getD j.val 0; rw [hsw_44, swapMat91_getD _ c_44.hH_len c_44.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨45, _⟩ => have hidx : (⟨(swap91 ⟨45 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨48, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_48.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_45.Hu.getD i.val []).getD j.val 0; rw [hsw_45, swapMat91_getD _ c_45.hH_len c_45.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨46, _⟩ => have hidx : (⟨(swap91 ⟨46 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨47, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_47.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_46.Hu.getD i.val []).getD j.val 0; rw [hsw_46, swapMat91_getD _ c_46.hH_len c_46.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨47, _⟩ => have hidx : (⟨(swap91 ⟨47 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨46, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_46.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_47.Hu.getD i.val []).getD j.val 0; rw [hsw_46, swapMat91_getD _ c_46.hH_len c_46.hH_rlen i j]
    | ⟨48, _⟩ => have hidx : (⟨(swap91 ⟨48 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨45, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_45.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_48.Hu.getD i.val []).getD j.val 0; rw [hsw_45, swapMat91_getD _ c_45.hH_len c_45.hH_rlen i j]
    | ⟨49, _⟩ => have hidx : (⟨(swap91 ⟨49 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨44, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_44.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_49.Hu.getD i.val []).getD j.val 0; rw [hsw_44, swapMat91_getD _ c_44.hH_len c_44.hH_rlen i j]
    | ⟨50, _⟩ => have hidx : (⟨(swap91 ⟨50 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨43, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_43.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_50.Hu.getD i.val []).getD j.val 0; rw [hsw_43, swapMat91_getD _ c_43.hH_len c_43.hH_rlen i j]
    | ⟨51, _⟩ => have hidx : (⟨(swap91 ⟨51 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨42, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_42.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_51.Hu.getD i.val []).getD j.val 0; rw [hsw_42, swapMat91_getD _ c_42.hH_len c_42.hH_rlen i j]
    | ⟨52, _⟩ => have hidx : (⟨(swap91 ⟨52 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨62, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_62.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_52.Hu.getD i.val []).getD j.val 0; rw [hsw_52, swapMat91_getD _ c_52.hH_len c_52.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨53, _⟩ => have hidx : (⟨(swap91 ⟨53 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨61, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_61.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_53.Hu.getD i.val []).getD j.val 0; rw [hsw_53, swapMat91_getD _ c_53.hH_len c_53.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨54, _⟩ => have hidx : (⟨(swap91 ⟨54 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨60, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_60.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_54.Hu.getD i.val []).getD j.val 0; rw [hsw_54, swapMat91_getD _ c_54.hH_len c_54.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨55, _⟩ => have hidx : (⟨(swap91 ⟨55 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨59, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_59.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_55.Hu.getD i.val []).getD j.val 0; rw [hsw_55, swapMat91_getD _ c_55.hH_len c_55.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨56, _⟩ => have hidx : (⟨(swap91 ⟨56 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨58, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_58.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_56.Hu.getD i.val []).getD j.val 0; rw [hsw_56, swapMat91_getD _ c_56.hH_len c_56.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨57, _⟩ => have hidx : (⟨(swap91 ⟨57 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨57, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_57.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_57.Hu.getD i.val []).getD j.val 0; have h1 := swapMat91_getD c_57.Hu c_57.hH_len c_57.hH_rlen i j; rw [hsf_57] at h1; exact h1.symm
    | ⟨58, _⟩ => have hidx : (⟨(swap91 ⟨58 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨56, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_56.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_58.Hu.getD i.val []).getD j.val 0; rw [hsw_56, swapMat91_getD _ c_56.hH_len c_56.hH_rlen i j]
    | ⟨59, _⟩ => have hidx : (⟨(swap91 ⟨59 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨55, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_55.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_59.Hu.getD i.val []).getD j.val 0; rw [hsw_55, swapMat91_getD _ c_55.hH_len c_55.hH_rlen i j]
    | ⟨60, _⟩ => have hidx : (⟨(swap91 ⟨60 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨54, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_54.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_60.Hu.getD i.val []).getD j.val 0; rw [hsw_54, swapMat91_getD _ c_54.hH_len c_54.hH_rlen i j]
    | ⟨61, _⟩ => have hidx : (⟨(swap91 ⟨61 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨53, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_53.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_61.Hu.getD i.val []).getD j.val 0; rw [hsw_53, swapMat91_getD _ c_53.hH_len c_53.hH_rlen i j]
    | ⟨62, _⟩ => have hidx : (⟨(swap91 ⟨62 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨52, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_52.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_62.Hu.getD i.val []).getD j.val 0; rw [hsw_52, swapMat91_getD _ c_52.hH_len c_52.hH_rlen i j]
    | ⟨63, _⟩ => have hidx : (⟨(swap91 ⟨63 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨74, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_74.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_63.Hu.getD i.val []).getD j.val 0; rw [hsw_63, swapMat91_getD _ c_63.hH_len c_63.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨64, _⟩ => have hidx : (⟨(swap91 ⟨64 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨73, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_73.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_64.Hu.getD i.val []).getD j.val 0; rw [hsw_64, swapMat91_getD _ c_64.hH_len c_64.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨65, _⟩ => have hidx : (⟨(swap91 ⟨65 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨72, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_72.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_65.Hu.getD i.val []).getD j.val 0; rw [hsw_65, swapMat91_getD _ c_65.hH_len c_65.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨66, _⟩ => have hidx : (⟨(swap91 ⟨66 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨71, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_71.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_66.Hu.getD i.val []).getD j.val 0; rw [hsw_66, swapMat91_getD _ c_66.hH_len c_66.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨67, _⟩ => have hidx : (⟨(swap91 ⟨67 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨70, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_70.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_67.Hu.getD i.val []).getD j.val 0; rw [hsw_67, swapMat91_getD _ c_67.hH_len c_67.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨68, _⟩ => have hidx : (⟨(swap91 ⟨68 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨69, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_69.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_68.Hu.getD i.val []).getD j.val 0; rw [hsw_68, swapMat91_getD _ c_68.hH_len c_68.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨69, _⟩ => have hidx : (⟨(swap91 ⟨69 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨68, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_68.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_69.Hu.getD i.val []).getD j.val 0; rw [hsw_68, swapMat91_getD _ c_68.hH_len c_68.hH_rlen i j]
    | ⟨70, _⟩ => have hidx : (⟨(swap91 ⟨70 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨67, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_67.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_70.Hu.getD i.val []).getD j.val 0; rw [hsw_67, swapMat91_getD _ c_67.hH_len c_67.hH_rlen i j]
    | ⟨71, _⟩ => have hidx : (⟨(swap91 ⟨71 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨66, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_66.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_71.Hu.getD i.val []).getD j.val 0; rw [hsw_66, swapMat91_getD _ c_66.hH_len c_66.hH_rlen i j]
    | ⟨72, _⟩ => have hidx : (⟨(swap91 ⟨72 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨65, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_65.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_72.Hu.getD i.val []).getD j.val 0; rw [hsw_65, swapMat91_getD _ c_65.hH_len c_65.hH_rlen i j]
    | ⟨73, _⟩ => have hidx : (⟨(swap91 ⟨73 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨64, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_64.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_73.Hu.getD i.val []).getD j.val 0; rw [hsw_64, swapMat91_getD _ c_64.hH_len c_64.hH_rlen i j]
    | ⟨74, _⟩ => have hidx : (⟨(swap91 ⟨74 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨63, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_63.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_74.Hu.getD i.val []).getD j.val 0; rw [hsw_63, swapMat91_getD _ c_63.hH_len c_63.hH_rlen i j]
    | ⟨75, _⟩ => have hidx : (⟨(swap91 ⟨75 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨87, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_87.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_75.Hu.getD i.val []).getD j.val 0; rw [hsw_75, swapMat91_getD _ c_75.hH_len c_75.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨76, _⟩ => have hidx : (⟨(swap91 ⟨76 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨86, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_86.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_76.Hu.getD i.val []).getD j.val 0; rw [hsw_76, swapMat91_getD _ c_76.hH_len c_76.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨77, _⟩ => have hidx : (⟨(swap91 ⟨77 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨85, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_85.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_77.Hu.getD i.val []).getD j.val 0; rw [hsw_77, swapMat91_getD _ c_77.hH_len c_77.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨78, _⟩ => have hidx : (⟨(swap91 ⟨78 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨84, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_84.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_78.Hu.getD i.val []).getD j.val 0; rw [hsw_78, swapMat91_getD _ c_78.hH_len c_78.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨79, _⟩ => have hidx : (⟨(swap91 ⟨79 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨83, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_83.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_79.Hu.getD i.val []).getD j.val 0; rw [hsw_79, swapMat91_getD _ c_79.hH_len c_79.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨80, _⟩ => have hidx : (⟨(swap91 ⟨80 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨82, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_82.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_80.Hu.getD i.val []).getD j.val 0; rw [hsw_80, swapMat91_getD _ c_80.hH_len c_80.hH_rlen (swap91 i) (swap91 j), swap91_invol, swap91_invol]
    | ⟨81, _⟩ => have hidx : (⟨(swap91 ⟨81 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨81, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_81.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_81.Hu.getD i.val []).getD j.val 0; have h1 := swapMat91_getD c_81.Hu c_81.hH_len c_81.hH_rlen i j; rw [hsf_81] at h1; exact h1.symm
    | ⟨82, _⟩ => have hidx : (⟨(swap91 ⟨82 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨80, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_80.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_82.Hu.getD i.val []).getD j.val 0; rw [hsw_80, swapMat91_getD _ c_80.hH_len c_80.hH_rlen i j]
    | ⟨83, _⟩ => have hidx : (⟨(swap91 ⟨83 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨79, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_79.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_83.Hu.getD i.val []).getD j.val 0; rw [hsw_79, swapMat91_getD _ c_79.hH_len c_79.hH_rlen i j]
    | ⟨84, _⟩ => have hidx : (⟨(swap91 ⟨84 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨78, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_78.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_84.Hu.getD i.val []).getD j.val 0; rw [hsw_78, swapMat91_getD _ c_78.hH_len c_78.hH_rlen i j]
    | ⟨85, _⟩ => have hidx : (⟨(swap91 ⟨85 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨77, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_77.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_85.Hu.getD i.val []).getD j.val 0; rw [hsw_77, swapMat91_getD _ c_77.hH_len c_77.hH_rlen i j]
    | ⟨86, _⟩ => have hidx : (⟨(swap91 ⟨86 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨76, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_76.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_86.Hu.getD i.val []).getD j.val 0; rw [hsw_76, swapMat91_getD _ c_76.hH_len c_76.hH_rlen i j]
    | ⟨87, _⟩ => have hidx : (⟨(swap91 ⟨87 + 3, by omega⟩).val - 3, hk'⟩ : Fin 88) = ⟨75, by omega⟩ := Fin.ext rfl; rw [hidx]; change (c_75.Hu.getD (swap91 i).val []).getD (swap91 j).val 0 = (c_87.Hu.getD i.val []).getD j.val 0; rw [hsw_75, swapMat91_getD _ c_75.hH_len c_75.hH_rlen i j]
    | ⟨_ + 88, h⟩ => exact absurd h (by omega)
  have hAllPl : ∀ v ∈ Cert.AssemblyCheck.allShardPosRows, v.length = 91 := by
    intro v hv; simp only [Cert.AssemblyCheck.allShardPosRows, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPl_0
    · exact hPl_1
    · exact hPl_2
    · exact hPl_3
    · exact hPl_4
    · exact hPl_5
    · exact hPl_6
    · exact hPl_7
    · exact hPl_8
    · exact hPl_9
    · exact hPl_10
    · exact hPl_11
    · exact hPl_12
    · exact hPl_13
    · exact hPl_14
    · exact hPl_15
    · exact hPl_16
    · exact hPl_17
    · exact hPl_18
    · exact hPl_19
    · exact hPl_20
    · exact hPl_21
    · exact hPl_22
    · exact hPl_23
    · exact hPl_24
    · exact hPl_25
    · exact hPl_26
    · exact hPl_27
    · exact hPl_28
    · exact hPl_29
    · exact hPl_30
    · exact hPl_31
    · exact hPl_32
    · exact hPl_33
    · exact hPl_34
    · exact hPl_35
    · exact hPl_36
    · exact hPl_37
    · exact hPl_38
    · exact hPl_39
    · exact hPl_40
    · exact hPl_41
    · exact hPl_42
    · exact hPl_43
    · exact hPl_44
    · exact hPl_45
    · exact hPl_46
  have hAllSl : ∀ v ∈ Cert.AssemblyCheck.allShardSAB, v.length = 91 := by
    intro v hv; simp only [Cert.AssemblyCheck.allShardSAB, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSl_0
    · exact hSl_1
    · exact hSl_2
    · exact hSl_3
    · exact hSl_4
    · exact hSl_5
    · exact hSl_6
    · exact hSl_7
    · exact hSl_8
    · exact hSl_9
    · exact hSl_10
    · exact hSl_11
    · exact hSl_12
    · exact hSl_13
    · exact hSl_14
    · exact hSl_15
    · exact hSl_16
    · exact hSl_17
    · exact hSl_18
    · exact hSl_19
    · exact hSl_20
    · exact hSl_21
    · exact hSl_22
    · exact hSl_23
    · exact hSl_24
    · exact hSl_25
    · exact hSl_26
    · exact hSl_27
    · exact hSl_28
    · exact hSl_29
    · exact hSl_30
    · exact hSl_31
    · exact hSl_32
    · exact hSl_33
    · exact hSl_34
    · exact hSl_35
    · exact hSl_36
    · exact hSl_37
    · exact hSl_38
    · exact hSl_39
    · exact hSl_40
    · exact hSl_41
    · exact hSl_42
    · exact hSl_43
    · exact hSl_44
    · exact hSl_45
    · exact hSl_46
  have htotP_len : Cert.AssemblyCheck.totPosRows.length = 91 := by
    rw [← htotP_eq]; exact sumVecList_len _ hAllPl
  have htotS_len : Cert.AssemblyCheck.totSAB.length = 91 := by
    rw [← htotS_eq]; exact sumVecList_len _ hAllSl
  have htotP_fn : ∀ i : Fin 91, Cert.AssemblyCheck.totPosRows.getD i.val 0 =
      ∑ k : Fin 88, (cubePosRows (allCubes k).R (allCubes k).Acols (allCubes k).Bcols
        (allCubes k).Au (allCubes k).Bu (allCubes k).dP (allCubes k).dQ).getD i.val 0 := by
    intro i
    rw [← htotP_eq, sumVecList_getD _ hAllPl i.val i.isLt, sum_fin88_eq_shardOrder]
    exact (add_pair_eq (hPe_0 i) (add_pair_eq (hPe_1 i) (add_pair_eq (hPe_2 i) (add_pair_eq (hPe_3 i) (add_pair_eq (hPe_4 i) (add_pair_eq (hPe_5 i) (add_pair_eq (hPe_6 i) (add_pair_eq (hPe_7 i) (add_pair_eq (hPe_8 i) (add_pair_eq (hPe_9 i) (add_pair_eq (hPe_10 i) (add_pair_eq (hPe_11 i) (add_pair_eq (hPe_12 i) (add_pair_eq (hPe_13 i) (add_pair_eq (hPe_14 i) (add_pair_eq (hPe_15 i) (add_pair_eq (hPe_16 i) (add_pair_eq (hPe_17 i) (add_pair_eq (hPe_18 i) (add_pair_eq (hPe_19 i) (add_pair_eq (hPe_20 i) (add_pair_eq (hPe_21 i) (add_pair_eq (hPe_22 i) (add_pair_eq (hPe_23 i) (add_pair_eq (hPe_24 i) (add_pair_eq (hPe_25 i) (add_pair_eq (hPe_26 i) (add_pair_eq (hPe_27 i) (add_pair_eq (hPe_28 i) (add_pair_eq (hPe_29 i) (add_pair_eq (hPe_30 i) (add_pair_eq (hPe_31 i) (add_pair_eq (hPe_32 i) (add_pair_eq (hPe_33 i) (add_pair_eq (hPe_34 i) (add_pair_eq (hPe_35 i) (add_pair_eq (hPe_36 i) (add_pair_eq (hPe_37 i) (add_pair_eq (hPe_38 i) (add_pair_eq (hPe_39 i) (add_pair_eq (hPe_40 i) (add_one_eq (hPe_41 i) (add_one_eq (hPe_42 i) (add_one_eq (hPe_43 i) (add_one_eq (hPe_44 i) (add_one_eq (hPe_45 i) (add_one_eq (hPe_46 i) rfl)))))))))))))))))))))))))))))))))))))))))))))))
  have htotS_fn : ∀ i : Fin 91, Cert.AssemblyCheck.totSAB.getD i.val 0 =
      ∑ k : Fin 88, ((allCubes k).sA.getD i.val 0 + (allCubes k).sB.getD i.val 0) := by
    intro i
    rw [← htotS_eq, sumVecList_getD _ hAllSl i.val i.isLt, sum_fin88_eq_shardOrder]
    exact (add_pair_eq (hSe_0 i) (add_pair_eq (hSe_1 i) (add_pair_eq (hSe_2 i) (add_pair_eq (hSe_3 i) (add_pair_eq (hSe_4 i) (add_pair_eq (hSe_5 i) (add_pair_eq (hSe_6 i) (add_pair_eq (hSe_7 i) (add_pair_eq (hSe_8 i) (add_pair_eq (hSe_9 i) (add_pair_eq (hSe_10 i) (add_pair_eq (hSe_11 i) (add_pair_eq (hSe_12 i) (add_pair_eq (hSe_13 i) (add_pair_eq (hSe_14 i) (add_pair_eq (hSe_15 i) (add_pair_eq (hSe_16 i) (add_pair_eq (hSe_17 i) (add_pair_eq (hSe_18 i) (add_pair_eq (hSe_19 i) (add_pair_eq (hSe_20 i) (add_pair_eq (hSe_21 i) (add_pair_eq (hSe_22 i) (add_pair_eq (hSe_23 i) (add_pair_eq (hSe_24 i) (add_pair_eq (hSe_25 i) (add_pair_eq (hSe_26 i) (add_pair_eq (hSe_27 i) (add_pair_eq (hSe_28 i) (add_pair_eq (hSe_29 i) (add_pair_eq (hSe_30 i) (add_pair_eq (hSe_31 i) (add_pair_eq (hSe_32 i) (add_pair_eq (hSe_33 i) (add_pair_eq (hSe_34 i) (add_pair_eq (hSe_35 i) (add_pair_eq (hSe_36 i) (add_pair_eq (hSe_37 i) (add_pair_eq (hSe_38 i) (add_pair_eq (hSe_39 i) (add_pair_eq (hSe_40 i) (add_one_eq (hSe_41 i) (add_one_eq (hSe_42 i) (add_one_eq (hSe_43 i) (add_one_eq (hSe_44 i) (add_one_eq (hSe_45 i) (add_one_eq (hSe_46 i) rfl)))))))))))))))))))))))))))))))))))))))))))))))
  exact main_bohr_from_verified_cert allCubes allCubes_H_swap
    Cert.MainData.Z0u Cert.MainData.Lu Cert.MainData.ResPos Cert.MainData.ResNeg
    Cert.MainData.sL Cert.MainData.Lcols Cert.AssemblyCheck.totPosRows Cert.AssemblyCheck.totSAB
    hZ0 hL hLc hResDom htotP_len htotP_fn htotS_len htotS_fn hGlobal

end Optim.BohrRadius
