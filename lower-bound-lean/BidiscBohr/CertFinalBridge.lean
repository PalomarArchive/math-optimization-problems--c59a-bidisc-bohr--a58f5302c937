module

public import BidiscBohr.CertSoundness

@[expose] public section

namespace Optim.BohrRadius

open scoped Matrix ComplexOrder

private lemma mons91_swap_deg_bool :
    (List.finRange 91).all (fun i =>
      (mons91 (swap91 i)).1 + (mons91 (swap91 i)).2 == (mons91 i).1 + (mons91 i).2) = true := by
  decide

lemma mons91_swap_deg (i : Fin 91) :
    (mons91 (swap91 i)).1 + (mons91 (swap91 i)).2 = (mons91 i).1 + (mons91 i).2 := by
  exact beq_iff_eq.mp (List.all_eq_true.mp mons91_swap_deg_bool i (List.mem_finRange i))

private lemma cubeRHalfList_eq_bool :
    (List.finRange 88).all (fun k =>
      cubeRHalfList.getD k.val 0 ==
        rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0) = true := by
  decide

lemma cubeRHalfList_eq (k : Fin 88) :
    cubeRHalfList.getD k.val 0 =
      rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0 := by
  exact beq_iff_eq.mp (List.all_eq_true.mp cubeRHalfList_eq_bool k (List.mem_finRange k))

private lemma rHalfIntList_lt_certOH_bool :
    (List.range 13).all (fun d => rHalfIntList.getD d 0 < certOH) = true := by
  decide

lemma rHalfIntList_lt_certOH (d : ℕ) (hd : d ≤ 12) : rHalfIntList.getD d 0 < certOH := by
  exact of_decide_eq_true (List.all_eq_true.mp rHalfIntList_lt_certOH_bool d (List.mem_range.mpr (by omega)))

private lemma smap0Fin_ne_zero_bool :
    (List.finRange 91).all (fun i =>
      match smap0Fin i with
      | none => true
      | some si => si.val != 0) = true := by
  decide

lemma smap0Fin_ne_zero (i : Fin 91) (si : Fin 91) (h : smap0Fin i = some si) : si.val ≠ 0 := by
  have h1 := List.all_eq_true.mp smap0Fin_ne_zero_bool i (List.mem_finRange i)
  rw [h] at h1
  simpa using h1

lemma J0Real_conj_apply (M : Matrix (Fin 91) (Fin 91) ℝ) (i j : Fin 91) :
    (J0Realᵀ * M * J0Real) i j =
      match smap0Fin i, smap0Fin j with
      | some si, some sj => M si sj
      | _, _ => 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, J0Real, Matrix.of_apply]
  cases hj : smap0Fin j with
  | none =>
    cases smap0Fin i <;> exact Finset.sum_eq_zero fun b _ => by simp
  | some sj =>
    rw [Finset.sum_eq_single sj]
    · simp only [↓reduceIte, mul_one]
      cases hi : smap0Fin i with
      | none =>
        exact Finset.sum_eq_zero fun a _ => by simp
      | some si =>
        rw [Finset.sum_eq_single si]
        · simp
        · intro a _ ha
          have hne : si ≠ a := Ne.symm ha
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro b _ hb
      have hne : sj ≠ b := Ne.symm hb
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma checkZ0Row0_spec {row0 : List ℕ} (h : checkZ0Row0 row0 = true) :
    row0.length = 91 ∧
    row0.getD 0 0 = certOH - certBHalfInt ∧
    row0.getD 1 0 = certOH + rHalfIntList.getD 1 0 ∧
    row0.getD 2 0 = certOH + rHalfIntList.getD 1 0 ∧
    ∀ j, 3 ≤ j → j < 91 → row0.getD j 0 = certOH := by
  cases row0 with
  | nil => simp [checkZ0Row0] at h
  | cons c0 r1 =>
    cases r1 with
    | nil => simp [checkZ0Row0] at h
    | cons c1 r2 =>
      cases r2 with
      | nil => simp [checkZ0Row0] at h
      | cons c2 rest =>
        simp only [checkZ0Row0, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, hrest⟩
        rcases checkAllEqNat_spec hrest with ⟨hrlen, hreq⟩
        refine ⟨by simp [hrlen], h0, h1, h2, ?_⟩
        intro j hj3 hj91
        have hidx : (c0 :: c1 :: c2 :: rest).getD j 0 = rest.getD (j - 3) 0 := by
          cases j with
          | zero => omega
          | succ j1 =>
            cases j1 with
            | zero => omega
            | succ j2 =>
              cases j2 with
              | zero => omega
              | succ j3 => rfl
        rw [hidx]
        exact hreq (j - 3) (by omega)

lemma checkZ0RowsLt_spec {n : ℕ} {M : List (List ℕ)} (h : checkZ0RowsLt n M = true) :
    M.length = n ∧ (∀ r ∈ M, r.length = 91) ∧
    (∀ i < n, ∀ j < 91, (M.getD i []).getD j 0 < certM63) := by
  induction n generalizing M with
  | zero =>
    cases M with
    | nil => exact ⟨rfl, by simp, fun i hi => by omega⟩
    | cons _ _ => simp [checkZ0RowsLt] at h
  | succ n ih =>
    cases M with
    | nil => simp [checkZ0RowsLt] at h
    | cons row rs =>
      simp only [checkZ0RowsLt] at h
      split_ifs at h with hr
      rcases checkAllLtLen_spec hr with ⟨hrl, hrlt⟩
      dsimp only [certN] at hrl hrlt
      rcases ih h with ⟨ihl, ihr, ihlt⟩
      refine ⟨by simp [ihl], ?_, ?_⟩
      · intro r hm; rcases List.mem_cons.mp hm with rfl | h'; exact hrl; exact ihr r h'
      · intro i hi j hj
        cases i with
        | zero => exact hrlt j hj
        | succ k => exact ihlt k (by omega) j hj

lemma checkZ0SymCol_spec {Z0u : List (List ℕ)} {i rem j₀ : ℕ} {xs : List ℕ}
    (h : checkZ0SymCol Z0u i rem j₀ xs = true) :
    ∀ d < rem, xs.getD d 0 = (Z0u.getD (j₀ + d) []).getD i 0 := by
  induction rem generalizing j₀ xs with
  | zero => intro d hd; omega
  | succ rem ih =>
    cases xs with
    | nil => simp [checkZ0SymCol] at h
    | cons x xr =>
      simp only [checkZ0SymCol] at h
      split_ifs at h with hx
      intro d hd
      cases d with
      | zero => simpa using beq_iff_eq.mp hx
      | succ d' =>
        have h1 := ih h d' (by omega)
        have heq : j₀ + 1 + d' = j₀ + (d' + 1) := by omega
        simpa [heq] using h1

lemma checkZ0SymRows_spec {Z0u : List (List ℕ)} {rem i₀ : ℕ} {rs : List (List ℕ)}
    (h : checkZ0SymRows Z0u rem i₀ rs = true) :
    ∀ d < rem, ∀ j < 91, (rs.getD d []).getD j 0 = (Z0u.getD j []).getD (i₀ + d) 0 := by
  induction rem generalizing i₀ rs with
  | zero => intro d hd; omega
  | succ rem ih =>
    cases rs with
    | nil => simp [checkZ0SymRows] at h
    | cons row rs' =>
      simp only [checkZ0SymRows] at h
      split_ifs at h with hcol
      intro d hd j hj
      cases d with
      | zero => simpa using checkZ0SymCol_spec hcol j hj
      | succ d' =>
        have h1 := ih h d' (by omega) j hj
        have heq : i₀ + 1 + d' = i₀ + (d' + 1) := by omega
        simpa [heq] using h1

lemma checkZ0Mat_spec {Z0u : List (List ℕ)} (h : checkZ0Mat Z0u = true) :
    Z0u.length = 91 ∧ (∀ r ∈ Z0u, r.length = 91) ∧
    (∀ i < 91, ∀ j < 91, (Z0u.getD i []).getD j 0 < certM63) ∧
    (Z0u.getD 0 []).getD 0 0 = certOH - certBHalfInt ∧
    (Z0u.getD 0 []).getD 1 0 = certOH + rHalfIntList.getD 1 0 ∧
    (Z0u.getD 0 []).getD 2 0 = certOH + rHalfIntList.getD 1 0 ∧
    (∀ j, 3 ≤ j → j < 91 → (Z0u.getD 0 []).getD j 0 = certOH) ∧
    (∀ i j : Fin 91, (Z0u.getD (swap91 i).val []).getD (swap91 j).val 0 = (Z0u.getD i.val []).getD j.val 0) ∧
    (∀ i < 91, ∀ j < 91, (Z0u.getD i []).getD j 0 = (Z0u.getD j []).getD i 0) := by
  cases Z0u with
  | nil => simp [checkZ0Mat] at h
  | cons row0 rs =>
    simp only [checkZ0Mat, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hr0, hlt⟩, hsw⟩, hsym⟩
    rcases checkZ0Row0_spec hr0 with ⟨_, h00, h01, h02, h0ge3⟩
    rcases checkZ0RowsLt_spec hlt with ⟨hlen, hrlen, hent⟩
    dsimp only [certN] at hlen hent
    have hsw_eq : swapMat91 (row0 :: rs) = row0 :: rs := eqMatNat_eq hsw
    have hsw_get : ∀ i j : Fin 91,
        ((row0 :: rs).getD (swap91 i).val []).getD (swap91 j).val 0 =
        ((row0 :: rs).getD i.val []).getD j.val 0 := by
      intro i j
      rw [← swapMat91_getD (row0 :: rs) hlen hrlen i j, hsw_eq]
    have hsym_get := checkZ0SymRows_spec hsym
    dsimp only [certN] at hsym_get
    refine ⟨hlen, hrlen, hent, h00, h01, h02, h0ge3, hsw_get, fun i hi j hj => by simpa using hsym_get i hi j hj⟩

lemma checkResRowAux_spec {i rem j₀ diag off : ℕ} {rp rn : List ℕ}
    (h : checkResRowAux i rem j₀ rp rn diag off = true) :
    rp.length = rem ∧ rn.length = rem ∧
    (∀ d < rem, rp.getD d 0 < certM40 ∧ rn.getD d 0 < certM40) ∧
    (∀ d < rem, j₀ + d = i → rn.getD d 0 = 0) ∧
    (off + ∑ d ∈ Finset.range rem, (if j₀ + d = i then 0 else rp.getD d 0 + rn.getD d 0)) +
      (if i < 3 then 2 else 0) <
      (if j₀ ≤ i ∧ i < j₀ + rem then rp.getD (i - j₀) 0 else diag) := by
  induction rem generalizing j₀ diag off rp rn with
  | zero =>
    cases rp with
    | nil =>
      cases rn with
      | nil =>
        dsimp only [checkResRowAux] at h
        have h' : off + (if i < 3 then 2 else 0) < diag := of_decide_eq_true h
        have hnot : ¬ (j₀ ≤ i ∧ i < j₀) := by omega
        refine ⟨rfl, rfl, fun d hd => by omega, fun d hd => by omega, ?_⟩
        simpa [hnot] using h'
      | cons _ _ => simp [checkResRowAux] at h
    | cons _ _ => simp [checkResRowAux] at h
  | succ rem ih =>
    cases rp with
    | nil => simp [checkResRowAux] at h
    | cons x xr =>
      cases rn with
      | nil => simp [checkResRowAux] at h
      | cons y yr =>
        simp only [checkResRowAux] at h
        split_ifs at h with hx hy hji_eq hy0
        · have heq : j₀ = i := beq_iff_eq.mp hji_eq
          have hy0' : y = 0 := beq_iff_eq.mp hy0
          rcases ih h with ⟨hl1, hl2, hlt, hz, hsum⟩
          refine ⟨by simp [hl1], by simp [hl2], ?_, ?_, ?_⟩
          · intro d hd
            cases d with
            | zero => exact ⟨hx, hy⟩
            | succ d' => exact hlt d' (by omega)
          · intro d hd hdi
            cases d with
            | zero => exact hy0'
            | succ d' => exact hz d' (by omega) (by omega)
          · have hnot : ¬ (j₀ + 1 ≤ i ∧ i < j₀ + 1 + rem) := by omega
            have hcond : j₀ ≤ i ∧ i < j₀ + (rem + 1) := by omega
            have hsub : i - j₀ = 0 := by omega
            simp only [hnot, ↓reduceIte] at hsum
            simp only [hcond, hsub]
            rw [Finset.sum_range_succ']
            have h0 : j₀ + 0 = i := by omega
            have hstep : ∀ d ∈ Finset.range rem,
                (if j₀ + (d + 1) = i then 0 else (x :: xr).getD (d + 1) 0 + (y :: yr).getD (d + 1) 0) =
                (if j₀ + 1 + d = i then 0 else xr.getD d 0 + yr.getD d 0) := by
              intro d _
              have heq2 : j₀ + (d + 1) = j₀ + 1 + d := by omega
              rw [heq2]; rfl
            simp only [h0, ↓reduceIte, add_zero]
            rw [Finset.sum_congr rfl hstep]
            exact hsum
        · have hne : j₀ ≠ i := fun hc => hji_eq (beq_iff_eq.mpr hc)
          rcases ih h with ⟨hl1, hl2, hlt, hz, hsum⟩
          refine ⟨by simp [hl1], by simp [hl2], ?_, ?_, ?_⟩
          · intro d hd
            cases d with
            | zero => exact ⟨hx, hy⟩
            | succ d' => exact hlt d' (by omega)
          · intro d hd hdi
            cases d with
            | zero => omega
            | succ d' => exact hz d' (by omega) (by omega)
          · rw [Finset.sum_range_succ']
            have h0 : j₀ + 0 ≠ i := by omega
            have hstep : ∀ d ∈ Finset.range rem,
                (if j₀ + (d + 1) = i then 0 else (x :: xr).getD (d + 1) 0 + (y :: yr).getD (d + 1) 0) =
                (if j₀ + 1 + d = i then 0 else xr.getD d 0 + yr.getD d 0) := by
              intro d _
              have heq2 : j₀ + (d + 1) = j₀ + 1 + d := by omega
              rw [heq2]; rfl
            simp only [h0, ↓reduceIte]
            rw [Finset.sum_congr rfl hstep]
            have hrx : (x :: xr).getD 0 0 = x := rfl
            have hry : (y :: yr).getD 0 0 = y := rfl
            rw [hrx, hry]
            have hlhs : off + (∑ d ∈ Finset.range rem, (if j₀ + 1 + d = i then 0 else xr.getD d 0 + yr.getD d 0) + (x + y)) +
                (if i < 3 then 2 else 0) =
                off + x + y + ∑ d ∈ Finset.range rem, (if j₀ + 1 + d = i then 0 else xr.getD d 0 + yr.getD d 0) +
                (if i < 3 then 2 else 0) := by omega
            rw [hlhs]
            by_cases hc : j₀ + 1 ≤ i ∧ i < j₀ + 1 + rem
            · have hc2 : j₀ ≤ i ∧ i < j₀ + (rem + 1) := by omega
              have hsub : i - j₀ = (i - (j₀ + 1)) + 1 := by omega
              simp only [hc] at hsum
              simp only [hc2, hsub]
              exact hsum
            · have hc2 : ¬ (j₀ ≤ i ∧ i < j₀ + (rem + 1)) := by omega
              simp only [hc, ↓reduceIte] at hsum
              simp only [hc2, ↓reduceIte]
              exact hsum

lemma checkResDomAux_spec {rem i₀ : ℕ} {ResPos ResNeg : List (List ℕ)}
    (hrem : i₀ + rem = 91)
    (h : checkResDomAux rem i₀ ResPos ResNeg = true) :
    ResPos.length = rem ∧ ResNeg.length = rem ∧
    (∀ r ∈ ResPos, r.length = 91) ∧ (∀ r ∈ ResNeg, r.length = 91) ∧
    (∀ d < rem, ∀ j < 91, (ResPos.getD d []).getD j 0 < certM40 ∧ (ResNeg.getD d []).getD j 0 < certM40) ∧
    (∀ d < rem, (ResNeg.getD d []).getD (i₀ + d) 0 = 0) ∧
    (∀ d < rem,
      (∑ j ∈ Finset.range 91, (if j = i₀ + d then 0 else (ResPos.getD d []).getD j 0 + (ResNeg.getD d []).getD j 0)) +
        (if i₀ + d < 3 then 2 else 0) < (ResPos.getD d []).getD (i₀ + d) 0) := by
  induction rem generalizing i₀ ResPos ResNeg with
  | zero =>
    cases ResPos with
    | nil =>
      cases ResNeg with
      | nil => exact ⟨rfl, rfl, by simp, by simp, fun d hd => by omega, fun d hd => by omega, fun d hd => by omega⟩
      | cons _ _ => simp [checkResDomAux] at h
    | cons _ _ => simp [checkResDomAux] at h
  | succ rem ih =>
    cases ResPos with
    | nil => simp [checkResDomAux] at h
    | cons rp rpr =>
      cases ResNeg with
      | nil => simp [checkResDomAux] at h
      | cons rn rnr =>
        simp only [checkResDomAux] at h
        split_ifs at h with hrow
        rcases checkResRowAux_spec hrow with ⟨hpl, hnl, hlt, hz, hdom⟩
        dsimp only [certN] at hpl hnl hlt hz hdom
        rcases ih (by omega) h with ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩
        refine ⟨by simp [ih1], by simp [ih2], ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr; rcases List.mem_cons.mp hr with rfl | h'; exact hpl; exact ih3 r h'
        · intro r hr; rcases List.mem_cons.mp hr with rfl | h'; exact hnl; exact ih4 r h'
        · intro d hd j hj
          cases d with
          | zero => exact hlt j hj
          | succ d' => exact ih5 d' (by omega) j hj
        · intro d hd
          cases d with
          | zero => exact hz i₀ (by omega) (by omega)
          | succ d' =>
            have h1 := ih6 d' (by omega)
            have heq : i₀ + 1 + d' = i₀ + (d' + 1) := by omega
            simpa [heq] using h1
        · intro d hd
          cases d with
          | zero =>
            have hcond : 0 ≤ i₀ ∧ i₀ < 0 + 91 := by omega
            simp only [hcond, zero_add, Nat.sub_zero] at hdom
            exact hdom
          | succ d' =>
            have h1 := ih7 d' (by omega)
            have heq : i₀ + 1 + d' = i₀ + (d' + 1) := by omega
            simpa [heq] using h1

lemma checkResDom_spec {ResPos ResNeg : List (List ℕ)} (h : checkResDom ResPos ResNeg = true) :
    ResPos.length = 91 ∧ ResNeg.length = 91 ∧
    (∀ r ∈ ResPos, r.length = 91) ∧ (∀ r ∈ ResNeg, r.length = 91) ∧
    (∀ i < 91, ∀ j < 91, (ResPos.getD i []).getD j 0 < certM40 ∧ (ResNeg.getD i []).getD j 0 < certM40) ∧
    (∀ i < 91, (ResNeg.getD i []).getD i 0 = 0) ∧
    (∀ i : Fin 91,
      (∑ j ∈ Finset.univ.erase i, ((ResPos.getD i.val []).getD j.val 0 + (ResNeg.getD i.val []).getD j.val 0)) +
        (if i.val < 3 then 2 else 0) < (ResPos.getD i.val []).getD i.val 0) := by
  unfold checkResDom at h
  dsimp only [certN] at h
  rcases checkResDomAux_spec (by omega) h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, h3, h4, h5, fun i hi => by simpa using h6 i hi, ?_⟩
  intro i
  have hdom := h7 i.val i.isLt
  simp only [zero_add] at hdom
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, ((ResPos.getD i.val []).getD j.val 0 + (ResNeg.getD i.val []).getD j.val 0) =
      ∑ j ∈ Finset.range 91, (if j = i.val then 0 else (ResPos.getD i.val []).getD j 0 + (ResNeg.getD i.val []).getD j 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j = i.val then 0 else (ResPos.getD i.val []).getD j 0 + (ResNeg.getD i.val []).getD j 0)]
    rw [← Finset.add_sum_erase (s := Finset.univ) (a := i) _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j.val ≠ i.val := fun hc => (Finset.mem_erase.mp hj).1 (Fin.ext hc)
    simp only [hne, ↓reduceIte]
  rw [hsum_eq]
  exact hdom

lemma checkGlobalAssemblyRows_getD {Lcols : List ℕ} {totSABPacked sLPacked : ℕ}
    {ResPos ResNeg Z0u Z0sh Lu : List (List ℕ)} {totPosRows totSAB sL : List ℕ}
    (h : checkGlobalAssemblyRows Lcols totSABPacked sLPacked ResPos ResNeg Z0u Z0sh totPosRows Lu totSAB sL = true) :
    ResPos.length = totPosRows.length ∧
    (∀ i < ResPos.length,
      packW76 (ResPos.getD i []) + packW76 (Z0u.getD i []) + totPosRows.getD i 0 +
        linCombNat (Lu.getD i []) Lcols 0 + (certN * certO * certO) * certOnesW76 =
      packW76 (ResNeg.getD i []) + packW76 (Z0sh.getD i []) +
        certO * (totSAB.getD i 0 + sL.getD i 0) * certOnesW76 + certO * (totSABPacked + sLPacked)) := by
  induction ResPos generalizing ResNeg Z0u Z0sh totPosRows Lu totSAB sL with
  | nil =>
    cases ResNeg <;> cases Z0u <;> cases Z0sh <;> cases totPosRows <;> cases Lu <;> cases totSAB <;> cases sL <;>
      first | exact ⟨rfl, fun i hi => by simp at hi⟩ | simp [checkGlobalAssemblyRows] at h
  | cons rp rpr ih =>
    cases ResNeg with
    | nil => simp [checkGlobalAssemblyRows] at h
    | cons rn rnr =>
      cases Z0u with
      | nil => simp [checkGlobalAssemblyRows] at h
      | cons z0 z0r =>
        cases Z0sh with
        | nil => simp [checkGlobalAssemblyRows] at h
        | cons zsh zshr =>
          cases totPosRows with
          | nil => simp [checkGlobalAssemblyRows] at h
          | cons tp tpr =>
            cases Lu with
            | nil => simp [checkGlobalAssemblyRows] at h
            | cons lu lur =>
              cases totSAB with
              | nil => simp [checkGlobalAssemblyRows] at h
              | cons sab sabr =>
                cases sL with
                | nil => simp [checkGlobalAssemblyRows] at h
                | cons sl slr =>
                  simp only [checkGlobalAssemblyRows] at h
                  split_ifs at h with hrow
                  rcases ih h with ⟨ihl, ihg⟩
                  refine ⟨by simp [ihl], ?_⟩
                  intro i hi
                  cases i with
                  | zero => exact beq_iff_eq.mp hrow
                  | succ k => exact ihg k (by simp at hi; omega)

structure CubeCert (k : Fin 88) where
  R : ℕ
  hR : R ≤ 91
  Au : List (List ℕ)
  Bu : List (List ℕ)
  sA : List ℕ
  sB : List ℕ
  Acols : List ℕ
  Bcols : List ℕ
  Hu : List (List ℕ)
  Epos : List (List ℕ)
  Eneg : List (List ℕ)
  dP : List ℕ
  dQ : List ℕ
  hA : checkMatRowsBound R certM30 certN Au sA = true
  hB : checkMatRowsBound R certM30 certN Bu sB = true
  hAc : eqNatList (packColsFromRows R Au) Acols = true
  hBc : eqNatList (packColsFromRows R Bu) Bcols = true
  hH_len : Hu.length = 91
  hH_rlen : ∀ r ∈ Hu, r.length = 91
  hH_row0 : ∀ j < 91, (Hu.getD 0 []).getD j 0 = certOH
  hH_col0 : ∀ i < 91, (Hu.getD i []).getD 0 0 =
    if i = k.val + 3 then
      certOH + rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0
    else certOH
  hH_lt : ∀ i < 91, ∀ j < 91, (Hu.getD i []).getD j 0 < certM63
  hErr : checkCubeErrNorms k.val dP dQ Epos Eneg = true
  hAB : checkCubeABRows R Bcols (packW76 sB) Au sA Epos Eneg Hu (extractShift0Mat Hu) = true

lemma swapMat91_H_props {k sk : Fin 88}
    (hsk : swap91 ⟨k.val + 3, by omega⟩ = ⟨sk.val + 3, by omega⟩)
    {Hu : List (List ℕ)}
    (hlen : Hu.length = 91) (hrlen : ∀ r ∈ Hu, r.length = 91)
    (hrow0 : ∀ j < 91, (Hu.getD 0 []).getD j 0 = certOH)
    (hcol0 : ∀ i < 91, (Hu.getD i []).getD 0 0 =
      if i = k.val + 3 then
        certOH + rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0
      else certOH)
    (hlt : ∀ i < 91, ∀ j < 91, (Hu.getD i []).getD j 0 < certM63) :
    (swapMat91 Hu).length = 91 ∧
    (∀ r ∈ swapMat91 Hu, r.length = 91) ∧
    (∀ j < 91, ((swapMat91 Hu).getD 0 []).getD j 0 = certOH) ∧
    (∀ i < 91, ((swapMat91 Hu).getD i []).getD 0 0 =
      if i = sk.val + 3 then
        certOH + rHalfIntList.getD ((mons91 ⟨sk.val + 3, by omega⟩).1 + (mons91 ⟨sk.val + 3, by omega⟩).2) 0
      else certOH) ∧
    (∀ i < 91, ∀ j < 91, ((swapMat91 Hu).getD i []).getD j 0 < certM63) := by
  have hlen' := swapMat91_len Hu hlen
  refine ⟨hlen', ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_iff_getElem.mp hr with ⟨idx, hidx, rfl⟩
    have hidx91 : idx < 91 := by omega
    have hget : (swapMat91 Hu)[idx] = (swapMat91 Hu).getD idx [] := by
      simp [List.getD_eq_getElem?_getD, hidx]
    rw [hget]
    exact swapMat91_row_len Hu hlen hrlen ⟨idx, hidx91⟩
  · intro j hj
    rw [swapMat91_getD Hu hlen hrlen ⟨0, by omega⟩ ⟨j, hj⟩, swap91_0]
    exact hrow0 (swap91 ⟨j, hj⟩).val (swap91 ⟨j, hj⟩).isLt
  · intro i hi
    rw [swapMat91_getD Hu hlen hrlen ⟨i, hi⟩ ⟨0, by omega⟩, swap91_0]
    rw [hcol0 (swap91 ⟨i, hi⟩).val (swap91 ⟨i, hi⟩).isLt]
    have hdeg : (mons91 ⟨sk.val + 3, by omega⟩).1 + (mons91 ⟨sk.val + 3, by omega⟩).2 =
        (mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2 := by
      rw [← hsk]; exact mons91_swap_deg ⟨k.val + 3, by omega⟩
    rw [hdeg]
    have hiff : (swap91 ⟨i, hi⟩).val = k.val + 3 ↔ i = sk.val + 3 := by
      constructor
      · intro heq
        have hfin : swap91 ⟨i, hi⟩ = ⟨k.val + 3, by omega⟩ := Fin.ext heq
        have := congrArg swap91 hfin
        rw [swap91_invol, hsk] at this
        exact congrArg Fin.val this
      · intro heq
        have hfin : (⟨i, hi⟩ : Fin 91) = ⟨sk.val + 3, by omega⟩ := Fin.ext heq
        rw [hfin, ← hsk, swap91_invol]
    split_ifs <;> first | rfl | (exfalso; tauto)
  · intro i hi j hj
    rw [swapMat91_getD Hu hlen hrlen ⟨i, hi⟩ ⟨j, hj⟩]
    exact hlt _ (swap91 ⟨i, hi⟩).isLt _ (swap91 ⟨j, hj⟩).isLt

private lemma sum_mul_lt_of_bound {R M : ℕ} (a b : ℕ → ℕ)
    (ha : ∀ t < R, a t < M) (hb : ∀ t < R, b t < M) :
    ∑ t ∈ Finset.range R, a t * b t ≤ R * (M * M) := by
  calc ∑ t ∈ Finset.range R, a t * b t
      ≤ ∑ _t ∈ Finset.range R, M * M :=
        Finset.sum_le_sum fun t ht =>
          Nat.mul_le_mul (le_of_lt (ha t (Finset.mem_range.mp ht)))
            (le_of_lt (hb t (Finset.mem_range.mp ht)))
    _ = R * (M * M) := by simp [Finset.sum_const]

private lemma row_len_getD {M : List (List ℕ)} {n m : ℕ}
    (hlen : M.length = n) (hr : ∀ r ∈ M, r.length = m) {i : ℕ} (hi : i < n) :
    (M.getD i []).length = m := by
  have hi' : i < M.length := by omega
  have hmem : M.getD i [] ∈ M := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact List.getElem_mem hi'
  exact hr _ hmem

private lemma certOH_lt_certM63 : certOH < certM63 := by decide

private lemma cubeCert_AB_int {k : Fin 88} (c : CubeCert k) (i j : Fin 91) :
    (((extractShift0Mat c.Hu).getD i.val []).getD j.val 0 : ℤ) - ((c.Hu.getD i.val []).getD j.val 0 : ℤ) -
      ∑ t : Fin c.R, (((c.Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
        (((c.Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ)) =
      ((c.Epos.getD i.val []).getD j.val 0 : ℤ) - ((c.Eneg.getD i.val []).getD j.val 0 : ℤ) := by
  rcases checkMatRowsBound_spec c.hA with ⟨hAl, hsAl, hArl, hAlt, hAsum⟩
  rcases checkMatRowsBound_spec c.hB with ⟨hBl, hsBl, hBrl, hBlt, hBsum⟩
  dsimp only [certN] at hAl hsAl hAlt hAsum hBl hsBl hBlt hBsum
  have hBc_eq : packColsFromRows c.R c.Bu = c.Bcols := eqNatList_eq c.hBc
  rcases checkCubeErrNorms_spec c.hErr with ⟨hEpl, hEnl, _, _, hEprl, hEnrl, hElt, _, _⟩
  rcases checkCubeABRows_getD c.hAB with ⟨_, hABrow⟩
  have hrow := hABrow i.val (by omega)
  have hBcols_len : c.Bcols.length = c.R := by rw [← hBc_eq]; exact packColsFromRows_len c.R c.Bu hBrl
  have hAi_len : (c.Au.getD i.val []).length = c.R := row_len_getD hAl hArl i.isLt
  have hlin : linCombNat (c.Au.getD i.val []) c.Bcols 0 =
      ∑ jj ∈ Finset.range 91,
        (∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0 * (c.Bu.getD jj []).getD t 0) * certW76 ^ jj := by
    rw [linCombNat_eq_sum, zero_add, hAi_len, hBcols_len, min_self]
    have hstep : ∀ t ∈ Finset.range c.R,
        (c.Au.getD i.val []).getD t 0 * c.Bcols.getD t 0 =
        ∑ jj ∈ Finset.range 91, (c.Au.getD i.val []).getD t 0 * (c.Bu.getD jj []).getD t 0 * certW76 ^ jj := by
      intro t ht
      rw [← hBc_eq, packColsFromRows_getD c.R c.Bu hBl hBrl t (Finset.mem_range.mp ht), Finset.mul_sum]
      refine Finset.sum_congr rfl fun jj _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun jj _ => by rw [Finset.sum_mul]
  have hEpi_len := row_len_getD hEpl hEprl i.isLt
  have hEni_len := row_len_getD hEnl hEnrl i.isLt
  have hHui_len := row_len_getD c.hH_len c.hH_rlen i.isLt
  have hHshi_len := extractShift0Mat_row_len c.Hu c.hH_len c.hH_rlen i
  rw [hlin, packW76_eq_sum _ hEpi_len, packW76_eq_sum _ hHui_len,
      packW76_eq_sum _ hHshi_len, packW76_eq_sum _ hEni_len,
      packW76_eq_sum _ hsBl, certOnesW76_eq] at hrow
  have hpackL : (∑ jj ∈ Finset.range 91,
        (∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0 * (c.Bu.getD jj []).getD t 0) * certW76 ^ jj) +
      (∑ jj ∈ Finset.range 91, (c.Epos.getD i.val []).getD jj 0 * certW76 ^ jj) +
      (∑ jj ∈ Finset.range 91, (c.Hu.getD i.val []).getD jj 0 * certW76 ^ jj) +
      c.R * certO * certO * (∑ jj ∈ Finset.range 91, certW76 ^ jj) =
      ∑ jj ∈ Finset.range 91,
        ((∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0 * (c.Bu.getD jj []).getD t 0) +
          (c.Epos.getD i.val []).getD jj 0 + (c.Hu.getD i.val []).getD jj 0 + c.R * certO * certO) * certW76 ^ jj := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jj _ => by ring
  have hpackR : (∑ jj ∈ Finset.range 91, ((extractShift0Mat c.Hu).getD i.val []).getD jj 0 * certW76 ^ jj) +
      (∑ jj ∈ Finset.range 91, (c.Eneg.getD i.val []).getD jj 0 * certW76 ^ jj) +
      certO * c.sA.getD i.val 0 * (∑ jj ∈ Finset.range 91, certW76 ^ jj) +
      certO * (∑ jj ∈ Finset.range 91, c.sB.getD jj 0 * certW76 ^ jj) =
      ∑ jj ∈ Finset.range 91,
        (((extractShift0Mat c.Hu).getD i.val []).getD jj 0 + (c.Eneg.getD i.val []).getD jj 0 +
          certO * c.sA.getD i.val 0 + certO * c.sB.getD jj 0) * certW76 ^ jj := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jj _ => by ring
  rw [hpackL, hpackR] at hrow
  have hL_lt : ∀ jj < 91,
      (∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0 * (c.Bu.getD jj []).getD t 0) +
        (c.Epos.getD i.val []).getD jj 0 + (c.Hu.getD i.val []).getD jj 0 + c.R * certO * certO < certW76 := by
    intro jj hjj
    have h1 := sum_mul_lt_of_bound (fun t => (c.Au.getD i.val []).getD t 0) (fun t => (c.Bu.getD jj []).getD t 0)
      (hAlt i.val i.isLt) (hBlt jj hjj)
    have h2 := (hElt i.val i.isLt jj hjj).1
    have h3 := c.hH_lt i.val i.isLt jj hjj
    have hR := c.hR
    have h1' : ∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0 * (c.Bu.getD jj []).getD t 0 ≤ 91 * (certM30 * certM30) :=
      le_trans h1 (Nat.mul_le_mul_right _ hR)
    have h4 : c.R * certO * certO ≤ 91 * certO * certO := by
      have := Nat.mul_le_mul_right certO (Nat.mul_le_mul_right certO hR); simpa [Nat.mul_assoc] using this
    dsimp [certM30, certM40, certM63, certO, certW76] at h1' h2 h3 h4 ⊢
    omega
  have hR_lt : ∀ jj < 91,
      ((extractShift0Mat c.Hu).getD i.val []).getD jj 0 + (c.Eneg.getD i.val []).getD jj 0 +
        certO * c.sA.getD i.val 0 + certO * c.sB.getD jj 0 < certW76 := by
    intro jj hjj
    have hsh_lt : ((extractShift0Mat c.Hu).getD i.val []).getD jj 0 < certM63 := by
      rw [extractShift0Mat_getD c.Hu c.hH_len c.hH_rlen i ⟨jj, hjj⟩]
      cases smap0Fin i with
      | none => exact certOH_lt_certM63
      | some si =>
        cases smap0Fin ⟨jj, hjj⟩ with
        | none => exact certOH_lt_certM63
        | some sj => exact c.hH_lt si.val si.isLt sj.val sj.isLt
    have h2 := (hElt i.val i.isLt jj hjj).2
    have hsA_le : c.sA.getD i.val 0 ≤ 91 * certM30 := by
      rw [← hAsum i.val i.isLt]
      calc ∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0
          ≤ ∑ _t ∈ Finset.range c.R, certM30 :=
            Finset.sum_le_sum fun t ht => le_of_lt (hAlt i.val i.isLt t (Finset.mem_range.mp ht))
        _ = c.R * certM30 := by simp [Finset.sum_const]
        _ ≤ 91 * certM30 := Nat.mul_le_mul_right _ c.hR
    have hsB_le : c.sB.getD jj 0 ≤ 91 * certM30 := by
      rw [← hBsum jj hjj]
      calc ∑ t ∈ Finset.range c.R, (c.Bu.getD jj []).getD t 0
          ≤ ∑ _t ∈ Finset.range c.R, certM30 :=
            Finset.sum_le_sum fun t ht => le_of_lt (hBlt jj hjj t (Finset.mem_range.mp ht))
        _ = c.R * certM30 := by simp [Finset.sum_const]
        _ ≤ 91 * certM30 := Nat.mul_le_mul_right _ c.hR
    have hs1 : certO * c.sA.getD i.val 0 ≤ certO * (91 * certM30) := Nat.mul_le_mul_left _ hsA_le
    have hs2 : certO * c.sB.getD jj 0 ≤ certO * (91 * certM30) := Nat.mul_le_mul_left _ hsB_le
    dsimp [certM30, certM40, certM63, certO, certW76] at hsh_lt h2 hs1 hs2 ⊢
    omega
  have hslot := base_W_unique (by decide : 1 ≤ certW76) 91 _ _ hL_lt hR_lt hrow j.val j.isLt
  have hslotZ : ((∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0 * (c.Bu.getD j.val []).getD t 0 : ℕ) : ℤ) +
      ((c.Epos.getD i.val []).getD j.val 0 : ℤ) + ((c.Hu.getD i.val []).getD j.val 0 : ℤ) +
      (c.R : ℤ) * (certO : ℤ) * (certO : ℤ) =
      (((extractShift0Mat c.Hu).getD i.val []).getD j.val 0 : ℤ) +
      ((c.Eneg.getD i.val []).getD j.val 0 : ℤ) +
      (certO : ℤ) * (c.sA.getD i.val 0 : ℤ) + (certO : ℤ) * (c.sB.getD j.val 0 : ℤ) := by
    exact_mod_cast hslot
  have hsigned := linRow_signed_eq (R := c.R) (certO : ℤ)
    (fun t => ((c.Au.getD i.val []).getD t 0 : ℤ) - (certO : ℤ))
    (fun t => ((c.Bu.getD j.val []).getD t 0 : ℤ) - (certO : ℤ))
    (fun t => (c.Au.getD i.val []).getD t 0)
    (fun t => (c.Bu.getD j.val []).getD t 0)
    (fun _ _ => by ring) (fun _ _ => by ring)
  rw [hAsum i.val i.isLt, hBsum j.val j.isLt] at hsigned
  have hfin_eq : ∑ t : Fin c.R, (((c.Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
      (((c.Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ)) =
      ∑ t ∈ Finset.range c.R, (((c.Au.getD i.val []).getD t 0 : ℤ) - (certO : ℤ)) *
        (((c.Bu.getD j.val []).getD t 0 : ℤ) - (certO : ℤ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => (((c.Au.getD i.val []).getD t 0 : ℤ) - (certO : ℤ)) *
      (((c.Bu.getD j.val []).getD t 0 : ℤ) - (certO : ℤ)))]
  rw [hfin_eq, hsigned]
  linarith

private lemma cubePosRows_slot_sum {k : Fin 88} (c : CubeCert k) (i : Fin 91) :
    (cubePosRows c.R c.Acols c.Bcols c.Au c.Bu c.dP c.dQ).getD i.val 0 =
      ∑ j ∈ Finset.range 91,
        ((∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0 * (c.Au.getD j []).getD t 0) +
         (∑ t ∈ Finset.range c.R, (c.Bu.getD i.val []).getD t 0 * (c.Bu.getD j []).getD t 0) +
         2 * c.R * certO * certO +
         (if j = i.val then c.dP.getD i.val 0 + c.dQ.getD i.val 0 else 0)) * certW76 ^ j := by
  rcases checkMatRowsBound_spec c.hA with ⟨hAl, _, hArl, _, _⟩
  rcases checkMatRowsBound_spec c.hB with ⟨hBl, _, hBrl, _, _⟩
  dsimp only [certN] at hAl hBl
  rcases checkCubeErrNorms_spec c.hErr with ⟨_, _, hdPl, hdQl, _, _, _, _, _⟩
  have hAc_eq : packColsFromRows c.R c.Au = c.Acols := eqNatList_eq c.hAc
  have hBc_eq : packColsFromRows c.R c.Bu = c.Bcols := eqNatList_eq c.hBc
  rw [cubePosRows_getD c.R c.Acols c.Bcols c.Au c.Bu c.dP c.dQ hAl hBl hdPl hdQl i.val i.isLt]
  have hAi_len := row_len_getD hAl hArl i.isLt
  have hBi_len := row_len_getD hBl hBrl i.isLt
  have hAcols_len : c.Acols.length = c.R := by rw [← hAc_eq]; exact packColsFromRows_len c.R c.Au hArl
  have hBcols_len : c.Bcols.length = c.R := by rw [← hBc_eq]; exact packColsFromRows_len c.R c.Bu hBrl
  have hlinA : linCombNat (c.Au.getD i.val []) c.Acols 0 =
      ∑ j ∈ Finset.range 91,
        (∑ t ∈ Finset.range c.R, (c.Au.getD i.val []).getD t 0 * (c.Au.getD j []).getD t 0) * certW76 ^ j := by
    rw [linCombNat_eq_sum, zero_add, hAi_len, hAcols_len, min_self]
    have hstep : ∀ t ∈ Finset.range c.R,
        (c.Au.getD i.val []).getD t 0 * c.Acols.getD t 0 =
        ∑ j ∈ Finset.range 91, (c.Au.getD i.val []).getD t 0 * (c.Au.getD j []).getD t 0 * certW76 ^ j := by
      intro t ht
      rw [← hAc_eq, packColsFromRows_getD c.R c.Au hAl hArl t (Finset.mem_range.mp ht), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hlinB : linCombNat (c.Bu.getD i.val []) c.Bcols 0 =
      ∑ j ∈ Finset.range 91,
        (∑ t ∈ Finset.range c.R, (c.Bu.getD i.val []).getD t 0 * (c.Bu.getD j []).getD t 0) * certW76 ^ j := by
    rw [linCombNat_eq_sum, zero_add, hBi_len, hBcols_len, min_self]
    have hstep : ∀ t ∈ Finset.range c.R,
        (c.Bu.getD i.val []).getD t 0 * c.Bcols.getD t 0 =
        ∑ j ∈ Finset.range 91, (c.Bu.getD i.val []).getD t 0 * (c.Bu.getD j []).getD t 0 * certW76 ^ j := by
      intro t ht
      rw [← hBc_eq, packColsFromRows_getD c.R c.Bu hBl hBrl t (Finset.mem_range.mp ht), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hdiag : (c.dP.getD i.val 0 + c.dQ.getD i.val 0) * certW76 ^ i.val =
      ∑ j ∈ Finset.range 91, (if j = i.val then c.dP.getD i.val 0 + c.dQ.getD i.val 0 else 0) * certW76 ^ j := by
    rw [Finset.sum_eq_single i.val]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr i.isLt))
  rw [hlinA, hlinB, certOnesW76_eq, hdiag, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private noncomputable def mkZ0Approx (Z0u : List (List ℕ)) : Matrix (Fin 91) (Fin 91) ℝ :=
  Matrix.of fun i j => (((Z0u.getD i.val []).getD j.val 0 : ℤ) - (certOH : ℤ) : ℝ) / (certS2 : ℝ)

private noncomputable def mkZ0 (Z0u : List (List ℕ)) : Matrix (Fin 91) (Fin 91) ℝ :=
  Matrix.of fun i j =>
    if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) then
      ((2101 : ℝ) / 6938) / 2
    else mkZ0Approx Z0u i j

private noncomputable def mkHApprox {k : Fin 88} (c : CubeCert k) : Matrix (Fin 91) (Fin 91) ℝ :=
  Matrix.of fun i j => (((c.Hu.getD i.val []).getD j.val 0 : ℤ) - (certOH : ℤ) : ℝ) / (certS2 : ℝ)

private noncomputable def mkH {k : Fin 88} (c : CubeCert k) : Matrix (Fin 91) (Fin 91) ℝ :=
  Matrix.of fun i j =>
    if i.val = k.val + 3 ∧ j.val = 0 then ((2101 : ℝ) / 6938) ^ ((mons91 i).1 + (mons91 i).2) / 2
    else mkHApprox c i j

private noncomputable def mkA {k : Fin 88} (c : CubeCert k) : Matrix (Fin 91) (Fin c.R) ℝ :=
  Matrix.of fun i t => (((c.Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) / (certS : ℝ)

private noncomputable def mkB {k : Fin 88} (c : CubeCert k) : Matrix (Fin 91) (Fin c.R) ℝ :=
  Matrix.of fun i t => (((c.Bu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) / (certS : ℝ)

private noncomputable def mkdP {k : Fin 88} (c : CubeCert k) (i : Fin 91) : ℝ :=
  ((c.dP.getD i.val 0 : ℕ) : ℝ) / (certS2 : ℝ)

private noncomputable def mkdQ {k : Fin 88} (c : CubeCert k) (j : Fin 91) : ℝ :=
  ((c.dQ.getD j.val 0 : ℕ) : ℝ) / (certS2 : ℝ)

private noncomputable def mkL (Lu : List (List ℕ)) : Matrix (Fin 91) (Fin 91) ℝ :=
  Matrix.of fun i t => (((Lu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) / (certS : ℝ)

private noncomputable def mkResApprox (ResPos ResNeg : List (List ℕ)) : Matrix (Fin 91) (Fin 91) ℝ :=
  Matrix.of fun i j =>
    (((ResPos.getD i.val []).getD j.val 0 : ℤ) - ((ResNeg.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (certS2 : ℝ)

private lemma certS_sq_real : ((certS : ℝ) * (certS : ℝ)) = (certS2 : ℝ) := by
  norm_num [certS, certS2]

private lemma certS2_pos_real : (0 : ℝ) < (certS2 : ℝ) := by
  norm_num [certS2]

private lemma cubeCert_E_entry {k : Fin 88} (c : CubeCert k) (i j : Fin 91) :
    |(J0Realᵀ * mkH c * J0Real - mkH c - mkA c * (mkB c)ᵀ) i j| ≤
      (((c.Epos.getD i.val []).getD j.val 0 : ℝ) +
        ((c.Eneg.getD i.val []).getD j.val 0 : ℝ) +
        (if i.val = k.val + 3 ∧ j.val = 0 then (1 : ℝ) else 0)) / (certS2 : ℝ) := by
  have hS2_pos := certS2_pos_real
  have hS_sq := certS_sq_real
  have hJeq : (J0Realᵀ * mkH c * J0Real) i j = (J0Realᵀ * mkHApprox c * J0Real) i j := by
    rw [J0Real_conj_apply, J0Real_conj_apply]
    cases h1 : smap0Fin i with
    | none => rfl
    | some si =>
      cases h2 : smap0Fin j with
      | none => rfl
      | some sj =>
        dsimp only
        have hne0 := smap0Fin_ne_zero j sj h2
        simp only [mkH, Matrix.of_apply, hne0, and_false, ↓reduceIte]
  have hJapprox : (J0Realᵀ * mkHApprox c * J0Real) i j =
      ((((extractShift0Mat c.Hu).getD i.val []).getD j.val 0 : ℤ) - (certOH : ℤ) : ℝ) / (certS2 : ℝ) := by
    rw [J0Real_conj_apply, extractShift0Mat_getD c.Hu c.hH_len c.hH_rlen i j]
    cases smap0Fin i with
    | none => simp
    | some si =>
      cases smap0Fin j with
      | none => simp
      | some sj => simp [mkHApprox]
  have hAB_real : (mkA c * (mkB c)ᵀ) i j =
      (∑ t : Fin c.R,
        ((((c.Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) *
         (((c.Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ))) / (certS2 : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mkA, mkB, Matrix.of_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => by rw [div_mul_div_comm, hS_sq]
  have hint := cubeCert_AB_int c i j
  have hintR : ((((extractShift0Mat c.Hu).getD i.val []).getD j.val 0 : ℤ) -
        ((c.Hu.getD i.val []).getD j.val 0 : ℤ) -
        ∑ t : Fin c.R,
          (((c.Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
          (((c.Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ)) : ℝ) =
      ((c.Epos.getD i.val []).getD j.val 0 : ℝ) - ((c.Eneg.getD i.val []).getD j.val 0 : ℝ) := by
    exact_mod_cast hint
  have hEapp : (J0Realᵀ * mkHApprox c * J0Real - mkHApprox c - mkA c * (mkB c)ᵀ) i j =
      (((c.Epos.getD i.val []).getD j.val 0 : ℝ) - ((c.Eneg.getD i.val []).getD j.val 0 : ℝ)) / (certS2 : ℝ) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, hJapprox, hAB_real]
    dsimp only [mkHApprox, Matrix.of_apply]
    rw [← sub_div, ← sub_div]
    congr 1
    push_cast at hintR ⊢
    linarith
  have hsplit : (J0Realᵀ * mkH c * J0Real - mkH c - mkA c * (mkB c)ᵀ) i j =
      (J0Realᵀ * mkHApprox c * J0Real - mkHApprox c - mkA c * (mkB c)ᵀ) i j +
      (mkHApprox c i j - mkH c i j) := by
    simp only [Matrix.sub_apply, hJeq]; ring
  rw [hsplit, hEapp]
  have habs1 : |(((c.Epos.getD i.val []).getD j.val 0 : ℝ) - ((c.Eneg.getD i.val []).getD j.val 0 : ℝ)) / (certS2 : ℝ)| ≤
      (((c.Epos.getD i.val []).getD j.val 0 : ℝ) + ((c.Eneg.getD i.val []).getD j.val 0 : ℝ)) / (certS2 : ℝ) := by
    rw [abs_div, abs_of_pos hS2_pos]
    refine div_le_div_of_nonneg_right ?_ hS2_pos.le
    have hp : (0 : ℝ) ≤ ((c.Epos.getD i.val []).getD j.val 0 : ℝ) := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ ((c.Eneg.getD i.val []).getD j.val 0 : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have habs2 : |mkHApprox c i j - mkH c i j| ≤
      (if i.val = k.val + 3 ∧ j.val = 0 then (1 : ℝ) else 0) / (certS2 : ℝ) := by
    dsimp only [mkH, mkHApprox, Matrix.of_apply]
    split_ifs with hc
    · rw [hc.2, c.hH_col0 i.val i.isLt]
      have hite : (if i.val = k.val + 3 then
          certOH + rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0
        else certOH) =
          certOH + rHalfIntList.getD ((mons91 ⟨k.val + 3, by omega⟩).1 + (mons91 ⟨k.val + 3, by omega⟩).2) 0 := by
        split_ifs <;> first | rfl | exact False.elim (by omega)
      rw [hite]
      have hdeg_le : (mons91 i).1 + (mons91 i).2 ≤ 12 := (mons91_bij _ _).mpr ⟨i, rfl⟩
      have hfin_i : (⟨k.val + 3, by omega⟩ : Fin 91) = i := Fin.ext hc.1.symm
      rw [hfin_i]
      push_cast
      have hsub : ((certOH : ℝ) + (rHalfIntList.getD ((mons91 i).1 + (mons91 i).2) 0 : ℝ) - (certOH : ℝ)) =
          (rHalfIntList.getD ((mons91 i).1 + (mons91 i).2) 0 : ℝ) := by ring
      rw [hsub]
      exact rHalfInt_approx ((mons91 i).1 + (mons91 i).2) hdeg_le
    · simp only [sub_self, abs_zero, zero_div, le_refl]
  calc |(((c.Epos.getD i.val []).getD j.val 0 : ℝ) - ((c.Eneg.getD i.val []).getD j.val 0 : ℝ)) / (certS2 : ℝ) +
          (mkHApprox c i j - mkH c i j)|
      ≤ |(((c.Epos.getD i.val []).getD j.val 0 : ℝ) - ((c.Eneg.getD i.val []).getD j.val 0 : ℝ)) / (certS2 : ℝ)| +
        |mkHApprox c i j - mkH c i j| := abs_add_le _ _
    _ ≤ (((c.Epos.getD i.val []).getD j.val 0 : ℝ) + ((c.Eneg.getD i.val []).getD j.val 0 : ℝ)) / (certS2 : ℝ) +
        (if i.val = k.val + 3 ∧ j.val = 0 then (1 : ℝ) else 0) / (certS2 : ℝ) := add_le_add habs1 habs2
    _ = _ := by rw [← add_div]

private lemma cubeCert_hE_P {k : Fin 88} (c : CubeCert k) (i : Fin 91) :
    ∑ j : Fin 91, |(J0Realᵀ * mkH c * J0Real - mkH c - mkA c * (mkB c)ᵀ) i j| ≤ mkdP c i := by
  rcases checkCubeErrNorms_spec c.hErr with ⟨_, _, _, _, _, _, _, hPsum, _⟩
  refine (Finset.sum_le_sum fun j _ => cubeCert_E_entry c i j).trans ?_
  rw [← Finset.sum_div]
  dsimp only [mkdP]
  refine div_le_div_of_nonneg_right ?_ certS2_pos_real.le
  have hsum_R : (if i.val = k.val + 3 then (1 : ℝ) else 0) +
      (∑ j ∈ Finset.range 91, ((c.Epos.getD i.val []).getD j 0 : ℝ)) +
      (∑ j ∈ Finset.range 91, ((c.Eneg.getD i.val []).getD j 0 : ℝ)) =
      ((c.dP.getD i.val 0 : ℕ) : ℝ) := by
    have hcast : (((if i.val = k.val + 3 then (1 : ℕ) else 0) +
        ∑ j ∈ Finset.range 91, ((c.Epos.getD i.val []).getD j 0 + (c.Eneg.getD i.val []).getD j 0) : ℕ) : ℝ) =
        ((c.dP.getD i.val 0 : ℕ) : ℝ) := by exact_mod_cast hPsum i.val i.isLt
    push_cast [Finset.sum_add_distrib] at hcast
    split_ifs at hcast ⊢ <;> linarith
  have h3 : (∑ j : Fin 91, if i.val = k.val + 3 ∧ j.val = 0 then (1 : ℝ) else 0) =
      if i.val = k.val + 3 then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj; have hne : j.val ≠ 0 := fun hc => hj (Fin.ext hc); simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((c.Epos.getD i.val []).getD j 0 : ℝ)),
      Fin.sum_univ_eq_sum_range (fun j => ((c.Eneg.getD i.val []).getD j 0 : ℝ)), h3]
  linarith

private lemma cubeCert_hE_Q {k : Fin 88} (c : CubeCert k) (j : Fin 91) :
    ∑ i : Fin 91, |(J0Realᵀ * mkH c * J0Real - mkH c - mkA c * (mkB c)ᵀ) i j| ≤ mkdQ c j := by
  rcases checkCubeErrNorms_spec c.hErr with ⟨_, _, _, _, _, _, _, _, hQsum⟩
  refine (Finset.sum_le_sum fun i _ => cubeCert_E_entry c i j).trans ?_
  rw [← Finset.sum_div]
  dsimp only [mkdQ]
  refine div_le_div_of_nonneg_right ?_ certS2_pos_real.le
  have hsum_R : (if j.val = 0 then (1 : ℝ) else 0) +
      (∑ i ∈ Finset.range 91, ((c.Epos.getD i []).getD j.val 0 : ℝ)) +
      (∑ i ∈ Finset.range 91, ((c.Eneg.getD i []).getD j.val 0 : ℝ)) =
      ((c.dQ.getD j.val 0 : ℕ) : ℝ) := by
    have hcast : (((if j.val = 0 then (1 : ℕ) else 0) +
        ∑ i ∈ Finset.range 91, ((c.Epos.getD i []).getD j.val 0 + (c.Eneg.getD i []).getD j.val 0) : ℕ) : ℝ) =
        ((c.dQ.getD j.val 0 : ℕ) : ℝ) := by exact_mod_cast hQsum j.val j.isLt
    push_cast [Finset.sum_add_distrib] at hcast
    split_ifs at hcast ⊢ <;> linarith
  have h3 : (∑ i : Fin 91, if i.val = k.val + 3 ∧ j.val = 0 then (1 : ℝ) else 0) =
      if j.val = 0 then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single ⟨k.val + 3, by omega⟩]
    · simp
    · intro i _ hi; have hne : i.val ≠ k.val + 3 := fun hc => hi (Fin.ext hc); simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((c.Epos.getD i []).getD j.val 0 : ℝ)),
      Fin.sum_univ_eq_sum_range (fun i => ((c.Eneg.getD i []).getD j.val 0 : ℝ)), h3]
  linarith

private lemma global_Res_slot_nat
    (cubes : (k : Fin 88) → CubeCert k)
    (Z0u Lu ResPos ResNeg : List (List ℕ))
    (sL Lcols totPosRows totSAB : List ℕ)
    (hZ0 : checkZ0Mat Z0u = true)
    (hL : checkMatRowsBound certN certM30 certN Lu sL = true)
    (hLc : eqNatList (packColsFromRows certN Lu) Lcols = true)
    (hResDom : checkResDom ResPos ResNeg = true)
    (_htotPos_len : totPosRows.length = 91)
    (htotPos_eq : ∀ i : Fin 91, totPosRows.getD i.val 0 =
      ∑ k : Fin 88, (cubePosRows (cubes k).R (cubes k).Acols (cubes k).Bcols
        (cubes k).Au (cubes k).Bu (cubes k).dP (cubes k).dQ).getD i.val 0)
    (htotSAB_len : totSAB.length = 91)
    (htotSAB_eq : ∀ i : Fin 91, totSAB.getD i.val 0 =
      ∑ k : Fin 88, ((cubes k).sA.getD i.val 0 + (cubes k).sB.getD i.val 0))
    (hAssembly : checkGlobalAssembly Lcols ResPos ResNeg Z0u totPosRows Lu totSAB sL = true)
    (i j : Fin 91) :
    (ResPos.getD i.val []).getD j.val 0 + (Z0u.getD i.val []).getD j.val 0 +
      (∑ k : Fin 88,
        ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD j.val []).getD t 0) +
         (∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD j.val []).getD t 0) +
         2 * (cubes k).R * certO * certO +
         (if j.val = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0))) +
      (∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD j.val []).getD t 0) +
      91 * certO * certO =
    (ResNeg.getD i.val []).getD j.val 0 + ((extractShift0Mat Z0u).getD i.val []).getD j.val 0 +
      certO * ((∑ k : Fin 88, ((cubes k).sA.getD i.val 0 + (cubes k).sB.getD i.val 0)) + sL.getD i.val 0) +
      certO * ((∑ k : Fin 88, ((cubes k).sA.getD j.val 0 + (cubes k).sB.getD j.val 0)) + sL.getD j.val 0) := by
  rcases checkZ0Mat_spec hZ0 with ⟨hZ0l, hZ0rl, hZ0lt, _, _, _, _, _, _⟩
  rcases checkMatRowsBound_spec hL with ⟨hLl, hsLl, hLrl, hLlt, hLsum⟩
  dsimp only [certN] at hLl hsLl hLrl hLlt hLsum
  have hLc_eq : packColsFromRows certN Lu = Lcols := eqNatList_eq hLc
  rcases checkResDom_spec hResDom with ⟨hRpl, hRnl, hRprl, hRnrl, hRlt, _, _⟩
  rcases checkGlobalAssemblyRows_getD hAssembly with ⟨_, hAssRow⟩
  have hrow := hAssRow i.val (by omega)
  have hLcols_len : Lcols.length = 91 := by rw [← hLc_eq]; exact packColsFromRows_len certN Lu hLrl
  have hLui_len := row_len_getD hLl hLrl i.isLt
  have hlinL : linCombNat (Lu.getD i.val []) Lcols 0 =
      ∑ jj ∈ Finset.range 91,
        (∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD jj []).getD t 0) * certW76 ^ jj := by
    rw [linCombNat_eq_sum, zero_add, hLui_len, hLcols_len, min_self]
    have hstep : ∀ t ∈ Finset.range 91,
        (Lu.getD i.val []).getD t 0 * Lcols.getD t 0 =
        ∑ jj ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD jj []).getD t 0 * certW76 ^ jj := by
      intro t ht
      rw [← hLc_eq, packColsFromRows_getD certN Lu hLl hLrl t (Finset.mem_range.mp ht), Finset.mul_sum]
      refine Finset.sum_congr rfl fun jj _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun jj _ => by rw [Finset.sum_mul]
  have htotP : totPosRows.getD i.val 0 =
      ∑ jj ∈ Finset.range 91,
        (∑ k : Fin 88,
          ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD jj []).getD t 0) +
           (∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD jj []).getD t 0) +
           2 * (cubes k).R * certO * certO +
           (if jj = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0))) * certW76 ^ jj := by
    rw [htotPos_eq i]
    simp_rw [cubePosRows_slot_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jj _ => by rw [Finset.sum_mul]
  have hRpi_len := row_len_getD hRpl hRprl i.isLt
  have hRni_len := row_len_getD hRnl hRnrl i.isLt
  have hZ0i_len := row_len_getD hZ0l hZ0rl i.isLt
  have hZ0shi_len := extractShift0Mat_row_len Z0u hZ0l hZ0rl i
  rw [packW76_eq_sum _ hRpi_len, packW76_eq_sum _ hZ0i_len, htotP, hlinL,
      packW76_eq_sum _ hRni_len, packW76_eq_sum _ hZ0shi_len,
      packW76_eq_sum _ htotSAB_len, packW76_eq_sum _ hsLl, certOnesW76_eq] at hrow
  have hpackL : (∑ jj ∈ Finset.range 91, (ResPos.getD i.val []).getD jj 0 * certW76 ^ jj) +
      (∑ jj ∈ Finset.range 91, (Z0u.getD i.val []).getD jj 0 * certW76 ^ jj) +
      (∑ jj ∈ Finset.range 91, (∑ k : Fin 88,
        ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD jj []).getD t 0) +
         (∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD jj []).getD t 0) +
         2 * (cubes k).R * certO * certO +
         (if jj = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0))) * certW76 ^ jj) +
      (∑ jj ∈ Finset.range 91, (∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD jj []).getD t 0) * certW76 ^ jj) +
      certN * certO * certO * (∑ jj ∈ Finset.range 91, certW76 ^ jj) =
      ∑ jj ∈ Finset.range 91,
        ((ResPos.getD i.val []).getD jj 0 + (Z0u.getD i.val []).getD jj 0 +
         (∑ k : Fin 88,
          ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD jj []).getD t 0) +
           (∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD jj []).getD t 0) +
           2 * (cubes k).R * certO * certO +
           (if jj = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0))) +
         (∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD jj []).getD t 0) +
         certN * certO * certO) * certW76 ^ jj := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jj _ => by ring
  have hpackR : (∑ jj ∈ Finset.range 91, (ResNeg.getD i.val []).getD jj 0 * certW76 ^ jj) +
      (∑ jj ∈ Finset.range 91, ((extractShift0Mat Z0u).getD i.val []).getD jj 0 * certW76 ^ jj) +
      certO * (totSAB.getD i.val 0 + sL.getD i.val 0) * (∑ jj ∈ Finset.range 91, certW76 ^ jj) +
      certO * ((∑ jj ∈ Finset.range 91, totSAB.getD jj 0 * certW76 ^ jj) +
               (∑ jj ∈ Finset.range 91, sL.getD jj 0 * certW76 ^ jj)) =
      ∑ jj ∈ Finset.range 91,
        ((ResNeg.getD i.val []).getD jj 0 + ((extractShift0Mat Z0u).getD i.val []).getD jj 0 +
         certO * (totSAB.getD i.val 0 + sL.getD i.val 0) +
         certO * (totSAB.getD jj 0 + sL.getD jj 0)) * certW76 ^ jj := by
    have hmul : certO * ((∑ jj ∈ Finset.range 91, totSAB.getD jj 0 * certW76 ^ jj) +
        (∑ jj ∈ Finset.range 91, sL.getD jj 0 * certW76 ^ jj)) =
        ∑ jj ∈ Finset.range 91, certO * (totSAB.getD jj 0 + sL.getD jj 0) * certW76 ^ jj := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jj _ => by ring
    rw [hmul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jj _ => by ring
  rw [hpackL, hpackR] at hrow
  have hL_lt : ∀ jj < 91,
      (ResPos.getD i.val []).getD jj 0 + (Z0u.getD i.val []).getD jj 0 +
       (∑ k : Fin 88,
        ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD jj []).getD t 0) +
         (∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD jj []).getD t 0) +
         2 * (cubes k).R * certO * certO +
         (if jj = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0))) +
       (∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD jj []).getD t 0) +
       certN * certO * certO < certW76 := by
    intro jj hjj
    have h1 := (hRlt i.val i.isLt jj hjj).1
    have h2 := hZ0lt i.val i.isLt jj hjj
    have h3 : ∑ k : Fin 88,
        ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD jj []).getD t 0) +
         (∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD jj []).getD t 0) +
         2 * (cubes k).R * certO * certO +
         (if jj = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0)) ≤
        88 * (91 * (certM30 * certM30) + 91 * (certM30 * certM30) + 2 * 91 * certO * certO + (2 + 2 * 91 * (2 * certM40))) := by
      calc _ ≤ ∑ _k : Fin 88, (91 * (certM30 * certM30) + 91 * (certM30 * certM30) + 2 * 91 * certO * certO + (2 + 2 * 91 * (2 * certM40))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rcases checkMatRowsBound_spec (cubes k).hA with ⟨_, _, _, hkAlt, _⟩
            rcases checkMatRowsBound_spec (cubes k).hB with ⟨_, _, _, hkBlt, _⟩
            dsimp only [certN] at hkAlt hkBlt
            rcases checkCubeErrNorms_spec (cubes k).hErr with ⟨_, _, _, _, _, _, hkElt, hkP, hkQ⟩
            have hAA := le_trans (sum_mul_lt_of_bound _ _ (hkAlt i.val i.isLt) (hkAlt jj hjj)) (Nat.mul_le_mul_right _ (cubes k).hR)
            have hBB := le_trans (sum_mul_lt_of_bound _ _ (hkBlt i.val i.isLt) (hkBlt jj hjj)) (Nat.mul_le_mul_right _ (cubes k).hR)
            have h2R : 2 * (cubes k).R * certO * certO ≤ 2 * 91 * certO * certO := by
              have h2' := Nat.mul_le_mul_left 2 (cubes k).hR
              have h3' := Nat.mul_le_mul_right certO (Nat.mul_le_mul_right certO h2')
              simpa [Nat.mul_assoc] using h3'
            have hdP_le : (cubes k).dP.getD i.val 0 ≤ 1 + 91 * (2 * certM40) := by
              rw [← hkP i.val i.isLt]
              have hsum : ∑ x ∈ Finset.range 91, (((cubes k).Epos.getD i.val []).getD x 0 + ((cubes k).Eneg.getD i.val []).getD x 0) ≤
                  91 * (2 * certM40) := by
                calc _ ≤ ∑ _x ∈ Finset.range 91, (2 * certM40) := Finset.sum_le_sum fun x hx => by
                      have := hkElt i.val i.isLt x (Finset.mem_range.mp hx); omega
                  _ = 91 * (2 * certM40) := by simp [Finset.sum_const]
              split_ifs <;> omega
            have hdQ_le : (cubes k).dQ.getD i.val 0 ≤ 1 + 91 * (2 * certM40) := by
              rw [← hkQ i.val i.isLt]
              have hsum : ∑ x ∈ Finset.range 91, (((cubes k).Epos.getD x []).getD i.val 0 + ((cubes k).Eneg.getD x []).getD i.val 0) ≤
                  91 * (2 * certM40) := by
                calc _ ≤ ∑ _x ∈ Finset.range 91, (2 * certM40) := Finset.sum_le_sum fun x hx => by
                      have := hkElt x (Finset.mem_range.mp hx) i.val i.isLt; omega
                  _ = 91 * (2 * certM40) := by simp [Finset.sum_const]
              split_ifs <;> omega
            have hite_le : (if jj = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0) ≤
                2 + 2 * 91 * (2 * certM40) := by split_ifs <;> omega
            omega
        _ = _ := by simp [Finset.sum_const]
    have h4 := sum_mul_lt_of_bound (fun t => (Lu.getD i.val []).getD t 0) (fun t => (Lu.getD jj []).getD t 0)
      (hLlt i.val i.isLt) (hLlt jj hjj)
    dsimp [certN, certO, certM30, certM40, certM63, certW76] at h1 h2 h3 h4 ⊢
    omega
  have hR_lt : ∀ jj < 91,
      (ResNeg.getD i.val []).getD jj 0 + ((extractShift0Mat Z0u).getD i.val []).getD jj 0 +
       certO * (totSAB.getD i.val 0 + sL.getD i.val 0) +
       certO * (totSAB.getD jj 0 + sL.getD jj 0) < certW76 := by
    intro jj hjj
    have h1 := (hRlt i.val i.isLt jj hjj).2
    have h2 : ((extractShift0Mat Z0u).getD i.val []).getD jj 0 < certM63 := by
      rw [extractShift0Mat_getD Z0u hZ0l hZ0rl i ⟨jj, hjj⟩]
      cases smap0Fin i with
      | none => exact certOH_lt_certM63
      | some si =>
        cases smap0Fin ⟨jj, hjj⟩ with
        | none => exact certOH_lt_certM63
        | some sj => exact hZ0lt si.val si.isLt sj.val sj.isLt
    have hSAB_le : ∀ x : Fin 91, totSAB.getD x.val 0 ≤ 88 * (2 * (91 * certM30)) := by
      intro x
      rw [htotSAB_eq x]
      calc _ ≤ ∑ _k : Fin 88, (2 * (91 * certM30)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rcases checkMatRowsBound_spec (cubes k).hA with ⟨_, _, _, hkAlt, hkAs⟩
            rcases checkMatRowsBound_spec (cubes k).hB with ⟨_, _, _, hkBlt, hkBs⟩
            dsimp only [certN] at hkAlt hkAs hkBlt hkBs
            have ha : (cubes k).sA.getD x.val 0 ≤ 91 * certM30 := by
              rw [← hkAs x.val x.isLt]
              calc _ ≤ ∑ _t ∈ Finset.range (cubes k).R, certM30 :=
                    Finset.sum_le_sum fun t ht => le_of_lt (hkAlt x.val x.isLt t (Finset.mem_range.mp ht))
                _ = (cubes k).R * certM30 := by simp [Finset.sum_const]
                _ ≤ 91 * certM30 := Nat.mul_le_mul_right _ (cubes k).hR
            have hb : (cubes k).sB.getD x.val 0 ≤ 91 * certM30 := by
              rw [← hkBs x.val x.isLt]
              calc _ ≤ ∑ _t ∈ Finset.range (cubes k).R, certM30 :=
                    Finset.sum_le_sum fun t ht => le_of_lt (hkBlt x.val x.isLt t (Finset.mem_range.mp ht))
                _ = (cubes k).R * certM30 := by simp [Finset.sum_const]
                _ ≤ 91 * certM30 := Nat.mul_le_mul_right _ (cubes k).hR
            omega
        _ = _ := by simp [Finset.sum_const]
    have hsL_le : ∀ x < 91, sL.getD x 0 ≤ 91 * certM30 := by
      intro x hx
      rw [← hLsum x hx]
      calc _ ≤ ∑ _t ∈ Finset.range 91, certM30 :=
            Finset.sum_le_sum fun t ht => le_of_lt (hLlt x hx t (Finset.mem_range.mp ht))
        _ = 91 * certM30 := by simp [Finset.sum_const]
    have hs1 := Nat.mul_le_mul_left certO (Nat.add_le_add (hSAB_le i) (hsL_le i.val i.isLt))
    have hs2 := Nat.mul_le_mul_left certO (Nat.add_le_add (hSAB_le ⟨jj, hjj⟩) (hsL_le jj hjj))
    dsimp [certO, certM30, certM40, certM63, certW76] at h1 h2 hs1 hs2 ⊢
    omega
  have hslot := base_W_unique (by decide : 1 ≤ certW76) 91 _ _ hL_lt hR_lt hrow j.val j.isLt
  rw [htotSAB_eq i, htotSAB_eq j] at hslot
  exact hslot

private lemma global_Res_slot_int
    (cubes : (k : Fin 88) → CubeCert k)
    (Z0u Lu ResPos ResNeg : List (List ℕ))
    (sL Lcols totPosRows totSAB : List ℕ)
    (hZ0 : checkZ0Mat Z0u = true)
    (hL : checkMatRowsBound certN certM30 certN Lu sL = true)
    (hLc : eqNatList (packColsFromRows certN Lu) Lcols = true)
    (hResDom : checkResDom ResPos ResNeg = true)
    (htotPos_len : totPosRows.length = 91)
    (htotPos_eq : ∀ i : Fin 91, totPosRows.getD i.val 0 =
      ∑ k : Fin 88, (cubePosRows (cubes k).R (cubes k).Acols (cubes k).Bcols
        (cubes k).Au (cubes k).Bu (cubes k).dP (cubes k).dQ).getD i.val 0)
    (htotSAB_len : totSAB.length = 91)
    (htotSAB_eq : ∀ i : Fin 91, totSAB.getD i.val 0 =
      ∑ k : Fin 88, ((cubes k).sA.getD i.val 0 + (cubes k).sB.getD i.val 0))
    (hAssembly : checkGlobalAssembly Lcols ResPos ResNeg Z0u totPosRows Lu totSAB sL = true)
    (i j : Fin 91) :
    ((ResPos.getD i.val []).getD j.val 0 : ℤ) - ((ResNeg.getD i.val []).getD j.val 0 : ℤ) =
      ((((extractShift0Mat Z0u).getD i.val []).getD j.val 0 : ℤ) - ((Z0u.getD i.val []).getD j.val 0 : ℤ)) -
      (∑ k : Fin 88,
        ((∑ t : Fin (cubes k).R, ((((cubes k).Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
          ((((cubes k).Au.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ))) +
         (∑ t : Fin (cubes k).R, ((((cubes k).Bu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
          ((((cubes k).Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ))) +
         (if i = j then ((cubes k).dP.getD i.val 0 : ℤ) + ((cubes k).dQ.getD i.val 0 : ℤ) else 0))) -
      (∑ t : Fin 91, (((Lu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
        (((Lu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ))) := by
  have hslot := global_Res_slot_nat cubes Z0u Lu ResPos ResNeg sL Lcols totPosRows totSAB
    hZ0 hL hLc hResDom htotPos_len htotPos_eq htotSAB_len htotSAB_eq hAssembly i j
  rcases checkMatRowsBound_spec hL with ⟨_, _, _, _, hLsum⟩
  dsimp only [certN] at hLsum
  have hslotZ : ((ResPos.getD i.val []).getD j.val 0 : ℤ) + ((Z0u.getD i.val []).getD j.val 0 : ℤ) +
      (∑ k : Fin 88,
        (((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD j.val []).getD t 0 : ℕ) : ℤ) +
         ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD j.val []).getD t 0 : ℕ) : ℤ) +
         2 * ((cubes k).R : ℤ) * (certO : ℤ) * (certO : ℤ) +
         (if j.val = i.val then ((cubes k).dP.getD i.val 0 : ℤ) + ((cubes k).dQ.getD i.val 0 : ℤ) else 0))) +
      ((∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD j.val []).getD t 0 : ℕ) : ℤ) +
      (91 : ℤ) * (certO : ℤ) * (certO : ℤ) =
      ((ResNeg.getD i.val []).getD j.val 0 : ℤ) + (((extractShift0Mat Z0u).getD i.val []).getD j.val 0 : ℤ) +
      (certO : ℤ) * ((∑ k : Fin 88, (((cubes k).sA.getD i.val 0 : ℤ) + ((cubes k).sB.getD i.val 0 : ℤ))) + (sL.getD i.val 0 : ℤ)) +
      (certO : ℤ) * ((∑ k : Fin 88, (((cubes k).sA.getD j.val 0 : ℤ) + ((cubes k).sB.getD j.val 0 : ℤ))) + (sL.getD j.val 0 : ℤ)) := by
    have hcast : (((ResPos.getD i.val []).getD j.val 0 + (Z0u.getD i.val []).getD j.val 0 +
        (∑ k : Fin 88,
          ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD j.val []).getD t 0) +
           (∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD j.val []).getD t 0) +
           2 * (cubes k).R * certO * certO +
           (if j.val = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0))) +
        (∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD j.val []).getD t 0) +
        91 * certO * certO : ℕ) : ℤ) =
        (((ResNeg.getD i.val []).getD j.val 0 + ((extractShift0Mat Z0u).getD i.val []).getD j.val 0 +
        certO * ((∑ k : Fin 88, ((cubes k).sA.getD i.val 0 + (cubes k).sB.getD i.val 0)) + sL.getD i.val 0) +
        certO * ((∑ k : Fin 88, ((cubes k).sA.getD j.val 0 + (cubes k).sB.getD j.val 0)) + sL.getD j.val 0) : ℕ) : ℤ) :=
      congrArg Nat.cast hslot
    have hL : ((ResPos.getD i.val []).getD j.val 0 : ℤ) + ((Z0u.getD i.val []).getD j.val 0 : ℤ) +
        (∑ k : Fin 88,
          (((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD j.val []).getD t 0 : ℕ) : ℤ) +
           ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD j.val []).getD t 0 : ℕ) : ℤ) +
           2 * ((cubes k).R : ℤ) * (certO : ℤ) * (certO : ℤ) +
           (if j.val = i.val then ((cubes k).dP.getD i.val 0 : ℤ) + ((cubes k).dQ.getD i.val 0 : ℤ) else 0))) +
        ((∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD j.val []).getD t 0 : ℕ) : ℤ) +
        (91 : ℤ) * (certO : ℤ) * (certO : ℤ) =
        (((ResPos.getD i.val []).getD j.val 0 + (Z0u.getD i.val []).getD j.val 0 +
        (∑ k : Fin 88,
          ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD j.val []).getD t 0) +
           (∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD j.val []).getD t 0) +
           2 * (cubes k).R * certO * certO +
           (if j.val = i.val then (cubes k).dP.getD i.val 0 + (cubes k).dQ.getD i.val 0 else 0))) +
        (∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD j.val []).getD t 0) +
        91 * certO * certO : ℕ) : ℤ) := by
      push_cast; rfl
    have hR : ((ResNeg.getD i.val []).getD j.val 0 : ℤ) + (((extractShift0Mat Z0u).getD i.val []).getD j.val 0 : ℤ) +
        (certO : ℤ) * ((∑ k : Fin 88, (((cubes k).sA.getD i.val 0 : ℤ) + ((cubes k).sB.getD i.val 0 : ℤ))) + (sL.getD i.val 0 : ℤ)) +
        (certO : ℤ) * ((∑ k : Fin 88, (((cubes k).sA.getD j.val 0 : ℤ) + ((cubes k).sB.getD j.val 0 : ℤ))) + (sL.getD j.val 0 : ℤ)) =
        (((ResNeg.getD i.val []).getD j.val 0 + ((extractShift0Mat Z0u).getD i.val []).getD j.val 0 +
        certO * ((∑ k : Fin 88, ((cubes k).sA.getD i.val 0 + (cubes k).sB.getD i.val 0)) + sL.getD i.val 0) +
        certO * ((∑ k : Fin 88, ((cubes k).sA.getD j.val 0 + (cubes k).sB.getD j.val 0)) + sL.getD j.val 0) : ℕ) : ℤ) := by
      push_cast; rfl
    exact hL.trans (hcast.trans hR.symm)
  have hL_signed : ∑ t : Fin 91, (((Lu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
      (((Lu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ)) =
      ((∑ t ∈ Finset.range 91, (Lu.getD i.val []).getD t 0 * (Lu.getD j.val []).getD t 0 : ℕ) : ℤ) -
      (certO : ℤ) * (sL.getD i.val 0 : ℤ) - (certO : ℤ) * (sL.getD j.val 0 : ℤ) +
      (91 : ℤ) * (certO : ℤ) * (certO : ℤ) := by
    have hs := linRow_signed_eq (R := 91) (certO : ℤ)
      (fun t => ((Lu.getD i.val []).getD t 0 : ℤ) - (certO : ℤ))
      (fun t => ((Lu.getD j.val []).getD t 0 : ℤ) - (certO : ℤ))
      (fun t => (Lu.getD i.val []).getD t 0)
      (fun t => (Lu.getD j.val []).getD t 0)
      (fun _ _ => by ring) (fun _ _ => by ring)
    rw [hLsum i.val i.isLt, hLsum j.val j.isLt] at hs
    rw [Fin.sum_univ_eq_sum_range (fun t => (((Lu.getD i.val []).getD t 0 : ℤ) - (certO : ℤ)) *
      (((Lu.getD j.val []).getD t 0 : ℤ) - (certO : ℤ))), hs]
    push_cast; rfl
  have hk_signed : ∀ k : Fin 88,
      (∑ t : Fin (cubes k).R, ((((cubes k).Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
        ((((cubes k).Au.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ))) +
      (∑ t : Fin (cubes k).R, ((((cubes k).Bu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
        ((((cubes k).Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ))) =
      ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD j.val []).getD t 0 : ℕ) : ℤ) +
      ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD j.val []).getD t 0 : ℕ) : ℤ) +
      2 * ((cubes k).R : ℤ) * (certO : ℤ) * (certO : ℤ) -
      (certO : ℤ) * (((cubes k).sA.getD i.val 0 : ℤ) + ((cubes k).sB.getD i.val 0 : ℤ)) -
      (certO : ℤ) * (((cubes k).sA.getD j.val 0 : ℤ) + ((cubes k).sB.getD j.val 0 : ℤ)) := by
    intro k
    rcases checkMatRowsBound_spec (cubes k).hA with ⟨_, _, _, _, hkAs⟩
    rcases checkMatRowsBound_spec (cubes k).hB with ⟨_, _, _, _, hkBs⟩
    dsimp only [certN] at hkAs hkBs
    have hAs := linRow_signed_eq (R := (cubes k).R) (certO : ℤ)
      (fun t => (((cubes k).Au.getD i.val []).getD t 0 : ℤ) - (certO : ℤ))
      (fun t => (((cubes k).Au.getD j.val []).getD t 0 : ℤ) - (certO : ℤ))
      (fun t => ((cubes k).Au.getD i.val []).getD t 0)
      (fun t => ((cubes k).Au.getD j.val []).getD t 0)
      (fun _ _ => by ring) (fun _ _ => by ring)
    have hBs := linRow_signed_eq (R := (cubes k).R) (certO : ℤ)
      (fun t => (((cubes k).Bu.getD i.val []).getD t 0 : ℤ) - (certO : ℤ))
      (fun t => (((cubes k).Bu.getD j.val []).getD t 0 : ℤ) - (certO : ℤ))
      (fun t => ((cubes k).Bu.getD i.val []).getD t 0)
      (fun t => ((cubes k).Bu.getD j.val []).getD t 0)
      (fun _ _ => by ring) (fun _ _ => by ring)
    rw [hkAs i.val i.isLt, hkAs j.val j.isLt] at hAs
    rw [hkBs i.val i.isLt, hkBs j.val j.isLt] at hBs
    rw [Fin.sum_univ_eq_sum_range (fun t => ((((cubes k).Au.getD i.val []).getD t 0 : ℤ) - (certO : ℤ)) *
        ((((cubes k).Au.getD j.val []).getD t 0 : ℤ) - (certO : ℤ))),
        Fin.sum_univ_eq_sum_range (fun t => ((((cubes k).Bu.getD i.val []).getD t 0 : ℤ) - (certO : ℤ)) *
        ((((cubes k).Bu.getD j.val []).getD t 0 : ℤ) - (certO : ℤ))), hAs, hBs]
    ring
  have hite_ij : ∀ k : Fin 88, (if i = j then ((cubes k).dP.getD i.val 0 : ℤ) + ((cubes k).dQ.getD i.val 0 : ℤ) else 0) =
      if j.val = i.val then ((cubes k).dP.getD i.val 0 : ℤ) + ((cubes k).dQ.getD i.val 0 : ℤ) else 0 := by
    intro k
    have hiff : i = j ↔ j.val = i.val := ⟨fun h => by subst h; rfl, fun h => Fin.ext h.symm⟩
    split_ifs <;> first | rfl | (exfalso; tauto)
  simp_rw [hk_signed, hite_ij]
  rw [hL_signed]
  have hdist : ∑ k : Fin 88,
      (((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD j.val []).getD t 0 : ℕ) : ℤ) +
       ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD j.val []).getD t 0 : ℕ) : ℤ) +
       2 * ((cubes k).R : ℤ) * (certO : ℤ) * (certO : ℤ) -
       (certO : ℤ) * (((cubes k).sA.getD i.val 0 : ℤ) + ((cubes k).sB.getD i.val 0 : ℤ)) -
       (certO : ℤ) * (((cubes k).sA.getD j.val 0 : ℤ) + ((cubes k).sB.getD j.val 0 : ℤ)) +
       (if j.val = i.val then ((cubes k).dP.getD i.val 0 : ℤ) + ((cubes k).dQ.getD i.val 0 : ℤ) else 0)) =
      (∑ k : Fin 88,
        (((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Au.getD i.val []).getD t 0 * ((cubes k).Au.getD j.val []).getD t 0 : ℕ) : ℤ) +
         ((∑ t ∈ Finset.range (cubes k).R, ((cubes k).Bu.getD i.val []).getD t 0 * ((cubes k).Bu.getD j.val []).getD t 0 : ℕ) : ℤ) +
         2 * ((cubes k).R : ℤ) * (certO : ℤ) * (certO : ℤ) +
         (if j.val = i.val then ((cubes k).dP.getD i.val 0 : ℤ) + ((cubes k).dQ.getD i.val 0 : ℤ) else 0))) -
      (certO : ℤ) * (∑ k : Fin 88, (((cubes k).sA.getD i.val 0 : ℤ) + ((cubes k).sB.getD i.val 0 : ℤ))) -
      (certO : ℤ) * (∑ k : Fin 88, (((cubes k).sA.getD j.val 0 : ℤ) + ((cubes k).sB.getD j.val 0 : ℤ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdist]
  linarith

private lemma global_Res_approx_eq
    (cubes : (k : Fin 88) → CubeCert k)
    (Z0u Lu ResPos ResNeg : List (List ℕ))
    (sL Lcols totPosRows totSAB : List ℕ)
    (hZ0 : checkZ0Mat Z0u = true)
    (hL : checkMatRowsBound certN certM30 certN Lu sL = true)
    (hLc : eqNatList (packColsFromRows certN Lu) Lcols = true)
    (hResDom : checkResDom ResPos ResNeg = true)
    (htotPos_len : totPosRows.length = 91)
    (htotPos_eq : ∀ i : Fin 91, totPosRows.getD i.val 0 =
      ∑ k : Fin 88, (cubePosRows (cubes k).R (cubes k).Acols (cubes k).Bcols
        (cubes k).Au (cubes k).Bu (cubes k).dP (cubes k).dQ).getD i.val 0)
    (htotSAB_len : totSAB.length = 91)
    (htotSAB_eq : ∀ i : Fin 91, totSAB.getD i.val 0 =
      ∑ k : Fin 88, ((cubes k).sA.getD i.val 0 + (cubes k).sB.getD i.val 0))
    (hAssembly : checkGlobalAssembly Lcols ResPos ResNeg Z0u totPosRows Lu totSAB sL = true)
    (i j : Fin 91) :
    mkResApprox ResPos ResNeg i j =
      ((J0Realᵀ * mkZ0Approx Z0u * J0Real - mkZ0Approx Z0u) -
        (∑ k : Fin 88, (mkA (cubes k) * (mkA (cubes k))ᵀ + mkB (cubes k) * (mkB (cubes k))ᵀ +
          Matrix.diagonal (fun x => mkdP (cubes k) x + mkdQ (cubes k) x))) -
        mkL Lu * (mkL Lu)ᵀ) i j := by
  have hS_sq := certS_sq_real
  rcases checkZ0Mat_spec hZ0 with ⟨hZ0l, hZ0rl, _, _, _, _, _, _, _⟩
  have hResZ := global_Res_slot_int cubes Z0u Lu ResPos ResNeg sL Lcols totPosRows totSAB
    hZ0 hL hLc hResDom htotPos_len htotPos_eq htotSAB_len htotSAB_eq hAssembly i j
  have hJ0Z0 : (J0Realᵀ * mkZ0Approx Z0u * J0Real) i j =
      ((((extractShift0Mat Z0u).getD i.val []).getD j.val 0 : ℤ) - (certOH : ℤ) : ℝ) / (certS2 : ℝ) := by
    rw [J0Real_conj_apply, extractShift0Mat_getD Z0u hZ0l hZ0rl i j]
    cases smap0Fin i with
    | none => simp
    | some si =>
      cases smap0Fin j with
      | none => simp
      | some sj => simp [mkZ0Approx]
  have hL_real : (mkL Lu * (mkL Lu)ᵀ) i j =
      (∑ t : Fin 91, (((Lu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) *
        (((Lu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ)) / (certS2 : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mkL, Matrix.of_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => by rw [div_mul_div_comm, hS_sq]
  have hk_real : ∀ k : Fin 88,
      (mkA (cubes k) * (mkA (cubes k))ᵀ + mkB (cubes k) * (mkB (cubes k))ᵀ +
        Matrix.diagonal (fun x => mkdP (cubes k) x + mkdQ (cubes k) x)) i j =
      ((∑ t : Fin (cubes k).R, ((((cubes k).Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) *
          ((((cubes k).Au.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ)) +
       (∑ t : Fin (cubes k).R, ((((cubes k).Bu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) *
          ((((cubes k).Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ)) +
       (if i = j then (((cubes k).dP.getD i.val 0 : ℕ) : ℝ) + (((cubes k).dQ.getD i.val 0 : ℕ) : ℝ) else 0)) / (certS2 : ℝ) := by
    intro k
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mkA, mkB, mkdP, mkdQ, Matrix.of_apply]
    have h1 : ∑ t : Fin (cubes k).R,
        (((((cubes k).Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) / (certS : ℝ)) *
        (((((cubes k).Au.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) / (certS : ℝ)) =
        (∑ t : Fin (cubes k).R,
          ((((cubes k).Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) *
          ((((cubes k).Au.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ)) / (certS2 : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t _ => by rw [div_mul_div_comm, hS_sq]
    have h2 : ∑ t : Fin (cubes k).R,
        (((((cubes k).Bu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) / (certS : ℝ)) *
        (((((cubes k).Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) / (certS : ℝ)) =
        (∑ t : Fin (cubes k).R,
          ((((cubes k).Bu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ) *
          ((((cubes k).Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ) : ℝ)) / (certS2 : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t _ => by rw [div_mul_div_comm, hS_sq]
    rw [h1, h2]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [hij, ↓reduceIte, add_zero]; ring
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sum_apply, hJ0Z0, hL_real]
  simp_rw [hk_real]
  dsimp only [mkResApprox, mkZ0Approx, Matrix.of_apply]
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_div]
  congr 1
  have hResR : (((ResPos.getD i.val []).getD j.val 0 : ℤ) - ((ResNeg.getD i.val []).getD j.val 0 : ℤ) : ℝ) =
      (((((extractShift0Mat Z0u).getD i.val []).getD j.val 0 : ℤ) - ((Z0u.getD i.val []).getD j.val 0 : ℤ)) -
      (∑ k : Fin 88,
        ((∑ t : Fin (cubes k).R, ((((cubes k).Au.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
          ((((cubes k).Au.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ))) +
         (∑ t : Fin (cubes k).R, ((((cubes k).Bu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
          ((((cubes k).Bu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ))) +
         (if i = j then ((cubes k).dP.getD i.val 0 : ℤ) + ((cubes k).dQ.getD i.val 0 : ℤ) else 0))) -
      (∑ t : Fin 91, (((Lu.getD i.val []).getD t.val 0 : ℤ) - (certO : ℤ)) *
        (((Lu.getD j.val []).getD t.val 0 : ℤ) - (certO : ℤ))) : ℝ) := by
    exact_mod_cast hResZ
  push_cast at hResR ⊢
  linarith

private lemma global_Res_diagDom
    (Z0u ResPos ResNeg : List (List ℕ))
    (Res : Matrix (Fin 91) (Fin 91) ℝ)
    (hZ0 : checkZ0Mat Z0u = true)
    (hResDom : checkResDom ResPos ResNeg = true)
    (hdiff : ∀ a b : Fin 91, Res a b = mkResApprox ResPos ResNeg a b + (mkZ0Approx Z0u a b - mkZ0 Z0u a b)) :
    ∀ i : Fin 91, ∑ j ∈ Finset.univ.erase i, |Res i j| < Res i i := by
  have hS2_pos := certS2_pos_real
  rcases checkZ0Mat_spec hZ0 with ⟨_, _, _, _, hZ0_01, hZ0_02, _, _, hZ0_sym⟩
  rcases checkResDom_spec hResDom with ⟨_, _, _, _, _, hRnDiag, hRdom⟩
  intro i
  have hdiag : Res i i = (((ResPos.getD i.val []).getD i.val 0 : ℕ) : ℝ) / (certS2 : ℝ) := by
    rw [hdiff i i]
    have hnot : ¬ ((i.val = 0 ∧ (i.val = 1 ∨ i.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ i.val = 0)) := by omega
    simp only [mkZ0, Matrix.of_apply, hnot, ↓reduceIte, sub_self, add_zero, mkResApprox, hRnDiag i.val i.isLt]
    simp
  have hoff_entry : ∀ j ∈ Finset.univ.erase i,
      |Res i j| ≤ ((((ResPos.getD i.val []).getD j.val 0 : ℕ) : ℝ) +
        (((ResNeg.getD i.val []).getD j.val 0 : ℕ) : ℝ) +
        (if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) then (1 : ℝ) else 0)) / (certS2 : ℝ) := by
    intro j _
    rw [hdiff i j]
    have habs1 : |mkResApprox ResPos ResNeg i j| ≤
        ((((ResPos.getD i.val []).getD j.val 0 : ℕ) : ℝ) +
          (((ResNeg.getD i.val []).getD j.val 0 : ℕ) : ℝ)) / (certS2 : ℝ) := by
      dsimp only [mkResApprox, Matrix.of_apply]
      rw [abs_div, abs_of_pos hS2_pos]
      refine div_le_div_of_nonneg_right ?_ hS2_pos.le
      have hp : (0 : ℝ) ≤ (((ResPos.getD i.val []).getD j.val 0 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm : (0 : ℝ) ≤ (((ResNeg.getD i.val []).getD j.val 0 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast; rw [abs_le]; constructor <;> linarith
    have habs2 : |mkZ0Approx Z0u i j - mkZ0 Z0u i j| ≤
        (if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) then (1 : ℝ) else 0) / (certS2 : ℝ) := by
      by_cases hc : (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0)
      · simp only [hc, ↓reduceIte, mkZ0, Matrix.of_apply, mkZ0Approx]
        have hval : (Z0u.getD i.val []).getD j.val 0 = certOH + rHalfIntList.getD 1 0 := by
          rcases hc with ⟨hi0, hj1 | hj2⟩ | ⟨hi1 | hi2, hj0⟩
          · rw [hi0, hj1]; exact hZ0_01
          · rw [hi0, hj2]; exact hZ0_02
          · rw [hZ0_sym i.val i.isLt j.val j.isLt, hj0, hi1]; exact hZ0_01
          · rw [hZ0_sym i.val i.isLt j.val j.isLt, hj0, hi2]; exact hZ0_02
        rw [hval]
        push_cast
        have hsub : ((certOH : ℝ) + (rHalfIntList.getD 1 0 : ℝ) - (certOH : ℝ)) = (rHalfIntList.getD 1 0 : ℝ) := by ring
        rw [hsub]
        simpa using rHalfInt_approx 1 (by omega)
      · simp only [hc, ↓reduceIte, mkZ0, Matrix.of_apply, sub_self, abs_zero, zero_div, le_refl]
    calc |mkResApprox ResPos ResNeg i j + (mkZ0Approx Z0u i j - mkZ0 Z0u i j)|
        ≤ |mkResApprox ResPos ResNeg i j| + |mkZ0Approx Z0u i j - mkZ0 Z0u i j| := abs_add_le _ _
      _ ≤ ((((ResPos.getD i.val []).getD j.val 0 : ℕ) : ℝ) + (((ResNeg.getD i.val []).getD j.val 0 : ℕ) : ℝ)) / (certS2 : ℝ) +
          (if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) then (1 : ℝ) else 0) / (certS2 : ℝ) :=
        add_le_add habs1 habs2
      _ = _ := by rw [← add_div]
  have hsum_le := Finset.sum_le_sum hoff_entry
  rw [← Finset.sum_div] at hsum_le
  rw [hdiag]
  refine lt_of_le_of_lt hsum_le (div_lt_div_of_pos_right ?_ hS2_pos)
  have hslack_le : ∑ j ∈ Finset.univ.erase i,
      (if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) then (1 : ℝ) else 0) ≤
      if i.val < 3 then (2 : ℝ) else 0 := by
    by_cases hi0 : i.val = 0
    · have hi3 : i.val < 3 := by omega
      simp only [hi3, ↓reduceIte]
      have hsub : ∀ j ∈ Finset.univ.erase i,
          (if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) then (1 : ℝ) else 0) ≤
          (if j = ⟨1, by omega⟩ then (1 : ℝ) else 0) + (if j = ⟨2, by omega⟩ then (1 : ℝ) else 0) := by
        intro j _
        split_ifs with hc h1 h2 h2'
        · norm_num
        · norm_num
        · norm_num
        · exfalso
          have hne1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
          have hne2 : j.val ≠ 2 := fun h => h2' (Fin.ext h)
          omega
        · norm_num
        · norm_num
        · norm_num
        · norm_num
      refine (Finset.sum_le_sum hsub).trans ?_
      rw [Finset.sum_add_distrib]
      have h1 : ∑ j ∈ Finset.univ.erase i, (if j = ⟨1, by omega⟩ then (1 : ℝ) else 0) ≤ 1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun _ _ _ => by split_ifs <;> norm_num).trans ?_
        simp
      have h2 : ∑ j ∈ Finset.univ.erase i, (if j = ⟨2, by omega⟩ then (1 : ℝ) else 0) ≤ 1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun _ _ _ => by split_ifs <;> norm_num).trans ?_
        simp
      linarith
    · by_cases hi3 : i.val < 3
      · simp only [hi3, ↓reduceIte]
        have hsub : ∀ j ∈ Finset.univ.erase i,
            (if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) then (1 : ℝ) else 0) ≤
            if j = ⟨0, by omega⟩ then (1 : ℝ) else 0 := by
          intro j _
          split_ifs with hc h0
          · norm_num
          · exfalso
            have hne0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
            omega
          · norm_num
          · norm_num
        refine (Finset.sum_le_sum hsub).trans ?_
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun _ _ _ => by split_ifs <;> norm_num).trans ?_
        simp
      · simp only [hi3, ↓reduceIte]
        have hzero : ∀ j ∈ Finset.univ.erase i,
            (if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) then (1 : ℝ) else 0) = 0 := by
          intro j _
          have hnot : ¬ ((i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0)) := by omega
          simp only [hnot, ↓reduceIte]
        rw [Finset.sum_eq_zero hzero]
  have hdomR : (∑ j ∈ Finset.univ.erase i,
        ((((ResPos.getD i.val []).getD j.val 0 : ℕ) : ℝ) + (((ResNeg.getD i.val []).getD j.val 0 : ℕ) : ℝ))) +
      (if i.val < 3 then (2 : ℝ) else 0) <
      (((ResPos.getD i.val []).getD i.val 0 : ℕ) : ℝ) := by
    have hcast : (((∑ j ∈ Finset.univ.erase i, ((ResPos.getD i.val []).getD j.val 0 + (ResNeg.getD i.val []).getD j.val 0)) +
        (if i.val < 3 then 2 else 0) : ℕ) : ℝ) < (((ResPos.getD i.val []).getD i.val 0 : ℕ) : ℝ) := by
      exact_mod_cast hRdom i
    push_cast at hcast
    split_ifs at hcast ⊢ <;> linarith
  simp_rw [Finset.sum_add_distrib] at hdomR ⊢
  linarith

theorem main_bohr_from_verified_cert
    (cubes : (k : Fin 88) → CubeCert k)
    (hH_swap : ∀ (k : Fin 88) (i j : Fin 91) (hk' : (swap91 ⟨k.val + 3, by omega⟩).val - 3 < 88),
      ((cubes ⟨(swap91 ⟨k.val + 3, by omega⟩).val - 3, hk'⟩).Hu.getD (swap91 i).val []).getD (swap91 j).val 0 =
      ((cubes k).Hu.getD i.val []).getD j.val 0)
    (Z0u Lu ResPos ResNeg : List (List ℕ))
    (sL Lcols totPosRows totSAB : List ℕ)
    (hZ0 : checkZ0Mat Z0u = true)
    (hL : checkMatRowsBound certN certM30 certN Lu sL = true)
    (hLc : eqNatList (packColsFromRows certN Lu) Lcols = true)
    (hResDom : checkResDom ResPos ResNeg = true)
    (htotPos_len : totPosRows.length = 91)
    (htotPos_eq : ∀ i : Fin 91, totPosRows.getD i.val 0 =
      ∑ k : Fin 88, (cubePosRows (cubes k).R (cubes k).Acols (cubes k).Bcols
        (cubes k).Au (cubes k).Bu (cubes k).dP (cubes k).dQ).getD i.val 0)
    (htotSAB_len : totSAB.length = 91)
    (htotSAB_eq : ∀ i : Fin 91, totSAB.getD i.val 0 =
      ∑ k : Fin 88, ((cubes k).sA.getD i.val 0 + (cubes k).sB.getD i.val 0))
    (hAssembly : checkGlobalAssembly Lcols ResPos ResNeg Z0u totPosRows Lu totSAB sL = true) :
    IsBohrAdmissible (2101 / 6938) ∧ (2101 / 6938 : ℝ) ≤ bohrRadius := by
  rcases checkZ0Mat_spec hZ0 with ⟨_, _, _, hZ0_00, _, _, hZ0_0ge3, hZ0_sw, hZ0_sym⟩
  let Res : Matrix (Fin 91) (Fin 91) ℝ :=
    (J0Realᵀ * mkZ0 Z0u * J0Real - mkZ0 Z0u) -
      (∑ k : Fin 88, (mkA (cubes k) * (mkA (cubes k))ᵀ + mkB (cubes k) * (mkB (cubes k))ᵀ +
        Matrix.diagonal (fun i => mkdP (cubes k) i + mkdQ (cubes k) i))) -
      mkL Lu * (mkL Lu)ᵀ
  have hZ0_symM : (mkZ0 Z0u).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, mkZ0, Matrix.of_apply, mkZ0Approx]
    have hiff : ((j.val = 0 ∧ (i.val = 1 ∨ i.val = 2)) ∨ ((j.val = 1 ∨ j.val = 2) ∧ i.val = 0)) ↔
        ((i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0)) := by tauto
    by_cases hc : (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0)
    · have h1 := hiff.mpr hc; simp only [hc, h1, ↓reduceIte]
    · have h1 : ¬ ((j.val = 0 ∧ (i.val = 1 ∨ i.val = 2)) ∨ ((j.val = 1 ∨ j.val = 2) ∧ i.val = 0)) := fun h => hc (hiff.mp h)
      simp only [hc, h1, ↓reduceIte, hZ0_sym j.val j.isLt i.val i.isLt]
  have hZ0_swapM : ∀ i j : Fin 91, mkZ0 Z0u (swap91 i) (swap91 j) = mkZ0 Z0u i j := by
    intro i j
    simp only [mkZ0, Matrix.of_apply, mkZ0Approx]
    have h0 : ∀ x : Fin 91, (swap91 x).val = 0 ↔ x.val = 0 := fun x => by
      constructor
      · intro h; have hx := congrArg swap91 (Fin.ext h : swap91 x = ⟨0, by omega⟩)
        rw [swap91_invol, swap91_0] at hx; exact congrArg Fin.val hx
      · intro h; rw [show x = ⟨0, by omega⟩ from Fin.ext h, swap91_0]
    have h12 : ∀ x : Fin 91, ((swap91 x).val = 1 ∨ (swap91 x).val = 2) ↔ (x.val = 1 ∨ x.val = 2) := fun x => by
      constructor
      · rintro (h | h)
        · have hx := congrArg swap91 (Fin.ext h : swap91 x = ⟨1, by omega⟩)
          rw [swap91_invol, swap91_1] at hx; exact Or.inr (congrArg Fin.val hx)
        · have hx := congrArg swap91 (Fin.ext h : swap91 x = ⟨2, by omega⟩)
          rw [swap91_invol, swap91_2] at hx; exact Or.inl (congrArg Fin.val hx)
      · rintro (h | h)
        · rw [show x = ⟨1, by omega⟩ from Fin.ext h, swap91_1]; exact Or.inr rfl
        · rw [show x = ⟨2, by omega⟩ from Fin.ext h, swap91_2]; exact Or.inl rfl
    have hiff : (((swap91 i).val = 0 ∧ ((swap91 j).val = 1 ∨ (swap91 j).val = 2)) ∨
        (((swap91 i).val = 1 ∨ (swap91 i).val = 2) ∧ (swap91 j).val = 0)) ↔
        ((i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0)) := by
      rw [h0 i, h0 j, h12 i, h12 j]
    by_cases hc : (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0)
    · have h1 := hiff.mpr hc; simp only [hc, h1, ↓reduceIte]
    · have h1 : ¬ (((swap91 i).val = 0 ∧ ((swap91 j).val = 1 ∨ (swap91 j).val = 2)) ∨
        (((swap91 i).val = 1 ∨ (swap91 i).val = 2) ∧ (swap91 j).val = 0)) := fun h => hc (hiff.mp h)
      simp only [hc, h1, ↓reduceIte, hZ0_sw i j]
  have hZ0_00M : mkZ0 Z0u ⟨0, by omega⟩ ⟨0, by omega⟩ = -((certBNum : ℝ) / (certBDen : ℝ)) / 2 := by
    simp only [mkZ0, Matrix.of_apply, mkZ0Approx]
    rw [hZ0_00]
    norm_num [certOH, certBHalfInt, certBNum, certBDen, certS2]
  have hZ0_01M : mkZ0 Z0u ⟨0, by omega⟩ ⟨1, by omega⟩ = ((2101 : ℝ) / 6938) / 2 := by
    dsimp only [mkZ0, Matrix.of_apply]; split_ifs <;> first | rfl | omega
  have hZ0_02M : mkZ0 Z0u ⟨0, by omega⟩ ⟨2, by omega⟩ = ((2101 : ℝ) / 6938) / 2 := by
    dsimp only [mkZ0, Matrix.of_apply]; split_ifs <;> first | rfl | omega
  have hZ0_0ge3M : ∀ i : Fin 91, 3 ≤ i.val → mkZ0 Z0u ⟨0, by omega⟩ i = 0 := by
    intro i hi
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    simp only [mkZ0, Matrix.of_apply, mkZ0Approx, h1, h2, or_self, and_false]
    rw [hZ0_0ge3 i.val hi i.isLt]
    simp
  have hH_row0M : ∀ (k : Fin 88) (j : Fin 91), mkH (cubes k) ⟨0, by omega⟩ j = 0 := by
    intro k j
    simp only [mkH, Matrix.of_apply, mkHApprox]
    have hnot : ¬ (0 = k.val + 3 ∧ j.val = 0) := by omega
    simp only [hnot, ↓reduceIte, (cubes k).hH_row0 j.val j.isLt]
    simp
  have hH_col0M : ∀ (k : Fin 88) (i : Fin 91), mkH (cubes k) i ⟨0, by omega⟩ =
      if i.val = k.val + 3 then ((2101 : ℝ) / 6938) ^ ((mons91 i).1 + (mons91 i).2) / 2 else 0 := by
    intro k i
    simp only [mkH, Matrix.of_apply, mkHApprox]
    by_cases hc : i.val = k.val + 3
    · simp only [hc, true_and, ↓reduceIte]
    · simp only [hc, false_and, ↓reduceIte, (cubes k).hH_col0 i.val i.isLt]
      simp
  have hH_swapM : ∀ (k : Fin 88) (i j : Fin 91) (hk' : (swap91 ⟨k.val + 3, by omega⟩).val - 3 < 88),
      mkH (cubes ⟨(swap91 ⟨k.val + 3, by omega⟩).val - 3, hk'⟩) (swap91 i) (swap91 j) = mkH (cubes k) i j := by
    intro k i j hk'
    simp only [mkH, Matrix.of_apply, mkHApprox]
    have hsw_ge3 : 3 ≤ (swap91 ⟨k.val + 3, by omega⟩).val := by
      by_contra hlt
      have h012 : (swap91 ⟨k.val + 3, by omega⟩).val = 0 ∨ (swap91 ⟨k.val + 3, by omega⟩).val = 1 ∨
          (swap91 ⟨k.val + 3, by omega⟩).val = 2 := by omega
      rcases h012 with h0 | h1 | h2
      · have := congrArg swap91 (Fin.ext h0 : swap91 ⟨k.val + 3, by omega⟩ = ⟨0, by omega⟩)
        rw [swap91_invol, swap91_0] at this; have := congrArg Fin.val this; dsimp at this; omega
      · have := congrArg swap91 (Fin.ext h1 : swap91 ⟨k.val + 3, by omega⟩ = ⟨1, by omega⟩)
        rw [swap91_invol, swap91_1] at this; have := congrArg Fin.val this; dsimp at this; omega
      · have := congrArg swap91 (Fin.ext h2 : swap91 ⟨k.val + 3, by omega⟩ = ⟨2, by omega⟩)
        rw [swap91_invol, swap91_2] at this; have := congrArg Fin.val this; dsimp at this; omega
    have hiff : ((swap91 i).val = (swap91 ⟨k.val + 3, by omega⟩).val - 3 + 3 ∧ (swap91 j).val = 0) ↔
        (i.val = k.val + 3 ∧ j.val = 0) := by
      have hsub : (swap91 ⟨k.val + 3, by omega⟩).val - 3 + 3 = (swap91 ⟨k.val + 3, by omega⟩).val := by omega
      rw [hsub]
      constructor
      · rintro ⟨hi, hj⟩
        have hi' := congrArg swap91 (Fin.ext hi : swap91 i = swap91 ⟨k.val + 3, by omega⟩)
        have hj' := congrArg swap91 (Fin.ext hj : swap91 j = ⟨0, by omega⟩)
        rw [swap91_invol, swap91_invol] at hi'
        rw [swap91_invol, swap91_0] at hj'
        exact ⟨congrArg Fin.val hi', congrArg Fin.val hj'⟩
      · rintro ⟨hi, hj⟩
        rw [show i = ⟨k.val + 3, by omega⟩ from Fin.ext hi, show j = ⟨0, by omega⟩ from Fin.ext hj, swap91_0]
        exact ⟨rfl, rfl⟩
    by_cases hc : i.val = k.val + 3 ∧ j.val = 0
    · have h1 := hiff.mpr hc
      simp only [hc, h1, and_self, ↓reduceIte, mons91_swap_deg i]
    · have h1 : ¬ ((swap91 i).val = (swap91 ⟨k.val + 3, by omega⟩).val - 3 + 3 ∧ (swap91 j).val = 0) :=
        fun h => hc (hiff.mp h)
      simp only [hc, h1, ↓reduceIte, hH_swap k i j hk']
  have hdiff : ∀ a b : Fin 91, Res a b = mkResApprox ResPos ResNeg a b + (mkZ0Approx Z0u a b - mkZ0 Z0u a b) := by
    intro a b
    rw [global_Res_approx_eq cubes Z0u Lu ResPos ResNeg sL Lcols totPosRows totSAB
      hZ0 hL hLc hResDom htotPos_len htotPos_eq htotSAB_len htotSAB_eq hAssembly a b]
    have hJeq : (J0Realᵀ * mkZ0 Z0u * J0Real) a b = (J0Realᵀ * mkZ0Approx Z0u * J0Real) a b := by
      rw [J0Real_conj_apply, J0Real_conj_apply]
      cases h1 : smap0Fin a with
      | none => rfl
      | some sa =>
        cases h2 : smap0Fin b with
        | none => rfl
        | some sb =>
          dsimp only
          have hne1 := smap0Fin_ne_zero a sa h1
          have hne2 := smap0Fin_ne_zero b sb h2
          simp only [mkZ0, Matrix.of_apply, hne1, hne2, false_and, and_false, or_self, ↓reduceIte]
    simp only [Res, Matrix.sub_apply, hJeq]; ring
  have hRes_dom := global_Res_diagDom Z0u ResPos ResNeg Res hZ0 hResDom hdiff
  have hZfam := matrixCube_posDef_of_sos_decomp (N := 91) (M := 88)
    (by omega) rfl mons91 mons91_1 mons91_2 swap91 swap91_invol swap91_0 swap91_1 swap91_2
    J0Real J1Real J1Real_eq_swap (2101 / 6938 : ℝ) ((certBNum : ℝ) / (certBDen : ℝ))
    (mkZ0 Z0u) hZ0_symM hZ0_swapM hZ0_00M hZ0_01M hZ0_02M hZ0_0ge3M
    (fun k => mkH (cubes k)) hH_row0M hH_col0M hH_swapM
    (fun k => (cubes k).R) (fun k => mkA (cubes k)) (fun k => mkB (cubes k))
    (fun k => mkdP (cubes k)) (fun k => mkdQ (cubes k))
    (fun k => cubeCert_hE_P (cubes k)) (fun k => cubeCert_hE_Q (cubes k))
    (mkL Lu) Res rfl hRes_dom
  exact isBohrAdmissible_of_dual_Z_family (N := 91) (K := 12)
    mons91 (by omega) mons91_bij mons91_inj mons91_0 mons91_1 mons91_2
    (J0Real.map Complex.ofReal) (J1Real.map Complex.ofReal)
    J0_J1_comm J0_nil13 J0_J1_deg_zero J0_J1_e0
    (2101 / 6938 : ℝ) ((certBNum : ℝ) / (certBDen : ℝ)) (18928376164 / 10000000000000000 : ℝ)
    (by norm_num) certB_add_tail_le_one newman_tail_le_c59a hZfam

end Optim.BohrRadius
