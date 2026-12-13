module

public import BidiscBohr.CertGeometry
public import BidiscBohr.KroneckerMatMul

@[expose] public section

namespace Optim.BohrRadius

open scoped Matrix

private lemma powW76List_len : powW76List.length = 91 := by decide

private lemma powW76List_getD_bool :
    (List.range 91).all (fun j => powW76List.getD j 0 == certW76 ^ j) = true := by
  decide

lemma powW76List_getD (j : ℕ) (hj : j < 91) : powW76List.getD j 0 = certW76 ^ j := by
  have h := List.all_eq_true.mp powW76List_getD_bool j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp h

private lemma certOnesW76_bool :
    (sumNatList powW76List 0 == certOnesW76) = true := by
  decide

lemma sumNatList_eq_sum (xs : List ℕ) (acc : ℕ) :
    sumNatList xs acc = acc + ∑ i ∈ Finset.range xs.length, xs.getD i 0 := by
  induction xs generalizing acc with
  | nil => simp [sumNatList]
  | cons x xr ih =>
    simp only [sumNatList, List.length_cons, Finset.sum_range_succ', ih]
    have h0 : (x :: xr).getD 0 0 = x := rfl
    have hs : ∀ i, (x :: xr).getD (i + 1) 0 = xr.getD i 0 := fun _ => rfl
    simp_rw [h0, hs]
    omega

lemma certOnesW76_eq : certOnesW76 = ∑ j ∈ Finset.range 91, certW76 ^ j := by
  have h1 : sumNatList powW76List 0 = certOnesW76 := beq_iff_eq.mp certOnesW76_bool
  rw [← h1, sumNatList_eq_sum, zero_add, powW76List_len]
  refine Finset.sum_congr rfl fun j hj => powW76List_getD j (Finset.mem_range.mp hj)

lemma linCombNat_eq_sum (as bs : List ℕ) (acc : ℕ) :
    linCombNat as bs acc =
      acc + ∑ t ∈ Finset.range (min as.length bs.length), as.getD t 0 * bs.getD t 0 := by
  induction as generalizing bs acc with
  | nil => simp [linCombNat]
  | cons a ar ih =>
    cases bs with
    | nil => simp [linCombNat]
    | cons b br =>
      simp only [linCombNat, List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ', ih]
      have ha0 : (a :: ar).getD 0 0 = a := rfl
      have hb0 : (b :: br).getD 0 0 = b := rfl
      have has : ∀ t, (a :: ar).getD (t + 1) 0 = ar.getD t 0 := fun _ => rfl
      have hbs : ∀ t, (b :: br).getD (t + 1) 0 = br.getD t 0 := fun _ => rfl
      simp_rw [ha0, hb0, has, hbs]
      omega

lemma packW76_eq_sum (xs : List ℕ) (hlen : xs.length = 91) :
    packW76 xs = ∑ j ∈ Finset.range 91, xs.getD j 0 * certW76 ^ j := by
  unfold packW76
  rw [linCombNat_eq_sum, zero_add, hlen, powW76List_len, min_self]
  refine Finset.sum_congr rfl fun j hj => by rw [powW76List_getD j (Finset.mem_range.mp hj)]

lemma eqNatList_eq {xs ys : List ℕ} (h : eqNatList xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [eqNatList] at h
  | cons x xr ih =>
    cases ys with
    | nil => simp [eqNatList] at h
    | cons y yr =>
      simp only [eqNatList] at h
      split_ifs at h with hxy
      rw [beq_iff_eq.mp hxy, ih h]

lemma eqMatNat_eq {xs ys : List (List ℕ)} (h : eqMatNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [eqMatNat] at h
  | cons x xr ih =>
    cases ys with
    | nil => simp [eqMatNat] at h
    | cons y yr =>
      simp only [eqMatNat] at h
      split_ifs at h with hxy
      rw [eqNatList_eq hxy, ih h]

lemma zipAddNat_len (xs ys : List ℕ) : (zipAddNat xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipAddNat]
  | cons x xr ih =>
    cases ys with
    | nil => simp [zipAddNat]
    | cons y yr => simp [zipAddNat, ih, Nat.add_min_add_right]

lemma zipAddNat_getD (xs ys : List ℕ) (i : ℕ) (hi : i < min xs.length ys.length) :
    (zipAddNat xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xr ih =>
    cases ys with
    | nil => simp at hi
    | cons y yr =>
      cases i with
      | zero => rfl
      | succ k => exact ih yr k (by simp at hi ⊢; omega)

lemma addTwoRows_len (as xs ys : List ℕ) :
    (addTwoRows as xs ys).length = min as.length (min xs.length ys.length) := by
  induction as generalizing xs ys with
  | nil => simp [addTwoRows]
  | cons a ar ih =>
    cases xs with
    | nil => simp [addTwoRows]
    | cons x xr =>
      cases ys with
      | nil => simp [addTwoRows]
      | cons y yr => simp [addTwoRows, ih, Nat.add_min_add_right]

lemma addTwoRows_getD (as xs ys : List ℕ) (i : ℕ)
    (hi : i < min as.length (min xs.length ys.length)) :
    (addTwoRows as xs ys).getD i 0 = as.getD i 0 + xs.getD i 0 + ys.getD i 0 := by
  induction as generalizing xs ys i with
  | nil => simp at hi
  | cons a ar ih =>
    cases xs with
    | nil => simp at hi
    | cons x xr =>
      cases ys with
      | nil => simp at hi
      | cons y yr =>
        cases i with
        | zero => rfl
        | succ k => exact ih xr yr k (by simp at hi ⊢; omega)

lemma zipAdd4Nat_len (a b c d : List ℕ) :
    (zipAdd4Nat a b c d).length = min a.length (min b.length (min c.length d.length)) := by
  induction a generalizing b c d with
  | nil => simp [zipAdd4Nat]
  | cons x xr ih =>
    cases b with
    | nil => simp [zipAdd4Nat]
    | cons y yr =>
      cases c with
      | nil => simp [zipAdd4Nat]
      | cons z zr =>
        cases d with
        | nil => simp [zipAdd4Nat]
        | cons w wr => simp [zipAdd4Nat, ih, Nat.add_min_add_right]

lemma zipAdd4Nat_getD (a b c d : List ℕ) (i : ℕ)
    (hi : i < min a.length (min b.length (min c.length d.length))) :
    (zipAdd4Nat a b c d).getD i 0 = a.getD i 0 + b.getD i 0 + c.getD i 0 + d.getD i 0 := by
  induction a generalizing b c d i with
  | nil => simp at hi
  | cons x xr ih =>
    cases b with
    | nil => simp at hi
    | cons y yr =>
      cases c with
      | nil => simp at hi
      | cons z zr =>
        cases d with
        | nil => simp at hi
        | cons w wr =>
          cases i with
          | zero => rfl
          | succ k => exact ih yr zr wr k (by simp at hi ⊢; omega)

lemma addRowScaled_len (p : ℕ) (row acc : List ℕ) :
    (addRowScaled p row acc).length = min row.length acc.length := by
  induction row generalizing acc with
  | nil => simp [addRowScaled]
  | cons a ar ih =>
    cases acc with
    | nil => simp [addRowScaled]
    | cons s sr => simp [addRowScaled, ih, Nat.add_min_add_right]

lemma addRowScaled_getD (p : ℕ) (row acc : List ℕ) (t : ℕ) (ht : t < min row.length acc.length) :
    (addRowScaled p row acc).getD t 0 = acc.getD t 0 + row.getD t 0 * p := by
  induction row generalizing acc t with
  | nil => simp at ht
  | cons a ar ih =>
    cases acc with
    | nil => simp at ht
    | cons s sr =>
      cases t with
      | zero => rfl
      | succ k => exact ih sr k (by simp at ht ⊢; omega)

lemma packColsFromRowsAux_len (rows : List (List ℕ)) (ps acc : List ℕ)
    (hlen : ∀ r ∈ rows, r.length = acc.length) :
    (packColsFromRowsAux rows ps acc).length = acc.length := by
  induction rows generalizing ps acc with
  | nil => rfl
  | cons r rs ih =>
    cases ps with
    | nil => rfl
    | cons p ps' =>
      simp only [packColsFromRowsAux]
      have hr : r.length = acc.length := hlen r (by simp)
      have hnew : (addRowScaled p r acc).length = acc.length := by
        rw [addRowScaled_len, hr, min_self]
      rw [ih ps' (addRowScaled p r acc) (fun r' hr' => by rw [hnew]; exact hlen r' (by simp [hr'])), hnew]

lemma packColsFromRowsAux_getD (rows : List (List ℕ)) (ps acc : List ℕ)
    (hlen : ∀ r ∈ rows, r.length = acc.length) (t : ℕ) (ht : t < acc.length) :
    (packColsFromRowsAux rows ps acc).getD t 0 =
      acc.getD t 0 + ∑ i ∈ Finset.range (min rows.length ps.length),
        (rows.getD i []).getD t 0 * ps.getD i 0 := by
  induction rows generalizing ps acc with
  | nil => simp [packColsFromRowsAux]
  | cons r rs ih =>
    cases ps with
    | nil => simp [packColsFromRowsAux]
    | cons p ps' =>
      simp only [packColsFromRowsAux, List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ']
      have hr : r.length = acc.length := hlen r (by simp)
      have hnew : (addRowScaled p r acc).length = acc.length := by
        rw [addRowScaled_len, hr, min_self]
      rw [ih ps' (addRowScaled p r acc) (fun r' hr' => by rw [hnew]; exact hlen r' (by simp [hr'])) (by omega)]
      rw [addRowScaled_getD p r acc t (by omega)]
      have h0r : (r :: rs).getD 0 [] = r := rfl
      have h0p : (p :: ps').getD 0 0 = p := rfl
      have hsr : ∀ i, (r :: rs).getD (i + 1) [] = rs.getD i [] := fun _ => rfl
      have hsp : ∀ i, (p :: ps').getD (i + 1) 0 = ps'.getD i 0 := fun _ => rfl
      simp_rw [h0r, h0p, hsr, hsp]
      omega

lemma packColsFromRows_len (R : ℕ) (rows : List (List ℕ))
    (hr_len : ∀ r ∈ rows, r.length = R) :
    (packColsFromRows R rows).length = R := by
  unfold packColsFromRows
  have hrep : (List.replicate R 0).length = R := List.length_replicate
  rw [packColsFromRowsAux_len rows powW76List (List.replicate R 0)
    (fun r hr => by rw [hrep]; exact hr_len r hr), hrep]

lemma packColsFromRows_getD (R : ℕ) (rows : List (List ℕ))
    (hrows_len : rows.length = 91)
    (hr_len : ∀ r ∈ rows, r.length = R) (t : ℕ) (ht : t < R) :
    (packColsFromRows R rows).getD t 0 =
      ∑ i ∈ Finset.range 91, (rows.getD i []).getD t 0 * certW76 ^ i := by
  unfold packColsFromRows
  have hrep : (List.replicate R 0).length = R := List.length_replicate
  rw [packColsFromRowsAux_getD rows powW76List (List.replicate R 0)
    (fun r hr => by rw [hrep]; exact hr_len r hr) t (by omega)]
  have hzero : (List.replicate R 0).getD t 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, ht]
  rw [hzero, zero_add, hrows_len, powW76List_len, min_self]
  refine Finset.sum_congr rfl fun i hi => by rw [powW76List_getD i (Finset.mem_range.mp hi)]

lemma checkRowBoundSum_spec {M n : ℕ} {row : List ℕ} {acc target : ℕ}
    (h : checkRowBoundSum M n row acc target = true) :
    row.length = n ∧
    (∀ t < n, row.getD t 0 < M) ∧
    acc + ∑ t ∈ Finset.range n, row.getD t 0 = target := by
  induction n generalizing row acc with
  | zero =>
    cases row with
    | nil =>
      simp only [checkRowBoundSum, beq_iff_eq] at h
      exact ⟨rfl, fun t ht => by omega, by simpa using h⟩
    | cons _ _ => simp [checkRowBoundSum] at h
  | succ n ih =>
    cases row with
    | nil => simp [checkRowBoundSum] at h
    | cons x xr =>
      simp only [checkRowBoundSum] at h
      split_ifs at h with hx
      rcases ih h with ⟨hlen, hlt, hsum⟩
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact hx
        | succ k => exact hlt k (by omega)
      · rw [Finset.sum_range_succ']
        have h0 : (x :: xr).getD 0 0 = x := rfl
        have hs : ∀ k, (x :: xr).getD (k + 1) 0 = xr.getD k 0 := fun _ => rfl
        simp_rw [h0, hs]
        omega

lemma checkMatRowsBound_spec {R M n : ℕ} {rows : List (List ℕ)} {sums : List ℕ}
    (h : checkMatRowsBound R M n rows sums = true) :
    rows.length = n ∧ sums.length = n ∧
    (∀ r ∈ rows, r.length = R) ∧
    (∀ i < n, ∀ t < R, (rows.getD i []).getD t 0 < M) ∧
    (∀ i < n, ∑ t ∈ Finset.range R, (rows.getD i []).getD t 0 = sums.getD i 0) := by
  induction n generalizing rows sums with
  | zero =>
    cases rows with
    | nil =>
      cases sums with
      | nil => refine ⟨rfl, rfl, by simp, fun i hi => by omega, fun i hi => by omega⟩
      | cons _ _ => simp [checkMatRowsBound] at h
    | cons _ _ => simp [checkMatRowsBound] at h
  | succ n ih =>
    cases rows with
    | nil => simp [checkMatRowsBound] at h
    | cons row rs =>
      cases sums with
      | nil => simp [checkMatRowsBound] at h
      | cons s ss =>
        simp only [checkMatRowsBound] at h
        split_ifs at h with hrow
        rcases checkRowBoundSum_spec hrow with ⟨hrlen, hrlt, hrsum⟩
        rcases ih h with ⟨ihrl, ihsl, ihr, ihlt, ihs⟩
        refine ⟨by simp [ihrl], by simp [ihsl], ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hrs
          · exact hrlen
          · exact ihr r hrs
        · intro i hi t ht
          cases i with
          | zero => exact hrlt t ht
          | succ k => exact ihlt k (by omega) t ht
        · intro i hi
          cases i with
          | zero => simpa using hrsum
          | succ k => exact ihs k (by omega)

lemma checkAllEqNat_spec {v n : ℕ} {xs : List ℕ} (h : checkAllEqNat v n xs = true) :
    xs.length = n ∧ ∀ i < n, xs.getD i 0 = v := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl, fun i hi => by omega⟩
    | cons _ _ => simp [checkAllEqNat] at h
  | succ n ih =>
    cases xs with
    | nil => simp [checkAllEqNat] at h
    | cons x xr =>
      simp only [checkAllEqNat] at h
      split_ifs at h with hx
      rcases ih h with ⟨hl, hall⟩
      refine ⟨by simp [hl], ?_⟩
      intro i hi
      cases i with
      | zero => exact beq_iff_eq.mp hx
      | succ k => exact hall k (by omega)

lemma checkAllLtLen_spec {M n : ℕ} {xs : List ℕ} (h : checkAllLtLen M n xs = true) :
    xs.length = n ∧ ∀ i < n, xs.getD i 0 < M := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl, fun i hi => by omega⟩
    | cons _ _ => simp [checkAllLtLen] at h
  | succ n ih =>
    cases xs with
    | nil => simp [checkAllLtLen] at h
    | cons x xr =>
      simp only [checkAllLtLen] at h
      split_ifs at h with hx
      rcases ih h with ⟨hl, hall⟩
      refine ⟨by simp [hl], ?_⟩
      intro i hi
      cases i with
      | zero => exact hx
      | succ k => exact hall k (by omega)

private lemma list_map_range_getD {α : Type} (d : α) (xs : List α) :
    (List.range xs.length).map (fun k => xs.getD k d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

private lemma extractShift0Aux_map {α β : Type} (f : α → β) (fill : α) :
    ∀ (grp r : ℕ) (xs : List α),
      (extractShift0Aux fill grp r xs).map f = extractShift0Aux (f fill) grp r (xs.map f) := by
  intro grp r xs
  induction xs generalizing grp r with
  | nil =>
    unfold extractShift0Aux
    by_cases h13 : (grp == 13) = true
    · simp [h13]
    · cases r <;> simp [h13]
  | cons x xr ih =>
    unfold extractShift0Aux
    by_cases h13 : (grp == 13) = true
    · simp [h13]
    · cases r with
      | zero =>
        simp only [h13, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact ih (grp + 1) (grp + 1)
      | succ r' =>
        simp only [h13, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact congrArg (f x :: ·) (ih grp r')

private lemma extractShift0Row_map {α β : Type} (f : α → β) (fill : α) (xs : List α) :
    (extractShift0Row fill xs).map f = extractShift0Row (f fill) (xs.map f) := by
  cases xs with
  | nil => rfl
  | cons x xr => exact extractShift0Aux_map f fill 1 1 xr

private def shift0IndexList : List (Option ℕ) :=
  extractShift0Row none ((List.range 91).map some)

private lemma shift0IndexList_eq : shift0IndexList = smap0List := by decide

private lemma smap0List_len : smap0List.length = 91 := by decide

private lemma smap0List_lt_bool :
    (List.finRange 91).all (fun i =>
      match smap0List.getD i.val none with
      | none => true
      | some k => k < 91) = true := by
  decide

lemma extractShift0Row_eq_map {α : Type} (fill : α) (xs : List α) (hlen : xs.length = 91) :
    extractShift0Row fill xs =
      smap0List.map (fun o => match o with | none => fill | some k => xs.getD k fill) := by
  let f : Option ℕ → α := fun o => match o with | none => fill | some k => xs.getD k fill
  have hxs : ((List.range 91).map some).map f = xs := by
    rw [List.map_map]
    have h1 : (f ∘ some) = fun k => xs.getD k fill := rfl
    rw [h1, ← hlen, list_map_range_getD]
  have hmap := extractShift0Row_map f none ((List.range 91).map some)
  rw [hxs] at hmap
  change shift0IndexList.map f = extractShift0Row fill xs at hmap
  rw [shift0IndexList_eq] at hmap
  exact hmap.symm

lemma extractShift0Row_len {α : Type} (fill : α) (xs : List α) (hlen : xs.length = 91) :
    (extractShift0Row fill xs).length = 91 := by
  rw [extractShift0Row_eq_map fill xs hlen, List.length_map, smap0List_len]

lemma extractShift0Row_getD {α : Type} (fill : α) (xs : List α) (hlen : xs.length = 91)
    (i : Fin 91) :
    (extractShift0Row fill xs).getD i.val fill =
      match smap0Fin i with
      | none => fill
      | some si => xs.getD si.val fill := by
  rw [extractShift0Row_eq_map fill xs hlen]
  have hi : i.val < smap0List.length := by rw [smap0List_len]; exact i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  have hget : smap0List[i.val] = smap0List.getD i.val none := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hget]
  unfold smap0Fin
  have hlt := List.all_eq_true.mp smap0List_lt_bool i (List.mem_finRange i)
  cases h : smap0List.getD i.val none with
  | none => rfl
  | some k =>
    rw [h] at hlt
    have hk : k < 91 := of_decide_eq_true hlt
    simp [hk]

lemma extractShift0Mat_len (M : List (List ℕ)) (hlen : M.length = 91) :
    (extractShift0Mat M).length = 91 := by
  unfold extractShift0Mat
  rw [List.length_map, extractShift0Row_len _ M hlen]

lemma extractShift0Mat_row_len (M : List (List ℕ)) (hlen : M.length = 91)
    (hr : ∀ r ∈ M, r.length = 91) (i : Fin 91) :
    ((extractShift0Mat M).getD i.val []).length = 91 := by
  unfold extractShift0Mat
  have hl : (extractShift0Row (List.replicate certN certOH) M).length = 91 :=
    extractShift0Row_len _ M hlen
  have hi : i.val < (extractShift0Row (List.replicate certN certOH) M).length := by omega
  have hget : ((extractShift0Row (List.replicate certN certOH) M).map (extractShift0Row certOH)).getD i.val [] =
      extractShift0Row certOH ((extractShift0Row (List.replicate certN certOH) M).getD i.val (List.replicate certN certOH)) := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hget, extractShift0Row_getD _ M hlen i]
  cases h : smap0Fin i with
  | none =>
    exact extractShift0Row_len certOH (List.replicate certN certOH) (by simp [certN])
  | some si =>
    have hsi : si.val < M.length := by omega
    have hmem : M.getD si.val (List.replicate certN certOH) ∈ M := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsi, Option.getD_some]
      exact List.getElem_mem hsi
    exact extractShift0Row_len certOH _ (hr _ hmem)

lemma extractShift0Mat_getD (M : List (List ℕ)) (hlen : M.length = 91)
    (hr : ∀ r ∈ M, r.length = 91) (i j : Fin 91) :
    ((extractShift0Mat M).getD i.val []).getD j.val 0 =
      match smap0Fin i, smap0Fin j with
      | some si, some sj => (M.getD si.val []).getD sj.val 0
      | _, _ => certOH := by
  unfold extractShift0Mat
  have hl : (extractShift0Row (List.replicate certN certOH) M).length = 91 :=
    extractShift0Row_len _ M hlen
  have hi : i.val < (extractShift0Row (List.replicate certN certOH) M).length := by omega
  have hget : ((extractShift0Row (List.replicate certN certOH) M).map (extractShift0Row certOH)).getD i.val [] =
      extractShift0Row certOH ((extractShift0Row (List.replicate certN certOH) M).getD i.val (List.replicate certN certOH)) := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hget, extractShift0Row_getD _ M hlen i]
  have hget0 : ∀ (xs : List ℕ), xs.length = 91 → xs.getD j.val 0 = xs.getD j.val certOH := by
    intro xs hxl
    have hj : j.val < xs.length := by omega
    simp [List.getD_eq_getElem?_getD, hj]
  cases h1 : smap0Fin i with
  | none =>
    dsimp only
    have hlen_r : (extractShift0Row certOH (List.replicate certN certOH)).length = 91 :=
      extractShift0Row_len certOH _ (by simp [certN])
    rw [hget0 _ hlen_r, extractShift0Row_getD certOH _ (by simp [certN]) j]
    cases h2 : smap0Fin j with
    | none => rfl
    | some sj =>
      dsimp only
      have hsj : sj.val < certN := sj.isLt
      simp [List.getD_eq_getElem?_getD, hsj]
  | some si =>
    dsimp only
    have hsi : si.val < M.length := by omega
    have hrow_eq : M.getD si.val (List.replicate certN certOH) = M.getD si.val [] := by
      simp [List.getD_eq_getElem?_getD, hsi]
    rw [hrow_eq]
    have hrow_len : (M.getD si.val []).length = 91 := by
      have hmem : M.getD si.val [] ∈ M := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsi, Option.getD_some]
        exact List.getElem_mem hsi
      exact hr _ hmem
    have hlen_r : (extractShift0Row certOH (M.getD si.val [])).length = 91 :=
      extractShift0Row_len certOH _ hrow_len
    rw [hget0 _ hlen_r, extractShift0Row_getD certOH _ hrow_len j]
    cases h2 : smap0Fin j with
    | none => rfl
    | some sj =>
      dsimp only
      set row := M.getD si.val []
      have hsj : sj.val < row.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsj]
      rfl

private lemma swapVec91Go_map {α β : Type} (f : α → β) :
    ∀ (d r : ℕ) (xs revBlk : List α),
      (swapVec91Go d r xs revBlk).map f = swapVec91Go d r (xs.map f) (revBlk.map f) := by
  intro d r xs revBlk
  induction xs generalizing d r revBlk with
  | nil => rfl
  | cons x xr ih =>
    cases r with
    | zero =>
      simp only [swapVec91Go, List.map_cons, List.map_append]
      congr 1
      simpa using ih (d + 1) d [x]
    | succ r' =>
      simp only [swapVec91Go, List.map_cons]
      simpa using ih d r' (x :: revBlk)

private lemma swapVec91_map {α β : Type} (f : α → β) (xs : List α) :
    (swapVec91 xs).map f = swapVec91 (xs.map f) := by
  simpa [swapVec91] using swapVec91Go_map f 1 1 xs []

private lemma swapVec91_range : swapVec91 (List.range 91) = swap91List := by decide

private lemma swap91List_len : swap91List.length = 91 := by decide

private lemma swap91List_lt_bool :
    (List.finRange 91).all (fun i => swap91List.getD i.val 0 < 91) = true := by
  decide

lemma swapVec91_eq_map {α : Type} (d : α) (xs : List α) (hlen : xs.length = 91) :
    swapVec91 xs = swap91List.map (fun k => xs.getD k d) := by
  have h1 := swapVec91_map (fun k => xs.getD k d) (List.range 91)
  rw [swapVec91_range, ← hlen, list_map_range_getD] at h1
  exact h1.symm

lemma swapVec91_len {α : Type} (d : α) (xs : List α) (hlen : xs.length = 91) :
    (swapVec91 xs).length = 91 := by
  rw [swapVec91_eq_map d xs hlen, List.length_map, swap91List_len]

lemma swapVec91_getD {α : Type} (d : α) (xs : List α) (hlen : xs.length = 91) (i : Fin 91) :
    (swapVec91 xs).getD i.val d = xs.getD (swap91 i).val d := by
  rw [swapVec91_eq_map d xs hlen]
  have hi : i.val < swap91List.length := by rw [swap91List_len]; exact i.isLt
  have hlt : swap91List.getD i.val 0 < 91 :=
    of_decide_eq_true (List.all_eq_true.mp swap91List_lt_bool i (List.mem_finRange i))
  have hsw : (swap91 i).val = swap91List.getD i.val 0 := by
    dsimp only [swap91, swap91Fn]
    exact Nat.mod_eq_of_lt hlt
  rw [hsw]
  simp [List.getD_eq_getElem?_getD, hi]

lemma swapMat91_len (M : List (List ℕ)) (hlen : M.length = 91) :
    (swapMat91 M).length = 91 := by
  unfold swapMat91
  exact swapVec91_len [] (M.map swapVec91) (by rw [List.length_map, hlen])

lemma swapMat91_row_len (M : List (List ℕ)) (hlen : M.length = 91)
    (hr : ∀ r ∈ M, r.length = 91) (i : Fin 91) :
    ((swapMat91 M).getD i.val []).length = 91 := by
  unfold swapMat91
  rw [swapVec91_getD [] (M.map swapVec91) (by rw [List.length_map, hlen]) i]
  have hsi : (swap91 i).val < M.length := by omega
  have hget : (M.map swapVec91).getD (swap91 i).val [] = swapVec91 (M.getD (swap91 i).val []) := by
    simp [List.getD_eq_getElem?_getD, hsi]
  rw [hget]
  have hmem : M.getD (swap91 i).val [] ∈ M := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsi, Option.getD_some]
    exact List.getElem_mem hsi
  exact swapVec91_len 0 _ (hr _ hmem)

lemma swapMat91_getD (M : List (List ℕ)) (hlen : M.length = 91)
    (hr : ∀ r ∈ M, r.length = 91) (i j : Fin 91) :
    ((swapMat91 M).getD i.val []).getD j.val 0 =
      (M.getD (swap91 i).val []).getD (swap91 j).val 0 := by
  unfold swapMat91
  rw [swapVec91_getD [] (M.map swapVec91) (by rw [List.length_map, hlen]) i]
  have hsi : (swap91 i).val < M.length := by omega
  have hget : (M.map swapVec91).getD (swap91 i).val [] = swapVec91 (M.getD (swap91 i).val []) := by
    simp [List.getD_eq_getElem?_getD, hsi]
  rw [hget]
  have hmem : M.getD (swap91 i).val [] ∈ M := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsi, Option.getD_some]
    exact List.getElem_mem hsi
  exact swapVec91_getD 0 _ (hr _ hmem) j

lemma checkHMatRest_spec {k rH rem i₀ : ℕ} {rs : List (List ℕ)}
    (hrH : rH < certOH)
    (h : checkHMatRest k rH rem i₀ rs = true) :
    rs.length = rem ∧
    (∀ r ∈ rs, r.length = 91) ∧
    (∀ d < rem, (rs.getD d []).getD 0 0 =
      if i₀ + d = k + 3 then certOH + rH else certOH) ∧
    (∀ d < rem, ∀ j < 91, (rs.getD d []).getD j 0 < certM63) := by
  induction rem generalizing i₀ rs with
  | zero =>
    cases rs with
    | nil => exact ⟨rfl, by simp, fun d hd => by omega, fun d hd => by omega⟩
    | cons _ _ => simp [checkHMatRest] at h
  | succ rem ih =>
    cases rs with
    | nil => simp [checkHMatRest] at h
    | cons row rs' =>
      cases row with
      | nil => simp [checkHMatRest] at h
      | cons c0 rest =>
        simp only [checkHMatRest] at h
        generalize hexp : (if i₀ == k + 3 then certOH + rH else certOH) = exp0 at h
        split_ifs at h with hc0 hrest
        have hc0' : c0 = if i₀ == k + 3 then certOH + rH else certOH := by
          rw [beq_iff_eq.mp hc0, ← hexp]
        rcases checkAllLtLen_spec hrest with ⟨hrest_len, hrest_lt⟩
        rcases ih h with ⟨ihlen, ihr, ihc0, ihlt⟩
        refine ⟨by simp [ihlen], ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hrs
          · simp [hrest_len]
          · exact ihr r hrs
        · intro d hd
          cases d with
          | zero =>
            simpa [beq_iff_eq] using hc0'
          | succ d' =>
            have h1 := ihc0 d' (by omega)
            have heq : i₀ + 1 + d' = i₀ + (d' + 1) := by omega
            simpa [heq] using h1
        · intro d hd j hj
          cases d with
          | zero =>
            cases j with
            | zero =>
              show c0 < certM63
              rw [hc0']
              split_ifs <;> dsimp [certOH, certM63] at hrH ⊢ <;> omega
            | succ j' => exact hrest_lt j' (by omega)
          | succ d' => exact ihlt d' (by omega) j hj

lemma checkHMat_spec {k rH : ℕ} {Hu : List (List ℕ)}
    (hrH : rH < certOH) (h : checkHMat k rH Hu = true) :
    Hu.length = 91 ∧
    (∀ r ∈ Hu, r.length = 91) ∧
    (∀ j < 91, (Hu.getD 0 []).getD j 0 = certOH) ∧
    (∀ i < 91, (Hu.getD i []).getD 0 0 =
      if i = k + 3 then certOH + rH else certOH) ∧
    (∀ i < 91, ∀ j < 91, (Hu.getD i []).getD j 0 < certM63) := by
  cases Hu with
  | nil => simp [checkHMat] at h
  | cons row0 rs =>
    simp only [checkHMat] at h
    split_ifs at h with h0
    rcases checkAllEqNat_spec h0 with ⟨h0len, h0eq⟩
    rcases checkHMatRest_spec hrH h with ⟨hrlen, hrr, hrc0, hrlt⟩
    refine ⟨by simp [hrlen], ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hrs
      · exact h0len
      · exact hrr r hrs
    · intro j hj; exact h0eq j hj
    · intro i hi
      cases i with
      | zero =>
        have hne : (0 : ℕ) ≠ k + 3 := by omega
        simpa [hne] using h0eq 0 (by decide)
      | succ d =>
        have h1 := hrc0 d (by omega)
        have heq : 1 + d = d + 1 := by omega
        simpa [heq] using h1
    · intro i hi j hj
      cases i with
      | zero =>
        have h1 := h0eq j hj
        change row0.getD j 0 < certM63
        rw [h1]; decide
      | succ d => exact hrlt d (by omega) j hj

lemma checkTwoRowsBoundSum_spec {M n : ℕ} {xs ys : List ℕ} {acc target : ℕ}
    (h : checkTwoRowsBoundSum M n xs ys acc target = true) :
    xs.length = n ∧ ys.length = n ∧
    (∀ j < n, xs.getD j 0 < M ∧ ys.getD j 0 < M) ∧
    acc + ∑ j ∈ Finset.range n, (xs.getD j 0 + ys.getD j 0) = target := by
  induction n generalizing xs ys acc with
  | zero =>
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        simp only [checkTwoRowsBoundSum, beq_iff_eq] at h
        exact ⟨rfl, rfl, fun j hj => by omega, by simpa using h⟩
      | cons _ _ => simp [checkTwoRowsBoundSum] at h
    | cons _ _ => simp [checkTwoRowsBoundSum] at h
  | succ n ih =>
    cases xs with
    | nil => simp [checkTwoRowsBoundSum] at h
    | cons x xr =>
      cases ys with
      | nil => simp [checkTwoRowsBoundSum] at h
      | cons y yr =>
        simp only [checkTwoRowsBoundSum] at h
        split_ifs at h with hx hy
        rcases ih h with ⟨hxl, hyl, hlt, hsum⟩
        refine ⟨by simp [hxl], by simp [hyl], ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact ⟨hx, hy⟩
          | succ k => exact hlt k (by omega)
        · rw [Finset.sum_range_succ']
          have hx0 : (x :: xr).getD 0 0 = x := rfl
          have hy0 : (y :: yr).getD 0 0 = y := rfl
          have hxs : ∀ k, (x :: xr).getD (k + 1) 0 = xr.getD k 0 := fun _ => rfl
          have hys : ∀ k, (y :: yr).getD (k + 1) 0 = yr.getD k 0 := fun _ => rfl
          simp_rw [hx0, hy0, hxs, hys]
          omega

lemma checkErrPAux_spec {k rem i₀ : ℕ} {Epos Eneg : List (List ℕ)} {dP : List ℕ}
    (h : checkErrPAux k rem i₀ Epos Eneg dP = true) :
    Epos.length = rem ∧ Eneg.length = rem ∧ dP.length = rem ∧
    (∀ r ∈ Epos, r.length = 91) ∧ (∀ r ∈ Eneg, r.length = 91) ∧
    (∀ d < rem, ∀ j < 91, (Epos.getD d []).getD j 0 < certM40 ∧ (Eneg.getD d []).getD j 0 < certM40) ∧
    (∀ d < rem, (if i₀ + d = k + 3 then 1 else 0) +
      ∑ j ∈ Finset.range 91, ((Epos.getD d []).getD j 0 + (Eneg.getD d []).getD j 0) = dP.getD d 0) := by
  induction rem generalizing i₀ Epos Eneg dP with
  | zero =>
    cases Epos with
    | nil =>
      cases Eneg with
      | nil =>
        cases dP with
        | nil => exact ⟨rfl, rfl, rfl, by simp, by simp, fun d hd => by omega, fun d hd => by omega⟩
        | cons _ _ => simp [checkErrPAux] at h
      | cons _ _ => simp [checkErrPAux] at h
    | cons _ _ => simp [checkErrPAux] at h
  | succ rem ih =>
    cases Epos with
    | nil => simp [checkErrPAux] at h
    | cons ep epr =>
      cases Eneg with
      | nil => simp [checkErrPAux] at h
      | cons em emr =>
        cases dP with
        | nil => simp [checkErrPAux] at h
        | cons dp dpr =>
          simp only [checkErrPAux] at h
          generalize hextra : (if i₀ == k + 3 then 1 else 0) = extra at h
          split_ifs at h with hrow
          rcases checkTwoRowsBoundSum_spec hrow with ⟨hepl, heml, hlt, hsum⟩
          rw [← hextra] at hsum
          rcases ih h with ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩
          refine ⟨by simp [ih1], by simp [ih2], by simp [ih3], ?_, ?_, ?_, ?_⟩
          · intro r hr; rcases List.mem_cons.mp hr with rfl | h'; exact hepl; exact ih4 r h'
          · intro r hr; rcases List.mem_cons.mp hr with rfl | h'; exact heml; exact ih5 r h'
          · intro d hd j hj
            cases d with
            | zero => exact hlt j hj
            | succ d' => exact ih6 d' (by omega) j hj
          · intro d hd
            cases d with
            | zero => simpa [certN, beq_iff_eq] using hsum
            | succ d' =>
              have h1 := ih7 d' (by omega)
              have heq : i₀ + 1 + d' = i₀ + (d' + 1) := by omega
              simpa [heq] using h1

lemma sumErrColsAux_len (Epos Eneg : List (List ℕ)) (acc : List ℕ)
    (hp : ∀ r ∈ Epos, r.length = acc.length)
    (hm : ∀ r ∈ Eneg, r.length = acc.length) :
    (sumErrColsAux Epos Eneg acc).length = acc.length := by
  induction Epos generalizing Eneg acc with
  | nil => rfl
  | cons ep epr ih =>
    cases Eneg with
    | nil => rfl
    | cons em emr =>
      simp only [sumErrColsAux]
      have hnew : (addTwoRows acc ep em).length = acc.length := by
        rw [addTwoRows_len, hp ep (by simp), hm em (by simp), min_self, min_self]
      rw [ih emr _ (fun r hr => by rw [hnew]; exact hp r (by simp [hr]))
        (fun r hr => by rw [hnew]; exact hm r (by simp [hr])), hnew]

lemma sumErrColsAux_getD (Epos Eneg : List (List ℕ)) (acc : List ℕ)
    (hlen : Epos.length = Eneg.length)
    (hp : ∀ r ∈ Epos, r.length = acc.length)
    (hm : ∀ r ∈ Eneg, r.length = acc.length)
    (j : ℕ) (hj : j < acc.length) :
    (sumErrColsAux Epos Eneg acc).getD j 0 =
      acc.getD j 0 + ∑ i ∈ Finset.range Epos.length,
        ((Epos.getD i []).getD j 0 + (Eneg.getD i []).getD j 0) := by
  induction Epos generalizing Eneg acc with
  | nil => simp [sumErrColsAux]
  | cons ep epr ih =>
    cases Eneg with
    | nil => simp at hlen
    | cons em emr =>
      simp only [sumErrColsAux, List.length_cons, Finset.sum_range_succ']
      have hnew : (addTwoRows acc ep em).length = acc.length := by
        rw [addTwoRows_len, hp ep (by simp), hm em (by simp), min_self, min_self]
      rw [ih emr _ (by simp at hlen; omega)
        (fun r hr => by rw [hnew]; exact hp r (by simp [hr]))
        (fun r hr => by rw [hnew]; exact hm r (by simp [hr])) (by omega)]
      rw [addTwoRows_getD acc ep em j (by rw [hp ep (by simp), hm em (by simp), min_self, min_self]; exact hj)]
      have h0p : (ep :: epr).getD 0 [] = ep := rfl
      have h0m : (em :: emr).getD 0 [] = em := rfl
      have hsp : ∀ i, (ep :: epr).getD (i + 1) [] = epr.getD i [] := fun _ => rfl
      have hsm : ∀ i, (em :: emr).getD (i + 1) [] = emr.getD i [] := fun _ => rfl
      simp_rw [h0p, h0m, hsp, hsm]
      omega

lemma checkCubeErrNorms_spec {k : ℕ} {dP dQ : List ℕ} {Epos Eneg : List (List ℕ)}
    (h : checkCubeErrNorms k dP dQ Epos Eneg = true) :
    Epos.length = 91 ∧ Eneg.length = 91 ∧ dP.length = 91 ∧ dQ.length = 91 ∧
    (∀ r ∈ Epos, r.length = 91) ∧ (∀ r ∈ Eneg, r.length = 91) ∧
    (∀ i < 91, ∀ j < 91, (Epos.getD i []).getD j 0 < certM40 ∧ (Eneg.getD i []).getD j 0 < certM40) ∧
    (∀ i < 91, (if i = k + 3 then 1 else 0) +
      ∑ j ∈ Finset.range 91, ((Epos.getD i []).getD j 0 + (Eneg.getD i []).getD j 0) = dP.getD i 0) ∧
    (∀ j < 91, (if j = 0 then 1 else 0) +
      ∑ i ∈ Finset.range 91, ((Epos.getD i []).getD j 0 + (Eneg.getD i []).getD j 0) = dQ.getD j 0) := by
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨hP, hQ⟩
  rcases checkErrPAux_spec hP with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only [certN] at h1 h2 h3 h6 h7
  have hQeq := eqNatList_eq hQ
  have hinit_len : (1 :: List.replicate 90 0).length = 91 := by simp
  have hQlen : dQ.length = 91 := by
    rw [← hQeq, sumErrColsAux_len Epos Eneg _ (fun r hr => by rw [hinit_len]; exact h4 r hr)
      (fun r hr => by rw [hinit_len]; exact h5 r hr), hinit_len]
  refine ⟨h1, h2, h3, hQlen, h4, h5, h6, fun i hi => by simpa using h7 i hi, ?_⟩
  intro j hj
  rw [← hQeq, sumErrColsAux_getD Epos Eneg _ (by omega)
    (fun r hr => by rw [hinit_len]; exact h4 r hr)
    (fun r hr => by rw [hinit_len]; exact h5 r hr) j (by omega), h1]
  cases j with
  | zero => rfl
  | succ j' =>
    have hrep : (1 :: List.replicate 90 0).getD (j' + 1) 0 = 0 := by
      change (List.replicate 90 0).getD j' 0 = 0
      have hlt : j' < (List.replicate 90 0).length := by rw [List.length_replicate]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_replicate]
    rw [hrep]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]

lemma checkCubeABRows_getD {R : ℕ} {Bcols : List ℕ} {sumBPacked : ℕ}
    {Au Epos Eneg Hu Hsh : List (List ℕ)} {sA : List ℕ}
    (h : checkCubeABRows R Bcols sumBPacked Au sA Epos Eneg Hu Hsh = true) :
    Au.length = sA.length ∧
    (∀ i < Au.length,
      linCombNat (Au.getD i []) Bcols 0 + packW76 (Epos.getD i []) + packW76 (Hu.getD i []) +
        (R * certO * certO) * certOnesW76 =
      packW76 (Hsh.getD i []) + packW76 (Eneg.getD i []) +
        (certO * sA.getD i 0) * certOnesW76 + certO * sumBPacked) := by
  induction Au generalizing sA Epos Eneg Hu Hsh with
  | nil =>
    cases sA <;> cases Epos <;> cases Eneg <;> cases Hu <;> cases Hsh <;>
      first | exact ⟨rfl, fun i hi => by simp at hi⟩ | simp [checkCubeABRows] at h
  | cons a ar ih =>
    cases sA with
    | nil => simp [checkCubeABRows] at h
    | cons sa sar =>
      cases Epos with
      | nil => simp [checkCubeABRows] at h
      | cons ep epr =>
        cases Eneg with
        | nil => simp [checkCubeABRows] at h
        | cons em emr =>
          cases Hu with
          | nil => simp [checkCubeABRows] at h
          | cons hr hrr =>
            cases Hsh with
            | nil => simp [checkCubeABRows] at h
            | cons hs hsr =>
              simp only [checkCubeABRows] at h
              split_ifs at h with hrow
              rcases ih h with ⟨ihl, ihg⟩
              refine ⟨by simp [ihl], ?_⟩
              intro i hi
              cases i with
              | zero => exact beq_iff_eq.mp hrow
              | succ k => exact ihg k (by simp at hi; omega)

lemma cubePosRowsAux_len (R : ℕ) (Acols Bcols : List ℕ)
    (Au Bu : List (List ℕ)) (dP dQ ps : List ℕ) :
    (cubePosRowsAux R Acols Bcols Au Bu dP dQ ps).length =
      min Au.length (min Bu.length (min dP.length (min dQ.length ps.length))) := by
  induction Au generalizing Bu dP dQ ps with
  | nil => simp [cubePosRowsAux]
  | cons a ar ih =>
    cases Bu with
    | nil => simp [cubePosRowsAux]
    | cons b br =>
      cases dP with
      | nil => simp [cubePosRowsAux]
      | cons dp dpr =>
        cases dQ with
        | nil => simp [cubePosRowsAux]
        | cons dq dqr =>
          cases ps with
          | nil => simp [cubePosRowsAux]
          | cons p pr => simp [cubePosRowsAux, ih, Nat.add_min_add_right]

lemma cubePosRowsAux_getD (R : ℕ) (Acols Bcols : List ℕ)
    (Au Bu : List (List ℕ)) (dP dQ ps : List ℕ) (i : ℕ)
    (hi : i < min Au.length (min Bu.length (min dP.length (min dQ.length ps.length)))) :
    (cubePosRowsAux R Acols Bcols Au Bu dP dQ ps).getD i 0 =
      linCombNat (Au.getD i []) Acols 0 + linCombNat (Bu.getD i []) Bcols 0 +
      (2 * R * certO * certO) * certOnesW76 + (dP.getD i 0 + dQ.getD i 0) * ps.getD i 0 := by
  induction Au generalizing Bu dP dQ ps i with
  | nil => simp at hi
  | cons a ar ih =>
    cases Bu with
    | nil => simp at hi
    | cons b br =>
      cases dP with
      | nil => simp at hi
      | cons dp dpr =>
        cases dQ with
        | nil => simp at hi
        | cons dq dqr =>
          cases ps with
          | nil => simp at hi
          | cons p pr =>
            cases i with
            | zero => rfl
            | succ k => exact ih br dpr dqr pr k (by simp at hi ⊢; omega)

lemma cubePosRows_len (R : ℕ) (Acols Bcols : List ℕ)
    (Au Bu : List (List ℕ)) (dP dQ : List ℕ)
    (h1 : Au.length = 91) (h2 : Bu.length = 91) (h3 : dP.length = 91) (h4 : dQ.length = 91) :
    (cubePosRows R Acols Bcols Au Bu dP dQ).length = 91 := by
  unfold cubePosRows
  rw [cubePosRowsAux_len, h1, h2, h3, h4, powW76List_len]
  decide

lemma cubePosRows_getD (R : ℕ) (Acols Bcols : List ℕ)
    (Au Bu : List (List ℕ)) (dP dQ : List ℕ)
    (h1 : Au.length = 91) (h2 : Bu.length = 91) (h3 : dP.length = 91) (h4 : dQ.length = 91)
    (i : ℕ) (hi : i < 91) :
    (cubePosRows R Acols Bcols Au Bu dP dQ).getD i 0 =
      linCombNat (Au.getD i []) Acols 0 + linCombNat (Bu.getD i []) Bcols 0 +
      (2 * R * certO * certO) * certOnesW76 + (dP.getD i 0 + dQ.getD i 0) * certW76 ^ i := by
  unfold cubePosRows
  rw [cubePosRowsAux_getD R Acols Bcols Au Bu dP dQ powW76List i
    (by rw [h1, h2, h3, h4, powW76List_len]; omega), powW76List_getD i hi]

end Optim.BohrRadius
