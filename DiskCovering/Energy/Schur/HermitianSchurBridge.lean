module

public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurNative
meta import DiskCovering.Energy.Schur.HermitianSchur
meta import DiskCovering.Energy.Schur.HermitianSchurNative

@[expose] public section

namespace DiskCovering.Energy.Schur.HermitianSchurBridge
open Geometry.Basic (cross length)

open Exact.HermitianSchur
open DiskCovering.Energy.Schur.HermitianSchurNative

/-- Encode a `Terms n` list into pure-`Init` tuples `(num, den, tag, a, b)`. -/
def encodeAtom {n : Nat} : Atom n → Nat × Nat × Nat
  | .norm a => (0, a.val, 0)
  | .rod a b => (1, a.val, b.val)
  | .cross a b => (2, a.val, b.val)

def encodeTerms {n : Nat} : Terms n → List (Int × Nat × Nat × Nat × Nat)
  | [] => []
  | (q, k) :: rest =>
    let (tag, a, b) := encodeAtom k
    (q.num, q.den, tag, a, b) :: encodeTerms rest

def Shape (n : Nat) (t : Array (Array Int)) : Prop :=
  t.size = n ∧ ∀ i, (hi : i < t.size) → t[i].size = n

private theorem shape_getD_row {n : Nat} {t : Array (Array Int)} (hs : Shape n t)
    {i : Nat} (hi : i < n) : (t.getD i #[]).size = n := by
  have hi' : i < t.size := hs.1.symm ▸ hi
  simpa [Array.getD, hi'] using hs.2 i hi'

private theorem getD_set_eq {α : Type*} [Inhabited α] (a : Array α) (i : Nat) (v d : α)
    (hi : i < a.size) : (a.set! i v).getD i d = v := by
  simp [Array.set!, Array.setIfInBounds, hi, Array.getD]

private theorem getD_set_ne {α : Type*} [Inhabited α] (a : Array α) (i j : Nat) (v d : α)
    (hne : j ≠ i) : (a.set! i v).getD j d = a.getD j d := by
  by_cases hi : i < a.size
  · simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
    by_cases hj : j < a.size
    · simp [Array.getD, hj, Array.getElem_set_ne _ _ hne.symm]
    · simp [Array.getD, hj]
  · simp [Array.set!, Array.setIfInBounds, hi]

private theorem size_set! {α : Type*} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  by_cases hi : i < a.size <;> simp [Array.set!, Array.setIfInBounds, hi]

private theorem shape_replicate (n : Nat) :
    Shape n (Array.replicate n (Array.replicate n (0 : Int))) := by
  refine ⟨by simp, fun i hi => by simp⟩

/-! ### Part 1: `collectActive` specification -/

private theorem collectActive_spec (rowAk rowBk : Array Int) (n pos : Nat) (acc : Array Nat) :
    (HermitianSchurNative.collectActive rowAk rowBk n pos acc).toList =
      acc.toList ++ ((List.range' pos (n - pos)).filter fun j =>
        rowAk.getD j 0 != 0 || rowBk.getD j 0 != 0) := by
  unfold HermitianSchurNative.collectActive
  split
  · next hlt =>
    have hsub : n - pos = (n - (pos + 1)) + 1 := by omega
    rw [hsub, List.range'_succ]
    dsimp only
    rw [collectActive_spec rowAk rowBk n (pos + 1)]
    by_cases hcond : (rowAk.getD pos 0 != 0 || rowBk.getD pos 0 != 0) = true
    · simp only [hcond, ↓reduceIte, List.filter_cons_of_pos, Array.toList_push, List.append_assoc,
        List.singleton_append]
    · have hfalse : (rowAk.getD pos 0 != 0 || rowBk.getD pos 0 != 0) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons_of_neg (by rw [hfalse]; decide)]
  · next hge =>
    have hsub : n - pos = 0 := by omega
    simp [hsub]
termination_by n - pos

private theorem filter_range'_eq_finRange {n k : Nat} (hk : k < n) (A B : HMat n)
    (rowAk rowBk : Array Int)
    (hA : ∀ j : Fin n, k < j.val → rowAk.getD j.val 0 = A ⟨k, hk⟩ j)
    (hB : ∀ j : Fin n, k < j.val → rowBk.getD j.val 0 = B ⟨k, hk⟩ j) :
    ((List.range' (k + 1) (n - (k + 1))).filter fun j =>
        rowAk.getD j 0 != 0 || rowBk.getD j 0 != 0) =
      ((List.finRange n).filter (hActive A B ⟨k, hk⟩)).map Fin.val := by
  let p : Nat → Bool := fun x => decide (k < x) && (rowAk.getD x 0 != 0 || rowBk.getD x 0 != 0)
  have h1 : (List.finRange n).map Fin.val = List.range' 0 n := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  have h2 : List.range' 0 n = List.range' 0 (k + 1) ++ List.range' (k + 1) (n - (k + 1)) := by
    have hadd : (k + 1) + (n - (k + 1)) = n := by omega
    have h := List.range'_append (s := 0) (m := k + 1) (n := n - (k + 1)) (step := 1)
    simpa [hadd] using h.symm
  have hmap : ((List.finRange n).filter (hActive A B ⟨k, hk⟩)).map Fin.val =
      ((List.finRange n).filter (fun j : Fin n => p j.val)).map Fin.val := by
    congr 1
    apply List.filter_congr
    intro j _
    unfold hActive
    dsimp only [p]
    by_cases hkj : k < j.val
    · simp [hkj, hA j hkj, hB j hkj]
    · simp [hkj]
  have hfm : ∀ (l : List (Fin n)), (l.filter (fun j => p j.val)).map Fin.val = (l.map Fin.val).filter p := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : p x.val = true
      · simp [hx, ih]
      · have hxf : p x.val = false := Bool.eq_false_iff.mpr hx
        simp [hxf, ih]
  rw [hmap, hfm, h1, h2, List.filter_append]
  have hleft : (List.range' 0 (k + 1)).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_range'] at hx
    have : ¬ (k < x) := by omega
    simp [p, this]
  rw [hleft, List.nil_append]
  apply List.filter_congr
  intro x hx
  simp only [List.mem_range'] at hx
  have : k < x := by omega
  simp [p, this]

private theorem collectActive_toList_eq {n k : Nat} (hk : k < n) (A B : HMat n)
    (rowAk rowBk : Array Int)
    (hA : ∀ j : Fin n, k < j.val → rowAk.getD j.val 0 = A ⟨k, hk⟩ j)
    (hB : ∀ j : Fin n, k < j.val → rowBk.getD j.val 0 = B ⟨k, hk⟩ j) :
    (HermitianSchurNative.collectActive rowAk rowBk n (k + 1) #[]).toList =
      ((List.finRange n).filter (hActive A B ⟨k, hk⟩)).map Fin.val := by
  rw [collectActive_spec]
  simp only [List.nil_append]
  exact filter_range'_eq_finRange hk A B rowAk rowBk hA hB

private theorem range'_pairwise_lt (s len : Nat) : (List.range' s len).Pairwise (· < ·) := by
  induction len generalizing s with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ]
    refine List.pairwise_cons.mpr ⟨?_, ih (s + 1)⟩
    intro y hy
    simp only [List.mem_range'] at hy
    omega

private theorem collectActive_strictly_increasing (rowAk rowBk : Array Int) (n k : Nat) :
    let act := HermitianSchurNative.collectActive rowAk rowBk n (k + 1) #[]
    ∀ u v, (hu : u < act.size) → (hv : v < act.size) → u < v → act[u] < act[v] := by
  intro act
  have hpw : act.toList.Pairwise (· < ·) := by
    rw [collectActive_spec]
    simp only [List.nil_append]
    exact (range'_pairwise_lt (k + 1) (n - (k + 1))).filter _
  intro u v hu hv huv
  exact List.pairwise_iff_getElem.mp hpw u v hu hv huv

private theorem collectActive_bounds (rowAk rowBk : Array Int) (n k : Nat) :
    let act := HermitianSchurNative.collectActive rowAk rowBk n (k + 1) #[]
    ∀ u, (hu : u < act.size) → k < act[u] ∧ act[u] < n := by
  intro act u hu
  have hmem : act[u] ∈ act.toList := Array.getElem_mem_toList hu
  rw [collectActive_spec] at hmem
  simp only [List.nil_append, List.mem_filter, List.mem_range'] at hmem
  omega

private theorem collectActive_mem_iff {n k : Nat} (hk : k < n) (A B : HMat n)
    (rowAk rowBk : Array Int)
    (hA : ∀ j : Fin n, k < j.val → rowAk.getD j.val 0 = A ⟨k, hk⟩ j)
    (hB : ∀ j : Fin n, k < j.val → rowBk.getD j.val 0 = B ⟨k, hk⟩ j)
    (j : Fin n) :
    j.val ∈ (HermitianSchurNative.collectActive rowAk rowBk n (k + 1) #[]).toList ↔
      hActive A B ⟨k, hk⟩ j = true := by
  rw [collectActive_toList_eq hk A B rowAk rowBk hA hB]
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨j', hj', heq⟩
    have : j' = j := Fin.ext heq
    subst this
    exact (List.mem_filter.mp hj').2
  · intro ha
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, ha⟩, rfl⟩

/-! ### Part 2: `updateRowOffDiag` and `updateActiveRows` specifications -/

private theorem updateRowOffDiag_size (rowAk rowBk : Array Int) (active : Array Nat)
    (aki bki p : Int) (v : Nat) (rowAi rowBi : Array Int) :
    (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p v rowAi rowBi).1.size = rowAi.size ∧
    (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p v rowAi rowBi).2.size = rowBi.size := by
  unfold HermitianSchurNative.updateRowOffDiag
  split
  · next hv =>
    dsimp only
    have ih := updateRowOffDiag_size rowAk rowBk active aki bki p (v + 1)
      (rowAi.set! active[v] (rowAi.getD active[v] 0 - (aki * rowAk.getD active[v] 0 + bki * rowBk.getD active[v] 0) / p))
      (rowBi.set! active[v] (rowBi.getD active[v] 0 - (aki * rowBk.getD active[v] 0 - bki * rowAk.getD active[v] 0) / p))
    simpa [size_set!] using ih
  · exact ⟨rfl, rfl⟩
termination_by active.size - v

private theorem updateRowOffDiag_preserves (rowAk rowBk : Array Int) (active : Array Nat)
    (aki bki p : Int) (v : Nat) (rowAi rowBi : Array Int) (j : Nat)
    (hno : ∀ w, (hw : w < active.size) → v ≤ w → active[w] ≠ j) :
    (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p v rowAi rowBi).1.getD j 0 = rowAi.getD j 0 ∧
    (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p v rowAi rowBi).2.getD j 0 = rowBi.getD j 0 := by
  unfold HermitianSchurNative.updateRowOffDiag
  split
  · next hv =>
    dsimp only
    have hne : j ≠ active[v] := (hno v hv (Nat.le_refl _)).symm
    have ih := updateRowOffDiag_preserves rowAk rowBk active aki bki p (v + 1)
      (rowAi.set! active[v] (rowAi.getD active[v] 0 - (aki * rowAk.getD active[v] 0 + bki * rowBk.getD active[v] 0) / p))
      (rowBi.set! active[v] (rowBi.getD active[v] 0 - (aki * rowBk.getD active[v] 0 - bki * rowAk.getD active[v] 0) / p))
      j (fun w hw hle => hno w hw (by omega))
    rw [ih.1, ih.2, getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
termination_by active.size - v

private theorem updateRowOffDiag_spec (rowAk rowBk : Array Int) (active : Array Nat)
    (hinc : ∀ u v, (hu : u < active.size) → (hv : v < active.size) → u < v → active[u] < active[v])
    (aki bki p : Int) (v : Nat) (rowAi rowBi : Array Int)
    (hbound : ∀ u, (hu : u < active.size) → active[u] < rowAi.size ∧ active[u] < rowBi.size)
    (j : Nat) (hex : ∃ w, ∃ hw : w < active.size, v ≤ w ∧ active[w] = j) :
    (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p v rowAi rowBi).1.getD j 0 =
      rowAi.getD j 0 - (aki * rowAk.getD j 0 + bki * rowBk.getD j 0) / p ∧
    (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p v rowAi rowBi).2.getD j 0 =
      rowBi.getD j 0 - (aki * rowBk.getD j 0 - bki * rowAk.getD j 0) / p := by
  unfold HermitianSchurNative.updateRowOffDiag
  split
  · next hv =>
    dsimp only
    let rA' := rowAi.set! active[v] (rowAi.getD active[v] 0 - (aki * rowAk.getD active[v] 0 + bki * rowBk.getD active[v] 0) / p)
    let rB' := rowBi.set! active[v] (rowBi.getD active[v] 0 - (aki * rowBk.getD active[v] 0 - bki * rowAk.getD active[v] 0) / p)
    have hbn' : ∀ u, (hu : u < active.size) → active[u] < rA'.size ∧ active[u] < rB'.size := by
      intro u hu; simpa [rA', rB', size_set!] using hbound u hu
    rcases hex with ⟨w, hw, hvw, hactw⟩
    by_cases hveq : v = w
    · subst hveq
      subst hactw
      have hno : ∀ w', (hw' : w' < active.size) → v + 1 ≤ w' → active[w'] ≠ active[v] := by
        intro w' hw' hle
        have hlt := hinc v w' hv hw' (by omega)
        omega
      have hp := updateRowOffDiag_preserves rowAk rowBk active aki bki p (v + 1) rA' rB' active[v] hno
      rw [hp.1, hp.2, getD_set_eq _ _ _ _ (hbound v hv).1, getD_set_eq _ _ _ _ (hbound v hv).2]
      exact ⟨rfl, rfl⟩
    · have hne : j ≠ active[v] := by
        have hlt := hinc v w hv hw (by omega)
        omega
      have ih := updateRowOffDiag_spec rowAk rowBk active hinc aki bki p (v + 1) rA' rB' hbn' j
        ⟨w, hw, by omega, hactw⟩
      rw [ih.1, ih.2, getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne]
      exact ⟨rfl, rfl⟩
  · next hge =>
    rcases hex with ⟨w, hw, hvw, _⟩
    omega
termination_by active.size - v

private theorem shape_clear_then_set {n : Nat} (t : Array (Array Int)) (idx : Nat) (r : Array Int)
    (ht : Shape n t) (hr : r.size = n) : Shape n ((t.set! idx #[]).set! idx r) := by
  refine ⟨by rw [size_set!, size_set!, ht.1], fun j hj => ?_⟩
  by_cases hidx : idx < t.size
  · simp only [Array.set!, Array.setIfInBounds, hidx, Array.size_set, ↓reduceDIte] at hj ⊢
    by_cases hji : j = idx
    · subst hji; simpa using hr
    · rw [Array.getElem_set_ne _ _ (Ne.symm hji), Array.getElem_set_ne _ _ (Ne.symm hji)]
      · exact ht.2 j (by simpa using hj)
      · simpa using hj
  · simp only [Array.set!, Array.setIfInBounds, hidx, ↓reduceDIte] at hj ⊢
    exact ht.2 j hj

private theorem updateActiveRows_shape {n : Nat} (rowAk rowBk : Array Int) (active : Array Nat)
    (hbound : ∀ u, (hu : u < active.size) → active[u] < n)
    (p diagPen : Int) (u : Nat) (A B : Array (Array Int))
    (hA : Shape n A) (hB : Shape n B) :
    Shape n (HermitianSchurNative.updateActiveRows rowAk rowBk active p diagPen u A B).1 ∧
    Shape n (HermitianSchurNative.updateActiveRows rowAk rowBk active p diagPen u A B).2 := by
  unfold HermitianSchurNative.updateActiveRows
  split
  · next hu =>
    dsimp only
    have hi : active[u] < n := hbound u hu
    have hrowA : (A.getD active[u] #[]).size = n := shape_getD_row hA hi
    have hrowB : (B.getD active[u] #[]).size = n := shape_getD_row hB hi
    let i := active[u]
    let aki := rowAk.getD i 0
    let bki := rowBk.getD i 0
    let rA0 := (A.getD i #[]).set! i ((A.getD i #[]).getD i 0 - (aki * aki + bki * bki + p - 1) / p - diagPen)
    let rB0 := (B.getD i #[]).set! i 0
    have hsz := updateRowOffDiag_size rowAk rowBk active aki bki p (u + 1) rA0 rB0
    have hA' : Shape n ((A.set! i #[]).set! i (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p (u + 1) rA0 rB0).1) :=
      shape_clear_then_set A i _ hA (by rw [hsz.1, size_set!, hrowA])
    have hB' : Shape n ((B.set! i #[]).set! i (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p (u + 1) rA0 rB0).2) :=
      shape_clear_then_set B i _ hB (by rw [hsz.2, size_set!, hrowB])
    exact updateActiveRows_shape rowAk rowBk active hbound p diagPen (u + 1) _ _ hA' hB'
  · exact ⟨hA, hB⟩
termination_by active.size - u

private theorem updateActiveRows_preserves_row (rowAk rowBk : Array Int) (active : Array Nat)
    (p diagPen : Int) (u : Nat) (A B : Array (Array Int)) (i : Nat)
    (hno : ∀ w, (hw : w < active.size) → u ≤ w → active[w] ≠ i) :
    (HermitianSchurNative.updateActiveRows rowAk rowBk active p diagPen u A B).1.getD i #[] = A.getD i #[] ∧
    (HermitianSchurNative.updateActiveRows rowAk rowBk active p diagPen u A B).2.getD i #[] = B.getD i #[] := by
  unfold HermitianSchurNative.updateActiveRows
  split
  · next hu =>
    dsimp only
    have hne : i ≠ active[u] := (hno u hu (Nat.le_refl _)).symm
    let iu := active[u]
    let akiu := rowAk.getD iu 0
    let bkiu := rowBk.getD iu 0
    let rA0 := (A.getD iu #[]).set! iu ((A.getD iu #[]).getD iu 0 - (akiu * akiu + bkiu * bkiu + p - 1) / p - diagPen)
    let rB0 := (B.getD iu #[]).set! iu 0
    let upd := HermitianSchurNative.updateRowOffDiag rowAk rowBk active akiu bkiu p (u + 1) rA0 rB0
    have ih := updateActiveRows_preserves_row rowAk rowBk active p diagPen (u + 1)
      ((A.set! iu #[]).set! iu upd.1) ((B.set! iu #[]).set! iu upd.2) i
      (fun w hw hle => hno w hw (by omega))
    rw [ih.1, ih.2, getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne,
      getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
termination_by active.size - u

private theorem updateActiveRows_row_spec {n : Nat} (rowAk rowBk : Array Int) (active : Array Nat)
    (hinc : ∀ u v, (hu : u < active.size) → (hv : v < active.size) → u < v → active[u] < active[v])
    (hbound : ∀ u, (hu : u < active.size) → active[u] < n)
    (p diagPen : Int) (u : Nat) (A B : Array (Array Int))
    (hA : Shape n A) (hB : Shape n B)
    (w : Nat) (hw : w < active.size) (huw : u ≤ w) :
    let i := active[w]
    let aki := rowAk.getD i 0
    let bki := rowBk.getD i 0
    let rowAi := (A.getD i #[]).set! i ((A.getD i #[]).getD i 0 - (aki * aki + bki * bki + p - 1) / p - diagPen)
    let rowBi := (B.getD i #[]).set! i 0
    (HermitianSchurNative.updateActiveRows rowAk rowBk active p diagPen u A B).1.getD i #[] =
      (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p (w + 1) rowAi rowBi).1 ∧
    (HermitianSchurNative.updateActiveRows rowAk rowBk active p diagPen u A B).2.getD i #[] =
      (HermitianSchurNative.updateRowOffDiag rowAk rowBk active aki bki p (w + 1) rowAi rowBi).2 := by
  unfold HermitianSchurNative.updateActiveRows
  split
  · next hu =>
    dsimp only
    by_cases hweq : u = w
    · subst hweq
      have hno : ∀ w', (hw' : w' < active.size) → u + 1 ≤ w' → active[w'] ≠ active[u] := by
        intro w' hw' hle
        have hlt := hinc u w' hu hw' (by omega)
        omega
      let iu := active[u]
      let akiu := rowAk.getD iu 0
      let bkiu := rowBk.getD iu 0
      let rA0 := (A.getD iu #[]).set! iu ((A.getD iu #[]).getD iu 0 - (akiu * akiu + bkiu * bkiu + p - 1) / p - diagPen)
      let rB0 := (B.getD iu #[]).set! iu 0
      let upd := HermitianSchurNative.updateRowOffDiag rowAk rowBk active akiu bkiu p (u + 1) rA0 rB0
      have hp := updateActiveRows_preserves_row rowAk rowBk active p diagPen (u + 1)
        ((A.set! iu #[]).set! iu upd.1) ((B.set! iu #[]).set! iu upd.2) active[u] hno
      have hiA : active[u] < (A.set! active[u] #[]).size := by rw [size_set!, hA.1]; exact hbound u hu
      have hiB : active[u] < (B.set! active[u] #[]).size := by rw [size_set!, hB.1]; exact hbound u hu
      rw [hp.1, hp.2, getD_set_eq _ _ _ _ hiA, getD_set_eq _ _ _ _ hiB]
      exact ⟨rfl, rfl⟩
    · have hne : active[w] ≠ active[u] := by
        have hlt := hinc u w hu hw (by omega)
        omega
      have hi : active[u] < n := hbound u hu
      have hrowA : (A.getD active[u] #[]).size = n := shape_getD_row hA hi
      have hrowB : (B.getD active[u] #[]).size = n := shape_getD_row hB hi
      let iu := active[u]
      let akiu := rowAk.getD iu 0
      let bkiu := rowBk.getD iu 0
      let rA0 := (A.getD iu #[]).set! iu ((A.getD iu #[]).getD iu 0 - (akiu * akiu + bkiu * bkiu + p - 1) / p - diagPen)
      let rB0 := (B.getD iu #[]).set! iu 0
      have hsz := updateRowOffDiag_size rowAk rowBk active akiu bkiu p (u + 1) rA0 rB0
      have hA' : Shape n ((A.set! iu #[]).set! iu (HermitianSchurNative.updateRowOffDiag rowAk rowBk active akiu bkiu p (u + 1) rA0 rB0).1) :=
        shape_clear_then_set A iu _ hA (by rw [hsz.1, size_set!, hrowA])
      have hB' : Shape n ((B.set! iu #[]).set! iu (HermitianSchurNative.updateRowOffDiag rowAk rowBk active akiu bkiu p (u + 1) rA0 rB0).2) :=
        shape_clear_then_set B iu _ hB (by rw [hsz.2, size_set!, hrowB])
      have ih := updateActiveRows_row_spec rowAk rowBk active hinc hbound p diagPen (u + 1) _ _ hA' hB' w hw (by omega)
      have hgetA : ((A.set! iu #[]).set! iu (HermitianSchurNative.updateRowOffDiag rowAk rowBk active akiu bkiu p (u + 1) rA0 rB0).1).getD active[w] #[] =
          A.getD active[w] #[] := by
        rw [getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne]
      have hgetB : ((B.set! iu #[]).set! iu (HermitianSchurNative.updateRowOffDiag rowAk rowBk active akiu bkiu p (u + 1) rA0 rB0).2).getD active[w] #[] =
          B.getD active[w] #[] := by
        rw [getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne]
      simpa only [hgetA, hgetB] using ih
  · next hge => omega
termination_by active.size - u

/-! ### Part 3: Main `runSchur` equivalence theorem -/

def UpperAgrees (n k : Nat) (A B : Array (Array Int)) (st : HTable × HTable) : Prop :=
  ∀ i j : Fin n, k ≤ i.val → i.val ≤ j.val →
    (A.getD i.val #[]).getD j.val 0 = hView st.1 i j ∧
    (B.getD i.val #[]).getD j.val 0 = hView st.2 i j

def ZeroDiagB (n k : Nat) (st : HTable × HTable) : Prop :=
  ∀ i : Fin n, k ≤ i.val → hView st.2 i i = 0

theorem runSchur_eq (n k : Nat) (A B : Array (Array Int)) (st : HTable × HTable)
    (hA : Shape n A) (hB : Shape n B)
    (hag : UpperAgrees n k A B st) (hzb : ZeroDiagB n k st) :
    HermitianSchurNative.runSchur n k A B = Exact.HermitianSchur.runSchur (n := n) k st := by
  unfold HermitianSchurNative.runSchur Exact.HermitianSchur.runSchur
  split
  · next hk =>
    let kf : Fin n := ⟨k, hk⟩
    let rowAk := A.getD k #[]
    let rowBk := B.getD k #[]
    have hdiag := hag kf kf (Nat.le_refl k) (Nat.le_refl k)
    have hp_eq : rowAk.getD k 0 = hView st.1 ⟨k, hk⟩ ⟨k, hk⟩ := hdiag.1
    have hrowA : ∀ j : Fin n, k < j.val → rowAk.getD j.val 0 = hView st.1 kf j :=
      fun j hkj => (hag kf j (Nat.le_refl k) (Nat.le_of_lt hkj)).1
    have hrowB : ∀ j : Fin n, k < j.val → rowBk.getD j.val 0 = hView st.2 kf j :=
      fun j hkj => (hag kf j (Nat.le_refl k) (Nat.le_of_lt hkj)).2
    have hact_list := collectActive_toList_eq hk (hView st.1) (hView st.2) rowAk rowBk hrowA hrowB
    have hact_size : (HermitianSchurNative.collectActive rowAk rowBk n (k + 1) #[]).size =
        hActiveCount (hView st.1) (hView st.2) kf := by
      unfold hActiveCount
      have := congrArg List.length hact_list
      simpa using this
    dsimp only
    rw [hp_eq]
    by_cases hp0 : (hView st.1 ⟨k, hk⟩ ⟨k, hk⟩ == 0) = true
    · simp only [hp0, ↓reduceIte]
      have hzero_iff : ((HermitianSchurNative.collectActive rowAk rowBk n (k + 1) #[]).size == 0) =
          (List.finRange n).all (fun j =>
            if k < j.val then hView st.1 kf j == 0 && hView st.2 kf j == 0 else true) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, hact_size, hActiveCount, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.all_eq_true]
        constructor
        · intro h j hj
          have hna := h j hj
          unfold hActive at hna
          by_cases hkj : k < j.val
          · simp only [hkj, ↓reduceIte]
            have hkj' : decide (k < j.val) = true := decide_eq_true hkj
            rw [hkj', Bool.true_and] at hna
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hna
            simp [hna.1, hna.2]
          · simp [hkj]
        · intro h j hj
          have hall := h j hj
          unfold hActive
          by_cases hkj : k < j.val
          · simp only [hkj, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hall
            simp [hall.1, hall.2]
          · simp [kf, hkj]
      rw [hzero_iff]
      split
      · exact runSchur_eq n (k + 1) A B st hA hB
          (fun i j hi hij => hag i j (by omega) hij)
          (fun i hi => hzb i (by omega))
      · rfl
    · have hp0f : (hView st.1 ⟨k, hk⟩ ⟨k, hk⟩ == 0) = false := Bool.eq_false_iff.mpr hp0
      simp only [hp0f, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < hView st.1 ⟨k, hk⟩ ⟨k, hk⟩
      · simp only [hpos, ↓reduceIte]
        let act := HermitianSchurNative.collectActive rowAk rowBk n (k + 1) #[]
        have hinc := collectActive_strictly_increasing rowAk rowBk n k
        have hbd := collectActive_bounds rowAk rowBk n k
        have hbd_n : ∀ u, (hu : u < act.size) → act[u] < n := fun u hu => (hbd u hu).2
        have hmem_iff := collectActive_mem_iff hk (hView st.1) (hView st.2) rowAk rowBk hrowA hrowB
        have hnewZ : ZeroDiagB n (k + 1)
            (hOfMatrix (elimA (hView st.1) (hView st.2) kf (hView st.1 kf kf) (hActiveCount (hView st.1) (hView st.2) kf)),
             hOfMatrix (elimB (hView st.1) (hView st.2) kf (hView st.1 kf kf))) := by
          intro i _
          simp [hView, hOfMatrix, Array.getD, i.isLt, elimB]
        by_cases hcnt0 : (act.size == 0) = true
        · have hcnt0' : ((HermitianSchurNative.collectActive (A.getD k #[]) (B.getD k #[]) n (k + 1) #[]).size == 0) = true := hcnt0
          simp only [hcnt0', ↓reduceIte]
          have hnoact : ∀ j : Fin n, hActive (hView st.1) (hView st.2) kf j = false := by
            intro j
            apply Bool.eq_false_iff.mpr
            intro ha
            have hm := (hmem_iff j).mpr ha
            have hnil : act.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using beq_iff_eq.mp hcnt0)
            rw [hnil] at hm
            simp at hm
          apply runSchur_eq n (k + 1) A B _ hA hB _ hnewZ
          intro i j hi hij
          have hgt_ij : ¬ (i.val ≤ kf.val ∨ j.val ≤ kf.val) := by dsimp [kf]; omega
          have hpair := hag i j (by omega) hij
          have hviewA : hView (hOfMatrix (elimA (hView st.1) (hView st.2) kf (hView st.1 kf kf)
              (hActiveCount (hView st.1) (hView st.2) kf))) i j =
              elimA (hView st.1) (hView st.2) kf (hView st.1 kf kf)
                (hActiveCount (hView st.1) (hView st.2) kf) i j := by
            simp [hView, hOfMatrix, Array.getD, i.isLt, j.isLt]
          have hviewB : hView (hOfMatrix (elimB (hView st.1) (hView st.2) kf (hView st.1 kf kf))) i j =
              elimB (hView st.1) (hView st.2) kf (hView st.1 kf kf) i j := by
            simp [hView, hOfMatrix, Array.getD, i.isLt, j.isLt]
          rw [hviewA, hviewB, elimA, elimB]
          by_cases heq : i = j
          · subst heq
            simp only [hgt_ij, ↓reduceIte, hnoact i, Bool.false_eq_true, hpair.1, hpair.2,
              hzb i (by omega), and_self]
          · simp only [hgt_ij, heq, ↓reduceIte, hnoact i, Bool.false_and, Bool.false_eq_true,
              hpair.1, hpair.2, and_self]
        · have hcnt0f : ((HermitianSchurNative.collectActive (A.getD k #[]) (B.getD k #[]) n (k + 1) #[]).size == 0) = false :=
            Bool.eq_false_iff.mpr hcnt0
          simp only [hcnt0f, Bool.false_eq_true, ↓reduceIte]
          let res := HermitianSchurNative.updateActiveRows rowAk rowBk act (hView st.1 kf kf) (2 * Int.ofNat (act.size - 1)) 0 A B
          have hsh := updateActiveRows_shape rowAk rowBk act hbd_n (hView st.1 kf kf)
            (2 * Int.ofNat (act.size - 1)) 0 A B hA hB
          apply runSchur_eq n (k + 1) res.1 res.2 _ hsh.1 hsh.2 _ hnewZ
          intro i j hi hij
          have hgt_ij : ¬ (i.val ≤ kf.val ∨ j.val ≤ kf.val) := by dsimp [kf]; omega
          have hpair := hag i j (by omega) hij
          have hviewA : hView (hOfMatrix (elimA (hView st.1) (hView st.2) kf (hView st.1 kf kf)
              (hActiveCount (hView st.1) (hView st.2) kf))) i j =
              elimA (hView st.1) (hView st.2) kf (hView st.1 kf kf)
                (hActiveCount (hView st.1) (hView st.2) kf) i j := by
            simp [hView, hOfMatrix, Array.getD, i.isLt, j.isLt]
          have hviewB : hView (hOfMatrix (elimB (hView st.1) (hView st.2) kf (hView st.1 kf kf))) i j =
              elimB (hView st.1) (hView st.2) kf (hView st.1 kf kf) i j := by
            simp [hView, hOfMatrix, Array.getD, i.isLt, j.isLt]
          rw [hviewA, hviewB, elimA, elimB]
          by_cases hai : hActive (hView st.1) (hView st.2) kf i = true
          · have hmi : i.val ∈ act.toList := (hmem_iff i).mpr hai
            obtain ⟨wi, hwi, hacti⟩ := List.getElem_of_mem hmi
            have hwi' : wi < act.size := by simpa using hwi
            have hacti' : act[wi] = i.val := by simpa using hacti
            have hrowSpec := updateActiveRows_row_spec rowAk rowBk act hinc hbd_n
              (hView st.1 kf kf) (2 * Int.ofNat (act.size - 1)) 0 A B hA hB wi hwi' (Nat.zero_le _)
            dsimp only at hrowSpec
            rw [hacti'] at hrowSpec
            let aki := rowAk.getD i.val 0
            let bki := rowBk.getD i.val 0
            let rA0 := (A.getD i.val #[]).set! i.val
              ((A.getD i.val #[]).getD i.val 0 - (aki * aki + bki * bki + hView st.1 kf kf - 1) / hView st.1 kf kf -
                2 * Int.ofNat (act.size - 1))
            let rB0 := (B.getD i.val #[]).set! i.val 0
            have hrowAsz : rA0.size = n := by rw [size_set!, shape_getD_row hA i.isLt]
            have hrowBsz : rB0.size = n := by rw [size_set!, shape_getD_row hB i.isLt]
            have hbn_row : ∀ u, (hu : u < act.size) → act[u] < rA0.size ∧ act[u] < rB0.size := fun u hu => by
              rw [hrowAsz, hrowBsz]; exact ⟨hbd_n u hu, hbd_n u hu⟩
            by_cases heq : i = j
            · subst heq
              have hno_later : ∀ w', (hw' : w' < act.size) → wi + 1 ≤ w' → act[w'] ≠ i.val := by
                intro w' hw' hle
                have hlt : act[wi] < act[w'] := hinc wi w' hwi' hw' (by omega)
                rw [hacti'] at hlt; omega
              have hpr := updateRowOffDiag_preserves rowAk rowBk act aki bki (hView st.1 kf kf)
                (wi + 1) rA0 rB0 i.val hno_later
              rw [hrowSpec.1, hrowSpec.2, hpr.1, hpr.2]
              have hiA' : i.val < (A.getD i.val #[]).size := (shape_getD_row hA i.isLt).symm ▸ i.isLt
              have hiB' : i.val < (B.getD i.val #[]).size := (shape_getD_row hB i.isLt).symm ▸ i.isLt
              dsimp only [rA0, rB0]
              rw [getD_set_eq _ _ _ _ hiA', getD_set_eq _ _ _ _ hiB']
              have haki : aki = hView st.1 kf i := hrowA i (by omega)
              have hbki : bki = hView st.2 kf i := hrowB i (by omega)
              simp only [hgt_ij, ↓reduceIte, hai, hpair.1, haki, hbki, act, hact_size, and_self]
            · have hlt_ij : i.val < j.val := Nat.lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
              by_cases haj : hActive (hView st.1) (hView st.2) kf j = true
              · have hmj : j.val ∈ act.toList := (hmem_iff j).mpr haj
                obtain ⟨wj, hwj, hactj⟩ := List.getElem_of_mem hmj
                have hwj' : wj < act.size := by simpa using hwj
                have hactj' : act[wj] = j.val := by simpa using hactj
                have hwi_lt_wj : wi < wj := by
                  by_contra hle
                  have hge : wj ≤ wi := by omega
                  by_cases heqw : wj = wi
                  · subst heqw; omega
                  · have hlt : act[wj] < act[wi] := hinc wj wi hwj' hwi' (by omega)
                    rw [hacti', hactj'] at hlt; omega
                have hupd := updateRowOffDiag_spec rowAk rowBk act hinc aki bki (hView st.1 kf kf)
                  (wi + 1) rA0 rB0 hbn_row j.val ⟨wj, hwj', by omega, hactj'⟩
                have hne_ij : j.val ≠ i.val := by omega
                rw [hrowSpec.1, hrowSpec.2, hupd.1, hupd.2]
                dsimp only [rA0, rB0]
                rw [getD_set_ne _ _ _ _ _ hne_ij, getD_set_ne _ _ _ _ _ hne_ij]
                have haki : aki = hView st.1 kf i := hrowA i (by omega)
                have hbki : bki = hView st.2 kf i := hrowB i (by omega)
                have hakj := hrowA j (by omega)
                have hbkj := hrowB j (by omega)
                simp only [hgt_ij, heq, hlt_ij, ↓reduceIte, hai, haj, Bool.and_self,
                  hpair.1, hpair.2, haki, hbki, hakj, hbkj, and_self]
              · have hajf : hActive (hView st.1) (hView st.2) kf j = false := Bool.eq_false_iff.mpr haj
                have hno_j : ∀ w', (hw' : w' < act.size) → wi + 1 ≤ w' → act[w'] ≠ j.val := by
                  intro w' hw' _ heq'
                  have hm : j.val ∈ act.toList := heq' ▸ Array.getElem_mem_toList hw'
                  exact haj ((hmem_iff j).mp hm)
                have hpr := updateRowOffDiag_preserves rowAk rowBk act aki bki (hView st.1 kf kf)
                  (wi + 1) rA0 rB0 j.val hno_j
                have hne_ij : j.val ≠ i.val := by omega
                rw [hrowSpec.1, hrowSpec.2, hpr.1, hpr.2]
                dsimp only [rA0, rB0]
                rw [getD_set_ne _ _ _ _ _ hne_ij, getD_set_ne _ _ _ _ _ hne_ij]
                simp only [hgt_ij, heq, ↓reduceIte, hai, hajf, Bool.and_false, Bool.false_eq_true,
                  hpair.1, hpair.2, and_self]
          · have haif : hActive (hView st.1) (hView st.2) kf i = false := Bool.eq_false_iff.mpr hai
            have hno_i : ∀ w', (hw' : w' < act.size) → 0 ≤ w' → act[w'] ≠ i.val := by
              intro w' hw' _ heq'
              have hm : i.val ∈ act.toList := heq' ▸ Array.getElem_mem_toList hw'
              exact hai ((hmem_iff i).mp hm)
            have hpr := updateActiveRows_preserves_row rowAk rowBk act
              (hView st.1 kf kf) (2 * Int.ofNat (act.size - 1)) 0 A B i.val hno_i
            rw [hpr.1, hpr.2]
            by_cases heq : i = j
            · subst heq
              simp only [hgt_ij, ↓reduceIte, haif, Bool.false_eq_true, hpair.1, hpair.2,
                hzb i (by omega), and_self]
            · simp only [hgt_ij, heq, ↓reduceIte, haif, Bool.false_and, Bool.false_eq_true,
                hpair.1, hpair.2, and_self]
      · simp only [hpos, ↓reduceIte]
  · next hge => rfl
termination_by n - k

/-! ### Part 4: `buildTablesAux` and `checkTerms` exact equivalence -/

private theorem commonDen_encode {n : Nat} (ts : Terms n) :
    HermitianSchurNative.commonDen (encodeTerms ts) = Exact.HermitianSchur.commonDen ts := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q, k⟩
    cases k <;> simp [encodeTerms, encodeAtom, HermitianSchurNative.commonDen, Exact.HermitianSchur.commonDen, ih]

private theorem hAddFast_eq {n : Nat} (t : Array (Array Int)) (a b : Fin n) (v : Int) :
    HermitianSchurNative.hAddFast t a.val b.val v = hAdd t a b v := by
  unfold HermitianSchurNative.hAddFast hAdd
  by_cases ha : a.val < t.size
  · simp only [ha, ↓reduceDIte]
    by_cases hb : b.val < t[a.val].size
    · simp only [hb, ↓reduceDIte]
      simp [Array.set!, Array.setIfInBounds, ha]
    · simp [hb]
  · simp [ha]

private theorem hAdd_shape' {n : Nat} {t : Array (Array Int)} (hs : Shape n t)
    (a b : Fin n) (v : Int) : Shape n (hAdd t a b v) := by
  have ha : a.val < t.size := hs.1.symm ▸ a.isLt
  have hb : b.val < t[a.val].size := (hs.2 a.val ha).symm ▸ b.isLt
  simp only [hAdd, ha, hb, ↓reduceDIte]
  refine ⟨by simp [hs.1], fun k hk => ?_⟩
  have hk' : k < t.size := by simpa using hk
  by_cases hka : k = a.val
  · subst hka; simp [hs.2 a.val ha]
  · rw [Array.getElem_set_ne _ _ (Ne.symm hka)]
    exact hs.2 k hk'

private theorem buildTablesAux_eq {n : Nat} (M : Nat) (ts : Terms n) (st : HTable × HTable) :
    HermitianSchurNative.buildTablesAux M (encodeTerms ts) st = Exact.HermitianSchur.buildTablesAux M ts st := by
  induction ts generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q, k⟩
    rcases st with ⟨A, B⟩
    cases k with
    | norm a =>
      simp only [encodeTerms, encodeAtom, HermitianSchurNative.buildTablesAux, Exact.HermitianSchur.buildTablesAux,
        addAtom, beq_self_eq_true, ↓reduceIte, hAddFast_eq]
      exact ih _
    | rod a b =>
      simp only [encodeTerms, encodeAtom, HermitianSchurNative.buildTablesAux, Exact.HermitianSchur.buildTablesAux,
        addAtom, hAddFast_eq]
      exact ih _
    | cross a b =>
      simp only [encodeTerms, encodeAtom, HermitianSchurNative.buildTablesAux, Exact.HermitianSchur.buildTablesAux,
        addAtom, hAddFast_eq]
      exact ih _

private theorem buildTablesAux_shape_and_diagB {n : Nat} (M : Nat) (ts : Terms n)
    (st : HTable × HTable) (hA : Shape n st.1) (hB : Shape n st.2)
    (hzb : ∀ i : Fin n, hView st.2 i i = 0) :
    let res := Exact.HermitianSchur.buildTablesAux M ts st
    Shape n res.1 ∧ Shape n res.2 ∧ (∀ i : Fin n, hView res.2 i i = 0) := by
  induction ts generalizing st with
  | nil => exact ⟨hA, hB, hzb⟩
  | cons x xs ih =>
    rcases x with ⟨q, k⟩
    rcases st with ⟨A, B⟩
    cases k with
    | norm a =>
      exact ih _ (hAdd_shape' hA a a _) hB hzb
    | rod a b =>
      exact ih _ (hAdd_shape' (hAdd_shape' (hAdd_shape' (hAdd_shape' hA a a _) b b _) a b _) b a _) hB hzb
    | cross a b =>
      have hB1 := hAdd_shape' hB a b (q.num * Int.ofNat (M / q.den))
      have hB2 := hAdd_shape' hB1 b a (-(q.num * Int.ofNat (M / q.den)))
      have hzb' : ∀ i : Fin n, hView (hAdd (hAdd B a b (q.num * Int.ofNat (M / q.den))) b a (-(q.num * Int.ofNat (M / q.den)))) i i = 0 := by
        intro i
        have hview_add : ∀ (t : HTable), Shape n t → ∀ (x y : Fin n) (v : Int),
            hView (hAdd t x y v) i i = hView t i i + if i = x ∧ i = y then v else 0 := by
          intro t ht x y v
          have hx : x.val < t.size := ht.1.symm ▸ x.isLt
          have hy : y.val < t[x.val].size := (ht.2 x.val hx).symm ▸ y.isLt
          have hi : i.val < t.size := ht.1.symm ▸ i.isLt
          have hi2 : i.val < t[i.val].size := (ht.2 i.val hi).symm ▸ i.isLt
          have ht' := hAdd_shape' ht x y v
          have hi' : i.val < (hAdd t x y v).size := ht'.1.symm ▸ i.isLt
          have hi2' : i.val < (hAdd t x y v)[i.val].size := (ht'.2 i.val hi').symm ▸ i.isLt
          have hget : ∀ (arr : Array Int) (k : Nat) (hk : k < arr.size), arr.getD k 0 = arr[k] := by
            intro arr k hk; simp [Array.getD, hk]
          have hgetRow : ∀ (tab : HTable) (k : Nat) (hk : k < tab.size), tab.getD k #[] = tab[k] := by
            intro tab k hk; simp [Array.getD, hk]
          unfold hView
          rw [hgetRow _ i.val hi', hget _ i.val hi2', hgetRow t i.val hi, hget _ i.val hi2]
          simp only [hAdd, hx, hy, ↓reduceDIte]
          by_cases hix : i = x
          · subst hix
            simp only [Array.getElem_set_self]
            by_cases hiy : i = y
            · subst hiy; simp
            · have hne : y.val ≠ i.val := fun h => hiy (Fin.ext h.symm)
              rw [Array.getElem_set_ne _ _ hne]
              · simp [hiy]
              · exact hi2
          · have hne : x.val ≠ i.val := fun h => hix (Fin.ext h.symm)
            have hrow : (t.set x.val (t[x.val].set y.val (t[x.val][y.val] + v)))[i.val]'(by simpa using hi) = t[i.val] :=
              Array.getElem_set_ne _ _ hne
            simp only [hrow, hix, false_and, ↓reduceIte, add_zero]
        rw [hview_add _ hB1, hview_add _ hB, hzb i]
        by_cases hia : i = a
        · subst hia
          by_cases hib : i = b
          · subst hib; simp
          · simp [hib]
        · simp [hia]
      exact ih _ hA hB2 hzb'

/-- Exact equality between native sparse `checkTerms` and `DiskCovering.Energy.Schur.Exact.HermitianSchur.check`. -/
theorem checkTerms_eq {n : Nat} (ts : Terms n) :
    HermitianSchurNative.checkTerms n (encodeTerms ts) = Exact.HermitianSchur.check ts := by
  unfold HermitianSchurNative.checkTerms Exact.HermitianSchur.check
  dsimp only
  rw [commonDen_encode, buildTablesAux_eq]
  have hz := shape_replicate n
  have hzb0 : ∀ i : Fin n, hView (hZero n) i i = 0 := by
    intro i; simp [hView, hZero, Array.getD, i.isLt]
  let st := Exact.HermitianSchur.buildTablesAux (Exact.HermitianSchur.commonDen ts * 2 ^ 32) ts
    (hZero n, hZero n)
  have hres := buildTablesAux_shape_and_diagB (Exact.HermitianSchur.commonDen ts * 2 ^ 32) ts
    (hZero n, hZero n) hz hz hzb0
  exact runSchur_eq n 0 st.1 st.2 st hres.1 hres.2.1 (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun i _ => hres.2.2 i)

/-- Drop-in compiled equivalent of `DiskCovering.Energy.Schur.Exact.HermitianSchur.check`. -/
def check {n : Nat} (ts : Terms n) : Bool :=
  HermitianSchurNative.checkTerms n (encodeTerms ts)

theorem check_eq {n : Nat} (ts : Terms n) :
    check ts = Exact.HermitianSchur.check ts :=
  checkTerms_eq ts

@[csimp] theorem check_csimp :
    @Exact.HermitianSchur.check =
      @DiskCovering.Energy.Schur.HermitianSchurBridge.check := by
  funext n ts
  exact (checkTerms_eq ts).symm

theorem check_sound {n : Nat} (ts : Terms n) (h : check ts = true)
    (z : Fin n → DiskCovering.Point) :
    0 ≤ Exact.HermitianSchur.eval z ts :=
  Exact.HermitianSchur.check_sound ts ((checkTerms_eq ts).symm.trans h) z

private theorem shape_hOfMatrix {n : Nat} (A : Fin n → Fin n → Int) :
    Shape n (Exact.HermitianSchur.hOfMatrix A) := by
  refine ⟨by simp [Exact.HermitianSchur.hOfMatrix], fun i hi => ?_⟩
  simp [Exact.HermitianSchur.hOfMatrix]

private theorem getD_hOfMatrix {n : Nat} (A : Fin n → Fin n → Int) (i j : Nat)
    (hi : i < n) (hj : j < n) :
    ((Exact.HermitianSchur.hOfMatrix A).getD i #[]).getD j 0 = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [Exact.HermitianSchur.hOfMatrix, Array.getD, hi, hj]

private theorem checkSymRow_spec {n : Nat} (A : Fin n → Fin n → Int)
    (i : Nat) (hi : i < n) (j : Nat) :
    HermitianSchurNative.checkSymRow n (Exact.HermitianSchur.hOfMatrix A) i j = true ↔
      ∀ k : Fin n, j ≤ k.val → A ⟨i, hi⟩ k = A k ⟨i, hi⟩ := by
  unfold HermitianSchurNative.checkSymRow
  split
  · next hlt =>
    rw [getD_hOfMatrix A i j hi hlt, getD_hOfMatrix A j i hlt hi]
    split
    · next heq =>
      have heq' : A ⟨i, hi⟩ ⟨j, hlt⟩ = A ⟨j, hlt⟩ ⟨i, hi⟩ := by simpa using heq
      rw [checkSymRow_spec A i hi (j + 1)]
      constructor
      · intro h k hk
        by_cases hkj : k.val = j
        · have hk' : k = ⟨j, hlt⟩ := Fin.ext hkj
          subst hk'; exact heq'
        · exact h k (by omega)
      · intro h k hk
        exact h k (by omega)
    · next hne =>
      have hne' : A ⟨i, hi⟩ ⟨j, hlt⟩ ≠ A ⟨j, hlt⟩ ⟨i, hi⟩ := by simpa using hne
      constructor
      · intro h; simp at h
      · intro h; exact False.elim (hne' (h ⟨j, hlt⟩ (Nat.le_refl _)))
  · next hge =>
    constructor
    · intro _ k hk; omega
    · intro _; rfl
termination_by n - j

private theorem checkSymFrom_spec {n : Nat} (A : Fin n → Fin n → Int) (i : Nat) :
    HermitianSchurNative.checkSymFrom n (Exact.HermitianSchur.hOfMatrix A) i = true ↔
      ∀ x y : Fin n, i ≤ x.val → x.val < y.val → A x y = A y x := by
  unfold HermitianSchurNative.checkSymFrom
  split
  · next hlt =>
    cases hj : HermitianSchurNative.checkSymRow n (Exact.HermitianSchur.hOfMatrix A) i (i + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; simp at h
      · intro h
        have hm : ∀ k : Fin n, i + 1 ≤ k.val → A ⟨i, hlt⟩ k = A k ⟨i, hlt⟩ :=
          fun k hk => h ⟨i, hlt⟩ k (Nat.le_refl _) hk
        have ht := (checkSymRow_spec A i hlt (i + 1)).mpr hm
        rw [ht] at hj; cases hj
    · simp only [↓reduceIte]
      have rowOk : ∀ k : Fin n, i + 1 ≤ k.val → A ⟨i, hlt⟩ k = A k ⟨i, hlt⟩ :=
        (checkSymRow_spec A i hlt (i + 1)).mp hj
      rw [checkSymFrom_spec A (i + 1)]
      constructor
      · intro h x y hx hxy
        by_cases hxi : x.val = i
        · have hx' : x = ⟨i, hlt⟩ := Fin.ext hxi
          subst hx'
          exact rowOk y hxy
        · exact h x y (by omega) hxy
      · intro h x y hx hxy
        exact h x y (by omega) hxy
  · next hge =>
    constructor
    · intro _ x y hx _; omega
    · intro _; rfl
termination_by n - i

private theorem checkSymRows_eq {n : Nat} (A : Fin n → Fin n → Int) :
    HermitianSchurNative.checkSymRows n (Exact.HermitianSchur.hOfMatrix A) =
      decide (∀ i j : Fin n, A i j = A j i) := by
  apply Bool.eq_iff_iff.mpr
  unfold HermitianSchurNative.checkSymRows
  rw [checkSymFrom_spec A 0, decide_eq_true_iff]
  constructor
  · intro h i j
    rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
    · exact h i j (Nat.zero_le _) hij
    · have hij' : i = j := Fin.ext hij
      subst hij'; rfl
    · exact (h j i (Nat.zero_le _) hij).symm
  · intro h i j _ _; exact h i j

/-- Drop-in compiled equivalent of `DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt`. -/
def checkSymmetricInt {n : Nat} (A : Fin n → Fin n → Int) : Bool :=
  HermitianSchurNative.checkSymmetricTable n (Exact.HermitianSchur.hOfMatrix A)

theorem checkSymmetricInt_eq {n : Nat} (A : Fin n → Fin n → Int) :
    checkSymmetricInt A = Exact.HermitianSchur.checkSymmetricInt A := by
  unfold checkSymmetricInt HermitianSchurNative.checkSymmetricTable
    Exact.HermitianSchur.checkSymmetricInt
  dsimp only
  rw [checkSymRows_eq A]
  congr 1
  have hz := shape_replicate n
  have hzb0 : ∀ i : Fin n, hView (hZero n) i i = 0 := by
    intro i; simp [hView, hZero, Array.getD, i.isLt]
  exact runSchur_eq n 0 (Exact.HermitianSchur.hOfMatrix A)
    (Array.replicate n (Array.replicate n (0 : Int)))
    (Exact.HermitianSchur.hOfMatrix A, hZero n)
    (shape_hOfMatrix A) hz (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun i _ => hzb0 i)

@[csimp] theorem checkSymmetricInt_csimp :
    @Exact.HermitianSchur.checkSymmetricInt =
      @DiskCovering.Energy.Schur.HermitianSchurBridge.checkSymmetricInt := by
  funext n A
  exact (checkSymmetricInt_eq A).symm

end DiskCovering.Energy.Schur.HermitianSchurBridge
