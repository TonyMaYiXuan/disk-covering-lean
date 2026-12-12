module

public import DiskCovering.N29.Lower.Energy.SignedRoundedSchur
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Energy.SparseNetwork

open DiskCovering.Energy DiskCovering.Energy.Graph
open scoped BigOperators

/- Build the symmetric adjacency table by visiting each actual rod once. -/
private abbrev GraphRows (n : Nat) := Vector (Vector ℤ n) n

private def addWeight {n : Nat} (rows : GraphRows n) (u v : Fin n) (w : ℤ) : GraphRows n :=
  rows.set u.val ((rows.get u).set v.val ((rows.get u).get v + w) v.isLt) u.isLt

private theorem get_addWeight {n : Nat} (rows : GraphRows n) (u v i j : Fin n) (w : ℤ) :
    ((addWeight rows u v w).get i).get j =
      (rows.get i).get j + (if u = i ∧ v = j then w else 0) := by
  change (addWeight rows u v w)[i.val][j.val] =
    rows[i.val][j.val] + (if u = i ∧ v = j then w else 0)
  by_cases hu : u = i
  · subst i
    by_cases hv : v = j
    · subst j
      simp [addWeight]
      rfl
    · have hv' : v.val ≠ j.val := fun eq => hv (Fin.ext eq)
      simp [addWeight, hv, hv']
      rfl
  · have hu' : u.val ≠ i.val := fun eq => hu (Fin.ext eq)
    simp [addWeight, hu, hu']

private def graphRows {n : Nat} {E : Type} (es : List E) (edge : E → Fin n × Fin n)
    (weight : E → ℤ) (rows : GraphRows n) : GraphRows n :=
  es.foldl (fun m e =>
    let (u, v) := edge e
    if u = v then m else addWeight (addWeight m u v (weight e)) v u (weight e)) rows

private theorem graphRows_get {n : Nat} {E : Type} (es : List E) (edge : E → Fin n × Fin n)
    (weight : E → ℤ) (rows : GraphRows n) (i j : Fin n) :
    ((graphRows es edge weight rows).get i).get j = (rows.get i).get j +
      (es.map fun e =>
        if (edge e).1 ≠ (edge e).2 then
          (if (edge e).1 = i ∧ (edge e).2 = j then weight e else 0) +
          (if (edge e).1 = j ∧ (edge e).2 = i then weight e else 0)
        else 0).sum := by
  induction es generalizing rows with
  | nil => simp [graphRows]
  | cons e es ih =>
    rw [graphRows, List.foldl_cons, ←graphRows, ih]
    rcases h : edge e with ⟨u, v⟩
    by_cases eq : u = v
    · simp [h, eq]
    · simp only [h, eq, ite_false, Ne, not_false_eq_true, ite_true,
        get_addWeight, List.map_cons, List.sum_cons]
      simp only [and_comm (a := v = i) (b := u = j), add_assoc]

@[no_expose] def table {n : Nat} {E : Type} (es : List E) (edge : E → Fin n × Fin n) (weight : E → ℤ) :=
  let rows := graphRows es edge weight (Vector.replicate n (Vector.replicate n 0))
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (fun i j => (rows.get i).get j)

theorem table_eq {n : Nat} {E : Type} [DecidableEq E] [Fintype E] (es : List E)
    (nodup : es.Nodup) (all : es.toFinset = Finset.univ)
    (edge : E → Fin n × Fin n) (weight : E → ℤ) :
    table es edge weight = DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (fun i j =>
      ∑ e, if (edge e).1 ≠ (edge e).2 then
        (if (edge e).1 = i ∧ (edge e).2 = j then weight e else 0) +
        (if (edge e).1 = j ∧ (edge e).2 = i then weight e else 0)
      else 0) := by
  unfold table
  apply congrArg DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix
  funext i j
  rw [graphRows_get, ←all, List.sum_toFinset _ nodup]
  simp [Vector.get]

private theorem getD_eq_getElem {α : Type*} (a : Array α) (i : Nat) (d : α) (hi : i < a.size) :
    a.getD i d = a[i]'hi := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

private theorem addEntry_spec {n : Nat} (rows : Array (Array ℤ))
    (hsz : rows.size = n) (hrsz : ∀ i < n, (rows.getD i #[]).size = n)
    (u v : Nat) (hu : u < n) (_hv : v < n) (w : ℤ) :
    let rows' := N29.Lower.NativeKernel.Schur.addEntry rows u v w
    rows'.size = n ∧
    (∀ i < n, (rows'.getD i #[]).size = n) ∧
    (∀ i < n, ∀ j < n,
      (rows'.getD i #[]).getD j 0 =
        (rows.getD i #[]).getD j 0 + if u = i ∧ v = j then w else 0) := by
  dsimp only [N29.Lower.NativeKernel.Schur.addEntry]
  set rNew := (rows.getD u #[]).set! v ((rows.getD u #[]).getD v 0 + w)
  have hrNew_sz : rNew.size = n := by dsimp only [rNew]; rw [Array.size_set!, hrsz u hu]
  have hsz' : (rows.set! u rNew).size = n := by rw [Array.size_set!, hsz]
  have hrow_eq (i : Nat) (hi : i < n) :
      (rows.set! u rNew).getD i #[] = if u = i then rNew else rows.getD i #[] := by
    have hi1 : i < (rows.setIfInBounds u rNew).size := by rw [Array.size_setIfInBounds, hsz]; exact hi
    have hi2 : i < rows.size := by omega
    rw [Array.set!_eq_setIfInBounds, getD_eq_getElem _ i #[] hi1, Array.getElem_setIfInBounds]
    by_cases hiu : u = i
    · simp [hiu]
    · simp only [hiu, ↓reduceIte]; rw [getD_eq_getElem _ i #[] hi2]
  refine ⟨hsz', ?_, ?_⟩
  · intro i hi
    rw [hrow_eq i hi]
    by_cases hiu : u = i
    · simp only [hiu, ↓reduceIte]; exact hrNew_sz
    · simp only [hiu, ↓reduceIte]; exact hrsz i hi
  · intro i hi j hj
    rw [hrow_eq i hi]
    by_cases hiu : u = i
    · subst hiu
      simp only [↓reduceIte, true_and]
      have hj1 : j < ((rows.getD u #[]).setIfInBounds v ((rows.getD u #[]).getD v 0 + w)).size := by
        rw [Array.size_setIfInBounds, hrsz u hu]; exact hj
      have hj2 : j < (rows.getD u #[]).size := by rw [hrsz u hu]; exact hj
      dsimp only [rNew]
      rw [Array.set!_eq_setIfInBounds, getD_eq_getElem _ j 0 hj1, Array.getElem_setIfInBounds]
      · by_cases hjv : v = j
        · subst hjv; simp only [↓reduceIte]
        · simp only [hjv, ↓reduceIte]; rw [getD_eq_getElem _ j 0 hj2]; omega
      · exact hj2
    · simp only [hiu, ↓reduceIte, false_and, add_zero]

@[no_expose] def tableNative {n : Nat} {E : Type} (es : List E) (edge : E → Fin n × Fin n)
    (weight : E → ℤ) : Array (Array ℤ) :=
  N29.Lower.NativeKernel.Schur.sparseTable n
    (es.map fun e => let (u, v) := edge e; (u.val, v.val, weight e))

theorem table_eq_native {n : Nat} {E : Type} (es : List E) (edge : E → Fin n × Fin n)
    (weight : E → ℤ) : table es edge weight = tableNative es edge weight := by
  unfold table tableNative DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix
  unfold N29.Lower.NativeKernel.Schur.sparseTable
  rw [List.foldl_map]
  suffices h : ∀ (l : List E) (vr : GraphRows n) (ar : Array (Array ℤ)),
      ar.size = n →
      (∀ i < n, (ar.getD i #[]).size = n) →
      (∀ (i j : Fin n), (ar.getD i.val #[]).getD j.val 0 = (vr.get i).get j) →
      Array.ofFn (fun i : Fin n => Array.ofFn (fun j : Fin n => ((graphRows l edge weight vr).get i).get j)) =
      l.foldl (fun rows e =>
        let p := edge e
        if (p.1.val != p.2.val && decide (p.1.val < n) && decide (p.2.val < n)) = true then
          N29.Lower.NativeKernel.Schur.addEntry
            (N29.Lower.NativeKernel.Schur.addEntry rows p.1.val p.2.val (weight e))
            p.2.val p.1.val (weight e)
        else rows) ar by
    apply h es _ _ (by simp)
    · intro i hi
      rw [getD_eq_getElem _ i #[] (by simp; exact hi)]; simp
    · intro i j
      rw [getD_eq_getElem _ i.val #[] (by simp)]
      simp only [Array.getElem_replicate]
      rw [getD_eq_getElem _ j.val 0 (by simp)]
      simp [Vector.get]
  intro l
  induction l with
  | nil =>
    intro vr ar hsz hrsz heq
    simp only [List.foldl_nil, graphRows]
    apply Array.ext
    · simp [hsz]
    · intro i hi1 hi2
      rw [Array.getElem_ofFn]
      have hi : i < n := by simpa using hi1
      have hri : ar[i]'hi2 = ar.getD i #[] := (getD_eq_getElem ar i #[] hi2).symm
      apply Array.ext
      · rw [Array.size_ofFn, hri, hrsz i hi]
      · intro j hj1 hj2
        rw [Array.getElem_ofFn]
        have hj : j < n := by simpa using hj1
        have hrj : (ar[i]'hi2)[j]'hj2 = (ar.getD i #[]).getD j 0 := by
          have hj3 : j < (ar.getD i #[]).size := by rw [← hri]; exact hj2
          rw [getD_eq_getElem (ar.getD i #[]) j 0 hj3]
          congr 1
        rw [hrj]
        exact (heq ⟨i, hi⟩ ⟨j, hj⟩).symm
  | cons e es ih =>
    intro vr ar hsz hrsz heq
    simp only [graphRows, List.foldl_cons]
    rcases he : edge e with ⟨u, v⟩
    by_cases huv : u = v
    · subst v
      simp only [↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true]
      exact ih vr ar hsz hrsz heq
    · have hne : (u.val != v.val) = true := by
        simp only [bne_iff_ne, ne_eq]; exact fun eq => huv (Fin.ext eq)
      have hcond : ((u.val != v.val && decide (u.val < n) && decide (v.val < n)) = true) := by
        simp [hne, u.isLt, v.isLt]
      simp only [huv, ite_false, hcond, ite_true]
      obtain ⟨hsz1, hrsz1, hval1⟩ := addEntry_spec ar hsz hrsz u.val v.val u.isLt v.isLt (weight e)
      obtain ⟨hsz2, hrsz2, hval2⟩ := addEntry_spec _ hsz1 hrsz1 v.val u.val v.isLt u.isLt (weight e)
      apply ih _ _ hsz2 hrsz2
      intro i j
      rw [hval2 i.val i.isLt j.val j.isLt, hval1 i.val i.isLt j.val j.isLt, heq i j,
        get_addWeight, get_addWeight]
      simp [Fin.ext_iff]

@[csimp] theorem table_csimp : @table = @tableNative := by
  funext n E es edge weight
  exact table_eq_native es edge weight

end DiskCovering.N29.Lower.Energy.SparseNetwork
