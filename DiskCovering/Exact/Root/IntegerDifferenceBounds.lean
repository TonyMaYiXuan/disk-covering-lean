module

public import Mathlib.Data.List.FinRange

@[expose] public section

/-! Integer difference-bound closure. The logical interface uses finite
matrices; the proved compiler view carries an array through every update. -/
namespace DiskCovering.Exact.Root.IntegerDifferenceBounds

abbrev Matrix (n : Nat) := Fin n → Fin n → Int

structure Edge (n : Nat) where
  source : Fin n
  target : Fin n
  weight : Int

def cache {n : Nat} (m : Matrix n) : Matrix n :=
  let t := Array.ofFn (fun i => Array.ofFn (m i))
  fun i j =>
    let row := t[i.val]'(by simp [t])
    row[j.val]'(by simp [row, t])

theorem cache_eq {n : Nat} (m : Matrix n) : cache m = m := by
  funext i j
  simp [cache]

def identity {n : Nat} (m : Matrix n) : Matrix n := m

@[csimp] theorem cache_eq_identity : @cache = @identity := by
  funext n m
  exact cache_eq m

def step {n : Nat} (m : Matrix n) (e : Edge n) : Option (Matrix n) :=
  if e.weight + m e.target e.source < 0 then none
  else if m e.source e.target ≤ e.weight then some m
  else some (cache fun i j =>
    min (m i j) (m i e.source + e.weight + m e.target j))

def close {n : Nat} : List (Edge n) → Matrix n → Option (Matrix n)
  | [], m => some m
  | e :: es, m => (step m e).bind (close es)

abbrev Table := Array (Array Int)

def view {n : Nat} (t : Table) : Matrix n := fun i j =>
  (t.getD i.val #[]).getD j.val 0

def ofMatrix {n : Nat} (m : Matrix n) : Table :=
  Array.ofFn (fun i => Array.ofFn (m i))

theorem view_ofMatrix {n : Nat} (m : Matrix n) : view (ofMatrix m) = m := by
  funext i j
  simp [view, ofMatrix, Array.getD, i.isLt, j.isLt]

def stepTable {n : Nat} (t : Table) (e : Edge n) : Option Table :=
  let m : Matrix n := view t
  if e.weight + m e.target e.source < 0 then none
  else if m e.source e.target ≤ e.weight then some t
  else some (ofMatrix fun i j =>
    min (m i j) (m i e.source + e.weight + m e.target j))

theorem stepTable_binding {n : Nat} (t : Table) (e : Edge n) :
    (stepTable t e).map (view (n := n)) = step (view t) e := by
  simp only [stepTable, step]
  split
  · rfl
  · split
    · rfl
    · simp only [Option.map_some, view_ofMatrix, cache_eq]

def closeTable {n : Nat} : List (Edge n) → Table → Option Table
  | [], t => some t
  | e :: es, t => (stepTable t e).bind (closeTable es)

theorem closeTable_binding {n : Nat} (es : List (Edge n)) (t : Table) :
    (closeTable es t).map (view (n := n)) = close es (view t) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [closeTable, close]
    rw [← stepTable_binding t e]
    cases h : stepTable t e with
    | none => rfl
    | some next => simpa using ih next

def closeFast {n : Nat} (es : List (Edge n)) (m : Matrix n) : Option (Matrix n) :=
  (closeTable es (ofMatrix m)).map view

@[csimp] theorem close_eq_fast : @close = @closeFast := by
  funext n es m
  simp only [closeFast, closeTable_binding, view_ofMatrix]

end DiskCovering.Exact.Root.IntegerDifferenceBounds
