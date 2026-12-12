module

public import DiskCovering.Energy.Graph.RoundedSchur

@[expose] public section

namespace DiskCovering.N24.Lower.B15.SchurReplay

open Energy.Graph.RoundedSchur
open scoped BigOperators

abbrev Rows (n : Nat) := Vector (Vector Nat n) n

def view {n : Nat} (W : Rows n) : Matrix n :=
  fun i j => W[i.val][j.val]

def addEntry {n : Nat} (W : Rows n) (a b : Fin n) (w : Nat) : Rows n :=
  let row := W[a.val]
  W.set a.val (row.set b.val (row[b.val] + w))

private theorem view_addEntry {n : Nat} (W : Rows n) (a b i j : Fin n) (w : Nat) :
    view (addEntry W a b w) i j = view W i j + if a = i ∧ b = j then w else 0 := by
  by_cases hi : a.val = i.val <;> by_cases hj : b.val = j.val <;>
    simp [view, addEntry, Fin.ext_iff, hi, hj]

@[noinline] def scatter {n : Nat} : List ((Fin n × Fin n) × Nat) → Rows n
  | [] => Vector.replicate n (Vector.replicate n 0)
  | ((a,b),w) :: more =>
    let W := scatter more
    if a = b then W else addEntry (addEntry W a b w) b a w

private def contribution {n : Nat} (i j : Fin n) (entry : (Fin n × Fin n) × Nat) : Nat :=
  let ((a,b),w) := entry
  if a = b then 0 else
    (if a = i ∧ b = j then w else 0) + (if a = j ∧ b = i then w else 0)

private theorem view_scatter {n : Nat} (edges : List ((Fin n × Fin n) × Nat)) (i j : Fin n) :
    view (scatter edges) i j = (edges.map (contribution i j)).sum := by
  induction edges with
  | nil => simp [scatter, view]
  | cons e edges ih =>
    obtain ⟨⟨a,b⟩,w⟩ := e
    by_cases hab : a = b
    · simp [scatter, contribution, hab, ih]
    · simp [scatter, contribution, hab, view_addEntry, ih, and_comm, Nat.add_comm, Nat.add_assoc]

def network {n k : Nat} (edges : Fin k → Fin n × Fin n) (weights : Fin k → Nat) : Rows n :=
  scatter (List.ofFn (fun i => (edges i, weights i)))

theorem view_network {n k : Nat} (edges : Fin k → Fin n × Fin n) (weights : Fin k → Nat)
    (i j : Fin n) :
    view (network edges weights) i j = ∑ e, if (edges e).1 = (edges e).2 then 0 else
      (if (edges e).1 = i ∧ (edges e).2 = j then weights e else 0) +
        (if (edges e).1 = j ∧ (edges e).2 = i then weights e else 0) := by
  simp only [network, view_scatter, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rfl

/-- Compute the pivot total once. Rows with no pivot edge only need two entries cleared. -/
@[noinline] def step {n : Nat} (W : Rows n) (p : Fin n) (d : Nat) : Rows n :=
  let pivot := W[p.val]
  Vector.ofFn fun i =>
    if i = p then Vector.replicate n 0
    else
      let row := W[i.val]
      let a := row[p.val]
      if a = 0 then (row.set p.val 0).set i.val 0
      else Vector.ofFn fun j =>
        if j = p ∨ j = i then 0 else row[j.val] + a * pivot[j.val] / d

private theorem view_step {n : Nat} (W : Rows n) (p : Fin n) :
    view (step W p (total (view W) p)) = eliminate (view W) p := by
  funext i j
  by_cases hi : i.val = p.val <;> by_cases hj : j.val = p.val <;>
    by_cases hij : j.val = i.val <;> by_cases hz : W[i.val][p.val] = 0 <;>
    simp_all [step, view, eliminate, Fin.ext_iff, eq_comm]
  rw [← hz]
  simp


def run {n : Nat} : List Nat → Rows n → Option (Rows n)
  | [], W => some W
  | p :: ps, W =>
    if hp : p < n then
      let pivot : Fin n := ⟨p, hp⟩
      let d := total (view W) pivot
      if 0 < d then run ps (step W pivot d) else none
    else none

theorem run_view {n : Nat} (ps : List Nat) (W : Rows n) :
    (run ps W).map view = runIndices ps (view W) := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
    simp only [run, runIndices]
    split_ifs
    · rw [ih, view_step, cache_eq]
    · rfl
    · rfl

end DiskCovering.N24.Lower.B15.SchurReplay
