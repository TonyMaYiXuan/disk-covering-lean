module

public import DiskCovering.N12.Lower.Residual.Kron

@[expose] public section

/-! Rational replay holds every matrix as an array.  In particular, the
result of a step is data, rather than a function whose compiler arity can
move materialization under each subsequent matrix lookup. -/

namespace DiskCovering.N12.Lower.Residual.MatrixReplay

abbrev Matrix := Array (Array ℚ)

def read {n : ℕ} (data : Matrix) : QNetwork n := fun i j =>
  ((data[i.val]?.getD #[])[j.val]?).getD 0

def materialize {n : ℕ} (W : QNetwork n) : Matrix :=
  Array.ofFn (fun i : Fin n => Array.ofFn (fun j : Fin n => W i j))

theorem read_materialize {n : ℕ} (W : QNetwork n) : read (materialize W) = W := by
  funext i j
  simp [read, materialize]

def eliminate {n : ℕ} (data : Matrix) (p : Fin n) : Matrix :=
  let W : QNetwork n := read data
  let total := qTotal W p
  if total = 0 then data else
    let inverse := total⁻¹
    materialize (fun i j =>
      if i = p ∨ j = p ∨ i = j then 0
      else W i j + (W i p * W p j) * inverse)

theorem read_eliminate {n : ℕ} (data : Matrix) (p : Fin n) :
    read (eliminate data p) = qEliminate (read data) p := by
  by_cases h : qTotal (read data) p = 0
  · simp only [eliminate, h, ite_eq_left, qEliminate]
  · simp only [eliminate, h, ite_false, qEliminate, qSchur]
    rfl

/-- One pass returns both the accepted prefix and the materialized output.
It does not replay the same rational elimination for the final comparison. -/
def checked {n : ℕ} (data : Matrix) : List (Fin n) → Bool × Matrix
  | [] => (networkValid (read data : QNetwork n), data)
  | p :: ps =>
    let W : QNetwork n := read data
    let total := qTotal W p
    let next := eliminate data p
    let rest := checked next ps
    (networkValid W && decide (total = 0 ∨ 0 < total) && rest.1, rest.2)

theorem checked_eq {n : ℕ} (data : Matrix) (ps : List (Fin n)) :
    read (checked data ps).2 = replay (read data) ps ∧
      (checked data ps).1 = replayCheck (read data) ps := by
  induction ps generalizing data with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    have h := ih (eliminate data p)
    constructor
    · change read (checked (eliminate data p) ps).2 = _
      rw [h.1, read_eliminate]
      rfl
    · change (networkValid (read data : QNetwork n) &&
          decide (qTotal (read data) p = 0 ∨ 0 < qTotal (read data) p) &&
          (checked (eliminate data p) ps).1) = _
      rw [h.2, read_eliminate]
      rfl

end DiskCovering.N12.Lower.Residual.MatrixReplay
