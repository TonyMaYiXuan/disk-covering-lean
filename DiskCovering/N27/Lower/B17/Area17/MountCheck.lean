module

public import DiskCovering.N27.Lower.B17.Area17.Ports
meta import DiskCovering.N27.Lower.B17.Area17.Ports

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open Area

private def siteBinding (m : Mount) (w : List Nat) (i : Nat) : Bool :=
  if 17 ≤ i then
    if i < 34 then (List.finRange 17).any (fun j => decide (m.atSite (site i) = .owner j))
    else (List.range w.length).any (fun j => decide (m.atSite (site i) = .shell j))
  else true

private theorem siteBinding_eq_true (m : Mount) (w : List Nat) (i : Nat) :
    siteBinding m w i = true ↔ (17 ≤ i →
      if i < 34 then ∃ j : Fin 17, m.atSite (site i) = .owner j
      else ∃ j ∈ List.range w.length, m.atSite (site i) = .shell j) := by
  by_cases hi : 17 ≤ i <;> by_cases hj : i < 34 <;> simp [siteBinding, hi, hj, List.any_eq_true]

/-- Check the mount equations with one copy of the tied and bounded arms. -/
@[noinline, no_expose] def Mount.checkBinding (m : Mount) (s : Shape) (w : List Nat)
    (xs : List (Nat × Nat)) (ys : List (List Arm)) : Bool :=
  let ties := paired w xs ys
  let rods := rope w xs ys
  s.sectors.all (fun j => (List.range w.length).any (fun v =>
    decide (0 < w.getD v 0 ∧ s.word.getD j 0 = w.getD v 0 ∧
      ((s.sectorCycle j).map m.orient).Perm (sectorBoundary w v)))) &&
  decide (s.word.length = w.length) &&
  (List.range 17).all (fun i =>
    (List.finRange 17).any (fun j => decide (m.atSite (site i) = .anchor j))) &&
  s.equalities.all (fun e => decide ((m.atEdge e.1, m.atEdge e.2) ∈ ties)) &&
  s.main.all (fun e => decide ((m.atEdge e.1, e.2) ∈ rods)) &&
  (List.range (34 + s.word.length)).all (siteBinding m w) &&
  decide (((cycle s.word.length 34).map m.orient).Perm (rim w.length)) &&
  decide (((cycle 17 0).map m.orient).Perm switches)

theorem Mount.checkBinding_eq_true (m : Mount) (s : Shape) (w : List Nat)
    (xs : List (Nat × Nat)) (ys : List (List Arm)) : Mount.checkBinding m s w xs ys = true ↔ m.Binds s w xs ys := by
  simp [Mount.checkBinding, Mount.Binds, List.all_eq_true, List.any_eq_true, siteBinding_eq_true, and_assoc]

end DiskCovering.N27.Classification.Area17
