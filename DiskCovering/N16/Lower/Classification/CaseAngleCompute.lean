module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.FanFloydArray
public import DiskCovering.N16.Lower.Residual.Forest.RuntimeInput

@[expose] public section

/-! Pure construction of checked 2/4/6-rod angle bounds for an original case. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Residual.Forest

open DiskCovering.N16

/-- There are 46 source slots in every original auxiliary case input. -/
def caseRodAdj (B : ℕ) (faces : List Face) : Array (Array Bool) :=
  Array.ofFn (fun i : Fin 46 =>
    Array.ofFn (fun j : Fin 46 => fanRodEdge B faces i.val j.val))

/-- Untrusted path discovery is pure Lean computation. All returned paths are
subsequently rechecked by `fanEdgeCheck` against the same original face list. -/
def caseRodPaths (adj : Array (Array Bool)) (start : ℕ) : Array (Option (List ℕ)) := Id.run do
  let mut found : Array (Option (List ℕ)) := Array.replicate 46 none
  found := found.set! start (some [start])
  let mut queue : Array ℕ := #[start]
  let mut cursor := 0
  for _ in [0:46] do
    if cursor < queue.size then
      let node := queue[cursor]!
      cursor := cursor+1
      let path := (found[node]!).getD []
      for next in [0:46] do
        if (adj[node]!)[next]! && (found[next]!).isNone then
          found := found.set! next (some (path ++ [next]))
          queue := queue.push next
  return found

/-- Construct exactly the common neighboring-gap edges and the admissible
four/six-rod edges, including the signed wrap correction. A two-rod path is
accepted only when the already-present adjacent A bound applies. -/
def caseAngleEdges (B : ℕ) (faces : List Face) : Option (List FanEdge) := Id.run do
  if B = 0 ∨ 46 < B then return none
  let adj := caseRodAdj B faces
  let mut edges : Array FanEdge := #[]
  let mut valid := true
  for i in [0:B] do
    let j := (i+1)%B
    edges := edges.push ⟨i,j,9974-(if j = 0 then 100000 else 0),0,0,[]⟩
    edges := edges.push ⟨j,i,(if j = 0 then 100000 else 0),1,0,[]⟩
  for i in [0:B] do
    let paths := caseRodPaths adj i
    for j in [0:B] do
      if i ≠ j then
        match paths[j]! with
        | none => pure ()
        | some path =>
          let rods := path.length-1
          if rods ≤ 2 then
            if j ≠ (i+1)%B ∧ i ≠ (j+1)%B then valid := false
          else
            let steps := (j+B-i)%B
            let cap : ℕ := if rods ≤ 4 ∧ steps*9974 < 100000-21143 then 21143
              else if rods ≤ 6 ∧ steps*9974 < 100000-37566 then 37566 else 0
            if cap ≠ 0 then
              let weight : ℤ := (cap : ℤ) - if j < i then 100000 else 0
              edges := edges.push ⟨i,j,weight,2,cap,path⟩
  if valid then return some edges.toList else return none

/-- Inspect one materialized runtime row, preserving its original case identity.
Both the comparison table and every Floyd stage are arrays, evaluated once. -/
@[noinline] def caseAngleCheckRow (row : Residual.Forest.RuntimeInput.Row) : Bool :=
  let B := row.boundary
  let faces := row.faces.toList
  match caseAngleEdges B faces with
  | none => false
  | some edges =>
    let M := fanFloydArray (B := B) edges
    decide (B+16+faces.length = 46) && edges.all (fanEdgeCheck B faces) &&
      (List.finRange B).all (fun i => (List.finRange B).all (fun j =>
        decide (fanMatrixGet M i j ≤ ((row.differenceNumerators.getD i.val #[]).getD j.val 0))))

/-- No second case table or stored success flag: the runtime row is a view of
the original `Candidate.Input` data, whose binding is proved parametrically. -/
def caseAngleCheck (k : Fin 176) : Bool :=
  caseAngleCheckRow (Residual.Forest.RuntimeInput.rowAt k)

/-- Every lookup in the materialized row agrees with the original exact list,
including the same default at an out-of-range index. -/
theorem caseAngleRuntime_difference (k : Fin 176) (i j : ℕ) :
    (((Residual.Forest.RuntimeInput.rowAt k).differenceNumerators.getD i #[]).getD j 0) =
      (((Classification.Input.caseDifferenceNumerators k).getD i []).getD j 0) := by
  have h := (Residual.Forest.RuntimeInput.rowAt_binding k).2.2
  rw [←h]
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_map, Array.getElem?_toList]
  cases (Residual.Forest.RuntimeInput.rowAt k).differenceNumerators[i]? <;> simp

end DiskCovering.N16.Classification
