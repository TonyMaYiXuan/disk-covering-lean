module

public import DiskCovering.N30.Lower.B17.HighDegree.Models

@[expose] public section

namespace DiskCovering.N30.Lower.B17.HighDegree

/-- Reconstruct the 34 anchor legs, original marked ear and all 41 actual
triangles in the frozen high-degree source's physical labels and ordering. -/
def sourceEdges (key : Nat) : Option (List (Nat × Nat)) := do
  let code := key % 10^10
  let disk := key / 10^10 % 100
  let ear := key / 10^12 % 2
  let k := key / (2*10^12)
  let center ← centerFaces k disk
  let digitWord := code / 40
  guard (digitWord < 5^k)
  let word := (List.range k).map fun i => digitWord / 5^(k-1-i) % 5
  let mark := code%40 / 3
  let offset := code%40 % 3
  let countBefore := fun i => (word.take i).sum
  guard (word.sum = 17)
  guard (ear ≠ 0 ∨ (mark=0 ∧ offset=0))
  guard (ear ≠ 1 ∨ (0<mark ∧ mark≤k ∧ offset+2 ≤ (word[mark-1]?).getD 0))
  let start := if ear=0 then 0 else countBefore (mark-1)+offset
  let owner := fun j : Nat => 17+(j+17-start)%17
  let shellFor := fun j : Nat =>
    (List.range k).find? fun i => decide (countBefore i ≤ j ∧ j < countBefore (i+1))
  let outer ← (List.range 17).mapM fun rel => do
    let current := (start+rel)%17
    let i ← shellFor current
    if ear=1 ∧ rel=0 then return [17,18,19]
    if ear=1 ∧ rel=1 then return [17,19,34+i]
    return [owner current,owner (current+1),34+i]
  let collar := (List.range k).map fun i => [34+i,owner (countBefore (i+1)),34+(i+1)%k]
  let faces := outer ++ collar ++ center.map (List.map (34+·))
  let legs := (List.range 17).flatMap fun j => [(j,17+j),(j,17+(j+1)%17)]
  return legs ++ (List.range faces.length).flatMap fun i =>
    ((faces[i]?).getD []).map fun v => (47+i,v)

end DiskCovering.N30.Lower.B17.HighDegree
