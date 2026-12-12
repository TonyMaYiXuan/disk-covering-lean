module

public import DiskCovering.N30.Lower.B18.Terminal.Models

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Terminal

/-- A stored terminal key encodes the two fan lengths, original outer-ear
bit, physical central disk and the ten base-five receiver digits. -/
def sourceFaces (key : Nat) : Option (List (List Nat)) := do
  let code := key % 10^9
  let disk := key / 10^9 % 100
  let layer := key / 10^11
  let ear := layer % 10
  let b := layer / 10 % 10
  let a := layer / 100
  let center ← centerFaces a b disk
  let digitWord := code / 48
  guard (digitWord < 5^10)
  let word := (List.range 10).map fun i => digitWord / 5^(9-i) % 5
  let mark := code % 48 / 4
  let offset := code % 4
  let countBefore := fun i => (word.take i).sum
  guard (word.sum = 18)
  guard (ear ≤ 1)
  guard (ear ≠ 0 ∨ (mark = 0 ∧ offset = 0))
  guard (ear ≠ 1 ∨ (0 < mark ∧ mark ≤ 10 ∧ offset+2 ≤ (word[mark-1]?).getD 0))
  let start := if ear = 0 then 0 else countBefore (mark-1) + offset
  let owner := fun j : Nat => 18 + (j+18-start)%18
  let shellFor := fun j : Nat =>
    (List.range 10).find? fun i => decide (countBefore i ≤ j ∧ j < countBefore (i+1))
  let outer ← (List.range 18).mapM fun rel => do
    let current := (start+rel)%18
    let i ← shellFor current
    if ear = 1 ∧ rel = 0 then return [18,19,20]
    if ear = 1 ∧ rel = 1 then return [36+i,18,20]
    return [36+i, owner current, owner (current+1)]
  let annulus := (List.range 10).map fun i => [36+i, owner (countBefore (i+1)), 36+(i+1)%10]
  return outer ++ annulus ++ center.map (List.map (36+·))

/-- The 36 switch legs followed by one three-leg star per original face. -/
def faceEdges (faces : List (List Nat)) : List (Nat × Nat) :=
  let legs := (List.range 18).flatMap fun j => [(j,18+j),(j,18+(j+1)%18)]
  legs ++ (List.range faces.length).flatMap fun i =>
    ((faces[i]?).getD []).map fun v => (48+i,v)

def sourceEdges (key : Nat) : Option (List (Nat × Nat)) :=
  (sourceFaces key).map faceEdges

end DiskCovering.N30.Lower.B18.Terminal
