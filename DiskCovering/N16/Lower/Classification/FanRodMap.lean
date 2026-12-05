module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.FanFinite
public import DiskCovering.N16.Lower.Classification.RodTable

@[expose] public section

/-! Direct target-to-source auxiliary-rod transport for the fan maps. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16

/-- The forward map follows the checked site and face rows.  Reversing the
    boundary changes an anchor to the image of its following owner. -/
def fanForwardNode (key : FanKey) (m : FanMap) (n : ℕ) : ℕ :=
  let B := key.boundary
  if n < B then
    if m.reverse then fanGet m.site ((n+1)%B) else fanGet m.site n
  else if n < B+16 then B+fanGet m.site (n-B)
  else B+16+fanGet m.face (n-(B+16))

def fanInverseNode (key : FanKey) (m : FanMap) (n : ℕ) : ℕ :=
  ((List.range 46).map (fanForwardNode key m)).idxOf n

def fanRodMapCheck (key : FanKey) (m : FanMap) : Bool :=
  let B := key.boundary
  let source := auxiliary B (fanFaces key)
  let target := auxiliary B (fanTargetFaces m.caseIndex)
  decide (m.caseIndex ∈ fanTargetIds) &&
  decide (B = if m.caseIndex < 93 then 11 else 12) &&
  fanPermCheck 46 ((List.range 46).map (fanForwardNode key m)) &&
  target.all (fun e =>
    let a := fanInverseNode key m e.1
    let b := fanInverseNode key m e.2
    source.contains (a,b) || source.contains (b,a))

def fanRowRodCheck (row : FanRow) : Bool :=
  match row.witness with
  | .negative _ => true
  | .model m => fanRodMapCheck row.key m

/-- Each target rod of the original face row has a checked source rod,
    with the orientation allowed to reverse. -/
theorem fanRodMapCheck_sound (key : FanKey) (m : FanMap) (hi : m.caseIndex < 176)
    (h : fanRodMapCheck key m = true) :
    ∀ e ∈ auxiliary (Classification.Input.caseBoundary ⟨m.caseIndex, hi⟩)
        (Classification.Input.caseFaces ⟨m.caseIndex, hi⟩),
      (fanInverseNode key m e.1, fanInverseNode key m e.2) ∈ auxiliary key.boundary (fanFaces key) ∨
      (fanInverseNode key m e.2, fanInverseNode key m e.1) ∈ auxiliary key.boundary (fanFaces key) := by
  simp only [fanRodMapCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨htarget, hB⟩, _⟩, hedges⟩
  obtain ⟨_, hfaces, hboundary⟩ := fanTarget_binding m.caseIndex htarget
  have hB' : key.boundary = Classification.Input.caseBoundary ⟨m.caseIndex, hi⟩ := by
    rw [← hboundary]
    exact hB
  intro e he
  rw [← hB', ← hfaces] at he
  have h' := (List.all_eq_true.mp hedges) e he
  simpa only [Bool.or_eq_true, List.contains_iff_mem] using h'

end DiskCovering.N16.Classification
