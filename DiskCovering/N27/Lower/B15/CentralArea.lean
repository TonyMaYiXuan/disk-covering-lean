module

public import DiskCovering.N27.Lower.B15.Bundle00
meta import DiskCovering.N27.Lower.B15.Bundle00
public import DiskCovering.N27.Lower.B15.AnchorAreaPhases
meta import DiskCovering.N27.Lower.B15.AnchorAreaPhases

@[expose] public section


/-! The two classified balanced-core rows consume the same 75-rod area proof. -/
namespace DiskCovering.N27.Lower.B15.Classification.B15CentralArea
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open DiskCovering.N27.Lower.Residual Elimination.Residual.AnchorAreaData DiskCovering.N27.Lower.B15.Classification.B15SourceRealization

/-- The order is that of the two area phases, using the original central keys. -/
def coreKey (phaseTwo : Bool) : Fin 80 := if phaseTwo then 69 else 70

/-- Translate the area source's owner, deep and shell labels to classifier labels. -/
private def centralLabel (v : Fin 27) : Fin 27 :=
  if v.val < 15 then v
  else if h : v.val < 18 then ⟨v.val + 9, by omega⟩
  else ⟨v.val - 3, lt_of_le_of_lt (Nat.sub_le _ _) v.isLt⟩

private def corners (phaseTwo : Bool) (f : Fin 15) (j : Fin 3) : Fin 27 :=
  centralLabel (if phaseTwo then phaseReflection (faceCorners f j) else faceCorners f j)

private theorem corners_injective : ∀ phaseTwo f, Function.Injective (corners phaseTwo f) := by
  native_decide

private def checkFaces (phaseTwo : Bool) : Bool :=
  let core := DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.fullCore (coreKey phaseTwo)
  (List.finRange 15).all fun f => decide
    ((Finset.univ.image fun j => (corners phaseTwo f j).val) ∈ core)

private theorem checkFaces_actual : ∀ phaseTwo, checkFaces phaseTwo = true := by
  native_decide

private theorem face_mem (phaseTwo : Bool) (f : Fin 15) :
    (Finset.univ.image fun j => (corners phaseTwo f j).val) ∈
      DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.fullCore (coreKey phaseTwo) := by
  exact of_decide_eq_true (List.all_eq_true.mp (checkFaces_actual phaseTwo) f (List.mem_finRange f))

private theorem centralLabel_owner (i : Fin 15) : centralLabel (DiskCovering.N27.Lower.Candidate.owner i) = i.castAdd 12 := by
  apply Fin.ext
  simp [centralLabel, DiskCovering.N27.Lower.Candidate.owner, i.isLt]

theorem excluded {R : ℝ} (C : ActualCompetitor R) (phaseTwo : Bool)
    (r : Elimination.Residual.B15SupportRelabel.Data) (hcount : C.ownerCycle.count = 15)
    (vertex : Fin 27 → Fin C.siteCount) (hinj : Function.Injective vertex)
    (howner : ∀ i : Fin 15, vertex (i.castAdd 12) =
      DiskCovering.N27.Lower.Candidate.actualOwner C hcount (Elimination.Residual.B15SupportRelabel.owner r i))
    (hfaces : FacesRealized C vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.fullCore (coreKey phaseTwo))) : False := by
  have actual (f : Fin 15) : ∃ g : C.Face, ∀ j, vertex (corners phaseTwo f j) ∈ g.val :=
    B15SourceRealization.FaceRealized.actual_triangle C (corners phaseTwo f) (hfaces _ (face_mem phaseTwo f))
      (hinj.comp (corners_injective phaseTwo f))
  let I : DiskCovering.N27.Lower.B15.Classification.AnchorAreaPhases.Incidence C phaseTwo r := {
    owner_count := hcount
    center := vertex ∘ centralLabel
    owner_binding := fun i => by simpa only [Function.comp_apply, centralLabel_owner] using howner i
    face := fun f => (actual f).choose
    face_binding := fun f j => (actual f).choose_spec j
  }
  cases phaseTwo
  · exact DiskCovering.N27.Lower.B15.Classification.AnchorAreaPhases.phaseOne_excluded I
  · exact DiskCovering.N27.Lower.B15.Classification.AnchorAreaPhases.phaseTwo_excluded I

/-- An ordinary exclusion is required only on the other noncandidate rows. -/
theorem eq_survivor {R : ℝ} (C : ActualCompetitor R)
    (r : Elimination.Residual.B15SupportRelabel.Data) (hcount : C.ownerCycle.count = 15)
    (vertex : Fin 27 → Fin C.siteCount) (hinj : Function.Injective vertex)
    (howner : ∀ i : Fin 15, vertex (i.castAdd 12) =
      DiskCovering.N27.Lower.Candidate.actualOwner C hcount (Elimination.Residual.B15SupportRelabel.owner r i))
    (ordinary : ∀ i : Fin 79, i.castSucc ≠ coreKey false → i.castSucc ≠ coreKey true →
      FacesRealized C vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.fullCore i.castSucc) → False)
    (c : Fin 80) (hfaces : FacesRealized C vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.fullCore c)) : c = 79 := by
  by_contra h
  have hfirst : c ≠ coreKey false := fun hc =>
    excluded C false r hcount vertex hinj howner (hc ▸ hfaces)
  have hsecond : c ≠ coreKey true := fun hc =>
    excluded C true r hcount vertex hinj howner (hc ▸ hfaces)
  have hlt : c.val < 79 := by
    have hne : c.val ≠ 79 := fun he => h (Fin.ext he)
    omega
  let i : Fin 79 := ⟨c.val, hlt⟩
  have hi : i.castSucc = c := Fin.ext rfl
  exact ordinary i (hi.symm ▸ hfirst) (hi.symm ▸ hsecond) (hi.symm ▸ hfaces)

end DiskCovering.N27.Lower.B15.Classification.B15CentralArea
