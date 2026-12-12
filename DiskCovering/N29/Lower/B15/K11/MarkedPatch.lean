module

public import DiskCovering.N29.Lower.B15.K11.Payments
public import DiskCovering.N29.Lower.B15.K11.EarAdvance
public import DiskCovering.N29.Lower.B15.K11.EarNeighbor
public import DiskCovering.N29.Lower.B15.K11.FanGeometry
public import DiskCovering.N29.Lower.B15.TwoStepCentral
public import DiskCovering.N29.Lower.Classification.ShellPatchStokes

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Eleven (no_four_or_five_chord)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open Geometry.Basic (cross)
open Geometry.Rod (orient)

open DiskCovering.Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- These three identities must hold for the same enumeration of the shell. -/
structure Oriented (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop where
  stokes : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d P.vertices
  outward : ∀ i, 0 ≤ orient (d (P.vertices (finRotate P.size i))) (d (P.vertices i)) (d (P.supporter i))
  winding : (∑ i, signedIncrement (d (P.vertices i)) (d (P.vertices (finRotate P.size i)))) = 2*Real.pi

/-- The original directed central polygon. The starting slot of a marked
triangle and its two consecutive edges always refer to this polygon. -/
def polygonArea (P : ShellPatch (positiveOwners d) Q D.labels.1) : ℝ :=
  (∑ i, cross (d (P.vertices i)) (d (P.vertices (finRotate P.size i)))) / 2

def EarPlacement (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  ∃ j : Fin P.size,
    let next := finRotate P.size
    let a := P.vertices j
    let b := P.vertices (next j)
    let c := P.vertices (next (next j))
    shellEar P j ∈ onBlock D.labels.1 Q ∧ P.supporter j ≠ P.supporter (next j) ∧
    ∃ z : Fin n,
      (z = P.vertices (next.symm j) ∨ z = P.vertices (next (next (next j))) ∨
        z ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) ∧
      ({a,c,z} : Finset (Fin n)) ∈ onBlock D.labels.1 Q ∧
      ({a,c,z} : Finset (Fin n)) ≠ shellEar P j ∧
      (∃ w₀ w₁ : Point, inUnitDisk w₀ ∧ inUnitDisk w₁ ∧
        (∀ x ∈ shellEar P j, sqDist (d x) w₀ ≤ r^2) ∧
        (∀ x ∈ ({a,c,z} : Finset (Fin n)), sqDist (d x) w₁ ≤ r^2)) ∧
      polygonArea P - orient (d a) (d b) (d c) / 2 ≤ 14 * (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2 ∧
      polygonArea P - (orient (d a) (d b) (d c) / 2 + orient (d a) (d c) (d z) / 2)
        ≤ 13 * (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2

def FanPlacement (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size = 11) : Prop :=
  ∃ (j : Fin 11) (x : Fin n), x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧
    (∀ t : Fin 4, let i := fanSlot size j t
      P.inside i = {P.vertices i, P.vertices (finRotate P.size i), x}) ∧
    (∃ w : Fin 4 → Point, ∀ t, let i := fanSlot size j t
      inUnitDisk (w t) ∧ sqDist (d (P.vertices i)) (w t) ≤ r^2 ∧
      sqDist (d (P.vertices (finRotate P.size i))) (w t) ≤ r^2 ∧ sqDist (d x) (w t) ≤ r^2) ∧
    polygonArea P - (∑ t : Fin 4, let i := fanSlot size j t
      orient (d (P.vertices i)) (d (P.vertices (finRotate P.size i))) (d x) / 2)
      ≤ 11 * (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2

/-- Supply the continuous central inputs for the marked ear and four-face
fan rows from the same priced, positively oriented original shell. -/
theorem original_mark (P : ShellPatch (positiveOwners d) Q D.labels.1) (orientation : Oriented (D:=D) P)
    (aut : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (cap : r ≤ (Root.cap : ℝ)) (hn : n = 29) (hb : (positiveOwners d).card = 15)
    (hq : Q.card = 14) (size : P.size = 11) (central : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Central P) :
    EarPlacement P ∨ FanPlacement P size := by
  classical
  by_cases existsEar : ∃ j, shellEar P j ∈ onBlock D.labels.1 Q
  · obtain ⟨j, ear⟩ := existsEar
    have different := fun same => no_ear_at_repeated_support D P aut.nonowners j same ear
    obtain ⟨z, _, face, other, neighborKind⟩ := ear_other_face P size
      (fun _ hf => (D.incidences.recurs.face_incidences hf).1)
      (no_four_or_five_chord D P M W cap hb size orientation.winding) j ear
    have one := physical_ear D M P size hq orientation.stokes aut.nonowners j ear (orientation.outward j)
    have two := physical_ear_pair D M P size hq orientation.stokes aut.nonowners j ear
      (orientation.outward j) z face other
    exact Or.inl ⟨j, ear, different, z, neighborKind, face, other, two.1, one.2, two.2⟩
  · have sites := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.physical_sites P aut M cap hn hb hq central
    obtain ⟨j, x, deep, faces⟩ := four_consecutive_faces_of_no_ear P aut M W cap hn hb hq size
      orientation.winding (fun x hx => (sites x hx).2.1 size)
      (fun i hi => existsEar ⟨i, hi⟩) central
    have rods := (physical_four_fan D M P size hq orientation.stokes j deep faces).1
    have budget := signed_fan_budget D M P size hq aut.nonowners orientation.stokes j deep
      faces orientation.outward
    exact Or.inr ⟨j, x, deep, faces, rods, budget⟩

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
