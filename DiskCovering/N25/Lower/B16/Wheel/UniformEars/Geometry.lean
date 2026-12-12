module

public import DiskCovering.N25.Lower.B16.Wheel.Refined

@[expose] public section

/-! The middle owner of a two-step sector is unchanged when the sector
is read from the opposite end. The ear digit is computed from that one
actual potential spoke in the original diagram. -/

namespace DiskCovering.N25.Lower.B16.Wheel.UniformEars

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Wheel.Frame DiskCovering.N25.Lower.B16.Wheel.Shapes DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open scoped Classical

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) (A : Ordered C hB)

noncomputable def middle (i : Fin 8) := C.boundary.owner
  (index16 C hB (moveOwner A.reverse (previousSupport C hB i) 1))

noncomputable def digit (i : Fin 8) : Nat :=
  if VoronoiAdjacent C.center (C.centralBoundary.vertex (sourceIndex C hB i)) (middle C hB A i) then 0 else 1

theorem digit_lt (i : Fin 8) : digit C hB A i<2 := by
  rw [digit]; split <;> decide

theorem all_flat (m : CyclicMap 8) (h : DiskCovering.N25.Lower.B16.Wheel.Dispatch.hard 5=step m A.steps) : ∀ i,A.steps i=2 := by
  have inj : Function.Injective (rim m) := by
    intro a b e
    have ev := congrArg Fin.val e
    have := m.shift.isLt
    have := a.isLt
    have := b.isLt
    apply Fin.ext
    cases rev : m.reversed <;> simp [rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,rev] at ev <;> omega
  intro i
  obtain ⟨v,rfl⟩ := (Finite.surjective_of_injective inj) i
  have ev := (congrFun h v).symm
  change A.steps (rim m v)=DiskCovering.N25.Lower.B16.Wheel.Dispatch.hard 5 v at ev
  exact ev.trans (by fin_cases v <;> rfl)

theorem midpoint (flat : ∀ i,A.steps i=2) (m : CyclicMap 8) (i : Fin 8) :
    label C hB A m (position (step m A.steps) i 2)=middle C hB A (rim m i) := by
  let j := rim m i
  let p := «prefix» (step m A.steps) i.val
  let rev := orientation m A.reverse
  let o := initial C hB m
  change label C hB A m (DiskCovering.N25.Lower.B16.Wheel.Energy.first (p+1))=_
  rw [label_number]
  have first : ownerAt rev o p=support C hB (edge m (previousShell i)) := by
    have e := prefix_label C hB A m i.val
    rwa [show (⟨i.val%8,by omega⟩:Fin 8)=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e
  have next : ownerAt rev o (p+1)=ownerAt rev (ownerAt rev o p) 1 := by
    apply Fin.ext
    have := o.isLt
    cases hr : rev <;> simp [ownerAt] <;> omega
  change C.boundary.owner (index16 C hB (ownerAt rev o (p+1)))=_
  rw [next,first]
  suffices goal : ownerAt rev (support C hB (edge m (previousShell i))) 1=
      moveOwner A.reverse (support C hB (previousShell j)) 1 by
    exact congrArg (fun q => C.boundary.owner (index16 C hB q)) goal
  cases mr : m.reversed
  · rw [forward_prior m i mr]
    apply Fin.ext
    have := (support C hB (previousShell j)).isLt
    cases ar : A.reverse
    all_goals simp [rev,orientation,mr,ar,ownerAt,moveOwner,j]
    omega
  · have mapEnd : edge m (previousShell i)=j := by simp [edge,mr,next_prev,j]
    rw [mapEnd]
    have advance := DiskCovering.N25.Lower.B16.Wheel.Frame.raw C hB A j
    rw [flat] at advance
    have val := congrArg Fin.val advance
    have := (support C hB j).isLt
    have := (support C hB (previousShell j)).isLt
    apply Fin.ext
    cases ar : A.reverse <;> simp [rev,orientation,mr,ar,ownerAt,moveOwner] at val ⊢ <;> omega

theorem measured (T : CatalogPlacement C hB) (flat : ∀ i,A.steps i=2) (m : CyclicMap 8) :
    Realizes C hB A m (DiskCovering.N25.Lower.B16.Wheel.Frame.step m (digit C hB A)) := by
  obtain ⟨s,real,spoke⟩ := DiskCovering.N25.Lower.B16.Wheel.Shapes.measured C hB A m T
  have width (i : Fin 8) : DiskCovering.N25.Lower.B16.Wheel.Frame.step m A.steps i=2 := flat _
  have eqn : DiskCovering.N25.Lower.B16.Wheel.Frame.step m (digit C hB A)=s := by
    funext i
    have bound := real.1 i
    rw [width] at bound
    change s i<2 at bound
    have mid := spoke i (width i)
    change s i=0 ↔ VoronoiAdjacent C.center (label C hB A m (shell i)) _ at mid
    rw [label_shell,midpoint C hB A flat] at mid
    change digit C hB A (rim m i)=s i
    rw [digit]
    split
    · rename_i adjacent
      exact (mid.mpr adjacent).symm
    · rename_i notAdjacent
      have nonzero : s i ≠ 0 := fun zero => notAdjacent (mid.mp zero)
      omega
  simpa [eqn] using real

theorem candidate (T : CatalogPlacement C hB) (wheel : T.row=21) (flat : ∀ i,A.steps i=2)
    (clear : ∀ i,digit C hB A i=0) : UniformTwoSteps C hB := by
  refine ⟨wheel_neighbors C hB T wheel,A.reverse,fun i => by simpa [flat] using A.advance i,?_⟩
  intro i
  have h := clear i
  by_cases there : VoronoiAdjacent C.center (C.centralBoundary.vertex (sourceIndex C hB i)) (middle C hB A i)
  · exact there.symm
  · simp [digit,there] at h

end DiskCovering.N25.Lower.B16.Wheel.UniformEars
