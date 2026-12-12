module

public import DiskCovering.N24.Lower.B16.CapBoundary
public import DiskCovering.N24.Lower.Geometry.GuardPocket

@[expose] public section

namespace DiskCovering.N24.Lower.B16.ShortOwnerPocket
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B16.FanCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D)

theorem unused_guard (S : Finset (Fin D.m)) (few : S.card<7) :
    ∃ i,C.rim.support i∉S := by
  by_contra! all
  have inj : Function.Injective C.rim.support := by
    intro i j eq
    apply C.distinct_guards
    apply congrArg (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary)
    exact Subtype.ext eq
  have sub : Finset.univ.image C.rim.support⊆S := by
    intro v hv
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    exact all i
  have H:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,C.size] at H
  omega

def frame : DiskCovering.N24.Lower.Geometry.GuardPocket.Frame D :=
  ⟨C.root,C.rim,C.unique_deep,C.all_interior,7,by decide,unused_guard D C⟩

export DiskCovering.N24.Lower.Geometry.GuardPocket (site step_val vertices pocket)

theorem shell_zero {S : Finset (Fin D.m)} (few : S.card<7) (outer : S⊆unitBoundaryCells D.center)
    {cycle : Edge D.center→ZMod 2} (inside : ∀ e : Edge D.center,¬e.val⊆S → cycle e=0)
    {a : D.Face→ZMod 2} (fill : (∑ f,a f • faceBoundary f)=cycle) :
    ∀ (i : Fin C.rim.size) (f : D.Face),C.rim.vertex i∈f.val → a f=0 :=
  DiskCovering.N24.Lower.Geometry.GuardPocket.shell_zero D (frame D C) few outer inside fill

include C in
theorem supported {S : Finset (Fin D.m)} (few : S.card<7) (outer : S⊆unitBoundaryCells D.center)
    {cycle : Edge D.center→ZMod 2} (inside : ∀ e : Edge D.center,¬e.val⊆S → cycle e=0)
    {a : D.Face→ZMod 2} (fill : (∑ f,a f • faceBoundary f)=cycle)
    (f : D.Face) (nonzero : a f≠0) : f.val⊆S :=
  DiskCovering.N24.Lower.Geometry.GuardPocket.supported D (frame D C) few outer inside fill f nonzero

include C in
theorem exists_filling {S : Finset (Fin D.m)} (few : S.card<7) (outer : S⊆unitBoundaryCells D.center)
    (cycle : Edge D.center→ZMod 2)
    (closed : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle=0)
    (inside : ∀ e : Edge D.center,¬e.val⊆S → cycle e=0) :
    ∃ a : D.Face→ZMod 2,(∑ f,a f • faceBoundary f)=cycle ∧ ∀ f,a f≠0 → f.val⊆S :=
  DiskCovering.N24.Lower.Geometry.GuardPocket.exists_filling D (frame D C) few outer cycle closed inside

include C in
theorem actual_filling (i : Fin D.B) (k : ℕ) (short : k≤4)
    (chord : VoronoiAdjacent D.center (site D i 0) (site D i k)) :
    ∃ a : D.Face→ZMod 2,(∑ f,a f • faceBoundary f)=pocket D i k chord ∧
      ∀ f,a f≠0 → f.val⊆vertices D i k :=
  DiskCovering.N24.Lower.Geometry.GuardPocket.actual_filling D (frame D C) i k short chord

include C in
theorem no_backward (hb : D.B=16) (i : Fin D.B) (k : ℕ) (two : 2≤k) (short : k≤4)
    (f : D.Face) (shell : ∃ v∈f.val,v∉unitBoundaryCells D.center)
    (reverse : (site D i k,site D i 0)∈DiskCovering.N24.Lower.B16.CapBoundary.sides D f) : False :=
  DiskCovering.N24.Lower.Geometry.GuardPocket.no_backward D (frame D C) (Or.inr hb) i k two short f shell reverse

end
end DiskCovering.N24.Lower.B16.ShortOwnerPocket
