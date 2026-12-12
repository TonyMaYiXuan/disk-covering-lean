module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B15.K9.Exterior.SwitchPaths
public import DiskCovering.N25.Lower.B15.ShellChord.OwnerCount
public import DiskCovering.N25.Lower.B15.OwnerChord.Actual

@[expose] public section

/-! A single cyclic lift of the true supporters accounts for all fifteen owners.
Every missing intermediate vertex lies in the actual three-owner face at that
position. Its two neighbors both touch the same original shell disk. -/

namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open K9.Exterior.SupportOrder.NineExterior K9.Exterior.NineExterior.SwitchPaths
open scoped BigOperators
noncomputable section

local instance {m : Nat} {c : Fin m → Point} {Q : Finset (Fin m)} (D : Data c Q) :
    NeZero D.size := ⟨by have := D.size_ge_three; omega⟩

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
abbrev Lifted := K9.Exterior.SupportOrder.NineExterior.Lift.CyclicLift (C.centralSupporter D)

def start (L : Lifted C D) (j : Fin D.size) : Fin C.boundary.count :=
  if L.reverse then C.centralSupporter D (finRotate D.size j) else C.centralSupporter D j

def finish (L : Lifted C D) (j : Fin D.size) : Fin C.boundary.count :=
  if L.reverse then C.centralSupporter D j else C.centralSupporter D (finRotate D.size j)

theorem endpoints (L : Lifted C D) (j : Fin D.size) :
    Classification.Annulus.Endpoints C D (finRotate D.size j) (start C D L j) (finish C D L j) := by
  cases h : L.reverse <;>
    simp [Classification.Annulus.Endpoints,start,finish,h,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous]

theorem length_eq (L : Lifted C D) (j : Fin D.size) :
    L.increment j=K9.Exterior.SupportOrder.NineExterior.Arc.position (start C D L j) (finish C D L j) := by
  rw [L.increment_eq_position (K9.Exterior.SupportOrder.NineExterior.Lift.nonconstant C D)]
  cases h : L.reverse <;> simp only [start,finish,h,Bool.false_eq_true,ite_false,ite_true]

theorem short (hB : C.boundary.count=15) (L : Lifted C D) (j : Fin D.size) : L.increment j≤4 := by
  have complement : L.increment j < C.boundary.count-4 := by
    by_contra h
    apply outside_four_steps C D (finish C D L j)
    intro i
    have hq := L.complement_arc_bound j i
    have bound : K9.Exterior.SupportOrder.NineExterior.Arc.position (finish C D L j) (C.centralSupporter D i) ≤
        C.boundary.count-L.increment j := by
      cases hr : L.reverse <;> simpa only [finish,hr,Bool.false_eq_true,ite_true,ite_false] using hq
    omega
  have ep := Classification.Annulus.endpoints_on C D (finRotate D.size j) (endpoints C D L j)
  have span := Classification.Annulus.common_span C D (finRotate D.size j) ep.1 ep.2
  let a := start C D L j
  let b := finish C D L j
  have ha := a.isLt
  have hb := b.isLt
  have eqn : L.increment j=K9.Exterior.SupportOrder.NineExterior.Arc.position a b := length_eq C D L j
  change min ((a.val-b.val)+(b.val-a.val)) (C.boundary.count-((a.val-b.val)+(b.val-a.val)))≤
      C.boundary.count-11 at span
  rw [K9.Exterior.SupportOrder.NineExterior.Lift.position_linear] at eqn
  split_ifs at eqn <;> omega

def sector (hB : C.boundary.count=15) (L : Lifted C D) (j : Fin D.size) :
    Sector C D (finRotate D.size j) where
  start := start C D L j
  steps := L.increment j
  short := short C D hB L j
  ends := by rw [length_eq,K9.Exterior.SupportOrder.NineExterior.Arc.point_position]; exact endpoints C D L j

private theorem short_coordinate (hB : C.boundary.count=15) (a : Fin C.boundary.count)
    (j : Nat) (hj : j≤4) : Classification.Annulus.coordinate a (K9.Exterior.SupportOrder.NineExterior.Arc.point a j)=(j : ℤ) := by
  have ha : a.val < 15 := hB ▸ a.isLt
  simp only [Classification.Annulus.coordinate,K9.Exterior.SupportOrder.NineExterior.Arc.point,Fin.val_mk,hB]
  split_ifs <;> omega

/-- The mark is intrinsic to an actual owner. Its predecessor and successor
are joined by a true original Voronoi edge. -/
def Ear (x : Fin C.boundary.count) : Prop :=
  VoronoiAdjacent C.center (C.boundary.owner ((finRotate C.boundary.count).symm x))
    (C.boundary.owner (C.boundary.next x))

theorem marked_face {x : Fin C.boundary.count} (mark : Ear C x) :
    ({C.boundary.owner ((finRotate C.boundary.count).symm x),C.boundary.owner x,
      C.boundary.owner (C.boundary.next x)} : Finset (Fin C.m))∈voronoiFaces C.center := by
  have first := C.boundary_step_adjacent ((finRotate C.boundary.count).symm x)
  rw [C.boundary_next_eq_rotate,Equiv.apply_symm_apply] at first
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
    first (C.boundary_step_adjacent x) mark.symm

theorem paid (hB : C.boundary.count=15) (full : C.centralBlock=interiorSites C.center)
    (L : Lifted C D) (j : Fin D.size) (k : Nat) (hk : k≤L.increment j) :
    let i := finRotate D.size j
    let t := K9.Exterior.SupportOrder.NineExterior.Arc.point (start C D L j) k
    Classification.Annulus.OnFan C D i t ∨
      Ear C t ∧ Classification.Annulus.OnFan C D i ((finRotate C.boundary.count).symm t) ∧
        Classification.Annulus.OnFan C D i (C.boundary.next t) := by
  dsimp only
  let s := sector C D hB L j
  let a := start C D L j
  let i := finRotate D.size j
  let t := K9.Exterior.SupportOrder.NineExterior.Arc.point a k
  have ep := Classification.Annulus.endpoints_on C D i s.ends
  by_cases hz : k=0
  · left
    dsimp only [i,s,sector] at ep
    simpa only [hz,K9.Exterior.SupportOrder.NineExterior.Arc.point_zero] using ep.1
  by_cases he : k=L.increment j
  · left
    dsimp only [i,s,sector] at ep
    simpa only [he] using ep.2
  have bound := short C D hB L j
  have coord := short_coordinate C hB a k (by omega)
  have last := short_coordinate C hB a (L.increment j) bound
  rcases Classification.Annulus.intermediate_or_ear C D i full (by omega) (by omega) s.ends
    (show 0<Classification.Annulus.coordinate a t by dsimp only [t]; rw [coord]; omega)
    (show Classification.Annulus.coordinate a t<Classification.Annulus.coordinate a (K9.Exterior.SupportOrder.NineExterior.Arc.point a (L.increment j)) by
      dsimp only [t]; rw [coord,last]; omega)
    (fun _ _ _ _ e => DiskCovering.N25.Lower.B15.OwnerChord.span_two C hB e) with here | ⟨u,v,hu,hv,edge,left,right⟩
  · exact Or.inl here
  · have prevCoord := short_coordinate C hB a (k-1) (by omega)
    have nextCoord := short_coordinate C hB a (k+1) (by omega)
    have ut : u=K9.Exterior.SupportOrder.NineExterior.Arc.point a (k-1) := Classification.Annulus.coordinate_inj a (by
      change Classification.Annulus.coordinate a u+1=Classification.Annulus.coordinate a (K9.Exterior.SupportOrder.NineExterior.Arc.point a k) at left
      omega)
    have vt : v=K9.Exterior.SupportOrder.NineExterior.Arc.point a (k+1) := Classification.Annulus.coordinate_inj a (by
      change Classification.Annulus.coordinate a (K9.Exterior.SupportOrder.NineExterior.Arc.point a k)+1=Classification.Annulus.coordinate a v at right
      omega)
    have pu : (finRotate C.boundary.count).symm t=u := by
      apply (finRotate C.boundary.count).injective
      rw [Equiv.apply_symm_apply,ut,←K9.Exterior.SupportOrder.NineExterior.Arc.point_succ,show k-1+1=k by omega]
    have nv : C.boundary.next t=v := by
      rw [vt,C.boundary_next_eq_rotate,K9.Exterior.SupportOrder.NineExterior.Arc.point_succ]
    exact Or.inr ⟨by change VoronoiAdjacent C.center _ _; rwa [pu,nv],by rwa [pu],by rwa [nv]⟩

structure Profile (hB : C.boundary.count=15) where
  lift : Lifted C D
  sum : (∑ j, lift.increment j)=15
  bounded : ∀j, lift.increment j≤4
  zeros : D.size=8 → (Finset.univ.filter (fun i=>lift.increment i=0)).card≤1
  original : ∀ j k, k≤lift.increment j →
    let t := K9.Exterior.SupportOrder.NineExterior.Arc.point (start C D lift j) k
    Classification.Annulus.OnFan C D (finRotate D.size j) t ∨
      Ear C t ∧ Classification.Annulus.OnFan C D (finRotate D.size j) ((finRotate C.boundary.count).symm t) ∧
        Classification.Annulus.OnFan C D (finRotate D.size j) (C.boundary.next t)

theorem actual (hB : C.boundary.count=15) (full : C.centralBlock=interiorSites C.center) :
    Nonempty (Profile C D hB) := by
  obtain ⟨L⟩ := K9.Exterior.SupportOrder.NineExterior.Lift.actual_lift C D
  exact ⟨⟨L,L.increment_sum.trans hB,short C D hB L,fun hs => DiskCovering.N25.Lower.B15.ShellChord.zero_count C D hs hB L,paid C D hB full L⟩⟩

end
end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered
