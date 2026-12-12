module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineInterval
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure Interval (p : Fin D.m) where
  start : Fin D.B
  width : ℕ
  bound : width≤4
  first : VoronoiAdjacent D.center p (D.boundary.owner start)
  last : VoronoiAdjacent D.center p (D.boundary.owner (path D start width))
  contains : ∀j,VoronoiAdjacent D.center p (D.boundary.owner j)→∃t≤width,path D start t=j

private theorem shift (i : Fin D.B) (a b : ℕ) : path D (path D i a) b=path D i (a+b) := by
  unfold path;rw [add_comm a b,Function.iterate_add_apply]

theorem of_site {p : Fin D.m} (inner : p∈D.interiorSites) (hb : D.B=17) (hm : D.m≤30)
    (hu : D.rho<upperRadius) {j : Fin D.B} (spoke : VoronoiAdjacent D.center p (D.boundary.owner j)) :
    Nonempty (Interval D p) := by
  let a:=path D j 13
  have mid : path D a 4=j:=by
    apply Fin.ext;have h:=j.isLt;simp only [a,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb] at h ⊢;omega
  let S:=(Finset.range 9).filter fun s=>VoronoiAdjacent D.center p (D.boundary.owner (path D a s))
  have pin : 4∈S:=Finset.mem_filter.mpr ⟨by decide,mid.symm ▸ spoke⟩
  let l:=S.min' ⟨4,pin⟩
  let h:=S.max' ⟨4,pin⟩
  have lm : l∈S:=Finset.min'_mem _ _
  have hm' : h∈S:=Finset.max'_mem _ _
  have lo : l≤4:=Finset.min'_le _ _ pin
  have hi : 4≤h:=Finset.le_max' _ _ pin
  have endBound:=Finset.mem_range.mp (Finset.mem_filter.mp hm').1
  have moved (t : ℕ) (lt : l≤t) : path D (path D a l) (t-l)=path D a t:=by
    rw [shift,Nat.add_sub_of_le lt]
  have first:=(Finset.mem_filter.mp lm).2
  have last:=(moved h (by omega)).symm ▸ (Finset.mem_filter.mp hm').2
  let C : Bridge D (path D a l) (path D (path D a l) (h-l)):=⟨p,inner,first.symm,last⟩
  have short:= (actual_span_bounds D (l:=D.B-(h-l)) (by omega) (by omega)
    ⟨by omega,by omega⟩ hm C hu).1
  refine ⟨⟨path D a l,h-l,short,first,last,?_⟩⟩
  intro w adj
  have within (t : ℕ) (t9 : t<9) (eq : path D a t=w) : ∃s≤h-l,path D (path D a l) s=w:=by
    have tm : t∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t9,eq.symm ▸ adj⟩
    have lb:=Finset.min'_le _ _ tm
    have ub:=Finset.le_max' _ _ tm
    exact ⟨t-l,by omega,(moved t lb).trans eq⟩
  rcases DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEnvelope.center_close D hb hm hu inner spoke adj with ⟨k,cap,eq⟩|⟨k,cap,eq⟩
  · apply within (4+k) (by omega)
    rw [←shift,mid,eq]
  · apply within (4-k) (by omega)
    apply Fin.ext
    have same:=congrArg Fin.val eq
    have jB:=j.isLt;have wB:=w.isLt
    simp only [a,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb] at same jB wB ⊢
    omega

variable {p : Fin D.m} (I : Interval D p)

def offset {j : Fin D.B} (adj : VoronoiAdjacent D.center p (D.boundary.owner j)) := (I.contains j adj).choose

theorem offset_le {j : Fin D.B} (adj : VoronoiAdjacent D.center p (D.boundary.owner j)) :
    offset D I adj≤I.width := (I.contains j adj).choose_spec.1
theorem at_offset {j : Fin D.B} (adj : VoronoiAdjacent D.center p (D.boundary.owner j)) :
    path D I.start (offset D I adj)=j := (I.contains j adj).choose_spec.2

/-- Each oriented received face moves monotonically within the same four-step interval.
Thus an entire run can be summed in ℕ without permitting a second turn of the owner circle. -/
theorem forward (hb : D.B=17) {u v : Fin D.B} {f : D.Face}
    (a : VoronoiAdjacent D.center p (D.boundary.owner u)) (b : VoronoiAdjacent D.center p (D.boundary.owner v))
    (step : Classification.EighteenFan.OuterPairs.Step D f u v) :
    (offset D I b=offset D I a+1 ∧ Classification.BoundaryFacePrices.face D u=f) ∨
    (offset D I b=offset D I a+2 ∧ Classification.B17Profile.Outer.SeventeenProfile.Ear D f u) := by
  have cap:=I.bound
  have one:=offset_le D I a
  have two:=offset_le D I b
  have inj:=path_injOn D I.start (k:=17) (by omega)
  cases step with
  | ordinary move face =>
    left;refine ⟨inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) ?_,face⟩
    rw [at_offset,path_step,at_offset,move]
  | ear move ear =>
    right;refine ⟨inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) ?_,ear⟩
    rw [at_offset,show offset D I a+2=(offset D I a+1)+1 by omega,path_step,path_step,at_offset,move]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineInterval
