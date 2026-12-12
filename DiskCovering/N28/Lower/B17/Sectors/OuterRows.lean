module

public import DiskCovering.N28.Lower.B17.Sectors.Fan
public import DiskCovering.N28.Lower.B17.Several.Walk

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Minimality.TwoSideCapacity Minimality.FiveStar
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N28.Lower.B17.FanSpan DiskCovering.N28.Lower.B17.Several
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable (L : LeafSector A) (h : C.count=17) (hn : NormalizedCover d upperRadius)
def extent (m : Nat) : Finset I:=Finset.univ.filter (fun j=>m≤j.val)

private theorem side_index (p q : I) :
    (site h L.start p,site h L.start q)∈boundary L.start L.width (A.rim.vertex L.shell) ↔
    p.val<L.width ∧ q=p+1 :=by
  let a:=L.start
  let x:=A.rim.vertex L.shell
  have xi:x∉unitBoundaryCells d:=mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem L.shell)).1)
  have pair (j : Nat) (small:j<L.width) :
      (C.owner (visit a j),C.owner (visit a (j+1)))=pairMap h a ((j:I),(j:I)+1):=by
    let u:I:=⟨j,by have:=L.five;omega⟩
    have v:(j:I)=u:=Fin.ext (Nat.mod_eq_of_lt u.isLt)
    have hu : visit a j = rotate h a u := DiskCovering.N28.Lower.B17.FanSpan.visit_rotate h a u
    rw [visit_succ, hu, DiskCovering.N28.Lower.B17.FanSpan.rotate_next, v]
    rfl
  constructor
  · intro hit
    rcases Finset.mem_union.mp hit with arc|endpt
    · obtain ⟨j,jmem,eq⟩:=Finset.mem_image.mp arc
      have small:=Finset.mem_range.mp jmem
      change (C.owner (visit a j),C.owner (visit a (j+1)))=pairMap h a (p,q) at eq
      rw [pair j small] at eq
      have key:=pairInj h a eq
      have pv:((j:I):Nat)=j:=Nat.mod_eq_of_lt (by have:=L.five;omega)
      obtain ⟨p0,p1⟩:=Prod.mk.inj key
      exact ⟨by rw [←p0,pv];exact small,p1.symm.trans (congrArg (·+1) p0)⟩
    · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at endpt
      rcases endpt with eq | eq
      · have mem : site h L.start q ∈ unitBoundaryCells d := C.owner_boundary (rotate h a q)
        rw [eq.2] at mem
        exact (xi mem).elim
      · have mem : site h L.start p ∈ unitBoundaryCells d := C.owner_boundary (rotate h a p)
        rw [eq.1] at mem
        exact (xi mem).elim
  · rintro ⟨small,rfl⟩
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨p.val,Finset.mem_range.mpr small,by simpa [pairMap] using pair p.val small⟩

include hn in
/-- Reading either edge of a marked outer triangle determines on which side
of the two original radial cuts the whole triangle lies. -/
theorem row_side (j : I) (f : VoronoiFace d) (side : (site h L.start j,site h L.start (j+1))∈sides f) :
    f∈L.faces ↔ j.val<L.width :=by
  let a:=L.start
  have noRev : (site h a (j+1),site h a j)∉allEdges (Finset.univ : Finset (VoronoiFace d)) sides:=by
    have on :(site h a j,site h a (j+1))∈boundaryEdges (Finset.univ : Finset (VoronoiFace d)) sides:=by
      rw [full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
      exact Finset.mem_image.mpr ⟨DiskCovering.N28.Lower.B17.FanSpan.rotate h a j,Finset.mem_univ _,by simp [site,DiskCovering.N28.Lower.B17.FanSpan.rotate_next]⟩
    exact (Finset.mem_filter.mp on).2
  constructor
  · intro fm
    have bd:(site h a j,site h a (j+1))∈boundaryEdges L.faces sides:=by
      apply Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,fm,side⟩,?_⟩
      intro rev
      obtain ⟨g,_,e⟩:=Finset.mem_biUnion.mp rev
      exact noRev (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,e⟩)
    exact ((side_index L h j (j+1)).mp (L.edges ▸ bd)).1
  · intro tiny
    have bd:=L.edges.symm ▸ ((side_index L h j (j+1)).mpr ⟨tiny,rfl⟩)
    obtain ⟨g,gm,eg⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp bd).1
    exact directed_edge_unique hn g f _ eg side ▸ gm

include hn in
theorem not_cut_tip {i : I} (mi : i∈marks h L.start) : i.val<L.width ↔ (i+1).val<L.width:=by
  let w:=corner h L.start mi
  have first:=row_side L h hn i (pick h L.start mi).val (by rw [w.edges];simp)
  have second:=row_side L h hn (i+1) (pick h L.start mi).val (by rw [w.edges];simp [show i+1+1=i+2 by rw [add_assoc]; rfl])
  exact first.symm.trans second

include hn in
theorem no_wrap : (16:I)∉marks h L.start :=by
  intro mark
  have t:=not_cut_tip L h hn mark
  have e:(16:I)+1=0:=by decide
  rw [e] at t
  have lo:=L.two;have hi:=L.five
  have pos:(0:I).val<L.width:=by change 0<L.width;omega
  have bad:=t.mpr pos;change 16<L.width at bad;omega

include hn in
theorem no_first_tip : (↑(L.width-1):I)∉marks h L.start :=by
  intro mark
  have lo:=L.two;have hi:=L.five
  have small:L.width-1<17:=by omega
  have below:((↑(L.width-1):I):Nat)=L.width-1:=Nat.mod_eq_of_lt small
  have one:((↑(L.width-1):I)+1).val=L.width:=by
    rw [Fin.val_add,below];change (L.width-1+1)%17=L.width
    rw [Nat.mod_eq_of_lt (by omega)];omega
  have bad:=not_cut_tip L h hn mark
  rw [below,one] at bad
  omega

private theorem seam_side {j : I} (jm : j∈marks h L.start) :
    seam h L.start hn jm∈L.faces ↔ (pick h L.start jm).val∈L.faces :=by
  let v:=site h L.start
  have n:(j+2:I)≠j+1 ∧ j≠j+2+1 ∧ j≠j+2:=(by decide:∀ i:I,i+2≠i+1 ∧ i≠i+2+1 ∧ i≠i+2) j
  have skip : (v j,v (j+2))∉boundaryEdges L.faces sides:=by
    rw [L.edges,side_index];exact fun e=>n.1 e.2
  have rev : (v (j+2),v j)∉boundaryEdges L.faces sides:=by
    rw [L.edges,side_index];exact fun e=>n.2.1 e.2
  have leg:=seam_edge h L.start hn jm
  obtain ⟨_,_,u,w,_⟩:=directed_edge_owners hn _ leg
  have cu : v j∈(pick h L.start jm).val.val:=by rw [(corner h L.start jm).vertices];simp [v]
  have cw : v (j+2)∈(pick h L.start jm).val.val:=by rw [(corner h L.start jm).vertices];simp [v]
  have ne:= (labels h L.start).ne n.2.2
  exact ⟨B15.CapSeparation.no_jump hn L.faces ne skip rev u w cu cw,B15.CapSeparation.no_jump hn L.faces ne skip rev cu cw u w⟩

theorem charge_side (i : I) : charge h L.start hn i∈L.faces ↔ i.val<L.width:=by
  unfold charge
  by_cases m : i ∈ marks h L.start
  · rw [dite_eq_left m]
    exact row_side L h hn i _ (by rw [(corner h L.start m).edges]; simp)
  rw [dite_eq_right m]
  by_cases n : i-1 ∈ marks h L.start
  · rw [dite_eq_left n]
    have j := row_side L h hn (i-1) (pick h L.start n).val (by
      rw [(corner h L.start n).edges]; simp)
    have positions := not_cut_tip L h hn n
    rw [sub_add_cancel] at positions
    exact (seam_side L h hn n).trans (j.trans positions)
  · rw [dite_eq_right n]
    exact row_side L h hn i _ (by
      simpa [site, DiskCovering.N28.Lower.B17.FanSpan.rotate_next] using DiskCovering.N28.Lower.B17.FourCut.row_edge hn (DiskCovering.N28.Lower.B17.FanSpan.rotate h L.start i))
end
end DiskCovering.N28.Lower.B17.Sectors
