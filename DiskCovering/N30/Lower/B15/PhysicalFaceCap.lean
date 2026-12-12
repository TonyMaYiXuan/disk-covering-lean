module

public import DiskCovering.N30.Lower.B15.FourPointCap
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PhysicalFaceCap
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross dot sqDist_pos sqNorm vsub)
open Geometry.Rod (orient orient_cyclic)

open Geometry.UnitDiskVoronoi Geometry.Radial.BoundaryFaceOrientation

noncomputable section
variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def owner (i : Fin D.B) := D.center (D.boundary.owner i)

private theorem different (i : Fin D.B) : owner D i≠owner D (D.boundary.next i) :=
  D.distinct.ne (D.boundary.neighbor_labels_ne (by
    have h:=D.boundary.seven_le_count D.normalizedCover D.rho_half
    omega) i)

private theorem swap_dist (a b : Point) : sqDist a b=sqDist b a := by dsimp [sqDist]; ring

/-- The switch is strictly outside the directed physical chord between its two
consecutive owners. This also applies to switches with unsaturated legs. -/
theorem switch_outside (i : Fin D.B) :
    orient (owner D i) (owner D (D.boundary.next i)) (D.boundary.switch i)<0 := by
  let a:=owner D i
  let b:=owner D (D.boundary.next i)
  let q:=D.boundary.switch i
  let d:=vsub b a
  let m : Point := ((a.1+b.1)/2,(a.2+b.2)/2)
  let t:=vsub q m
  have hcells:=D.boundary.switch_cells i
  have htie : sqDist q a=sqDist q b :=
    le_antisymm (hcells.1.2 _) (hcells.2.2 _)
  have horth : dot d t=0 := by
    dsimp [d,t,m,dot,vsub,sqDist] at htie ⊢
    linear_combination htie/2
  have ha : sqNorm a<1 := (D.radial_wall _).trans_le (by linarith [sq_nonneg D.rho])
  have hb : sqNorm b<1 := (D.radial_wall _).trans_le (by linarith [sq_nonneg D.rho])
  have hunit : sqNorm q=1 := D.boundary.switch_unit i
  have hid : 4*dot q t=2*sqNorm q-sqNorm a-sqNorm b+sqDist q a+sqDist q b := by
    dsimp [t,m,vsub,dot,sqNorm,sqDist]; ring
  have nn (x y : Point) : 0≤sqDist x y := by unfold sqDist; positivity
  have hout : 0<dot q t := by linarith only [ha,hb,hunit,hid,nn q a,nn q b]
  have hp : 0<sqNorm d := sqDist_pos (different D i).symm
  have he : cross d q*cross d t = sqNorm d*dot q t-dot d q*dot d t := by
    dsimp [cross,sqNorm,dot]; ring
  rw [horth,mul_zero,sub_zero] at he
  have hcross : cross d q<0 := switch_cross_negative D.boundary D.normalizedCover D.rho_half i
  have hneg : cross d t<0 := by
    by_contra! hn
    have hprod : 0<cross d q*cross d t := by rw [he]; exact mul_pos hp hout
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hcross.le hn)) hprod
  have eq : orient a b q=cross d t := by dsimp [orient,cross,d,t,m,vsub];ring
  exact eq.trans_lt hneg

/-- On the original boundary face an active switch supplies the reflected
four-point rod at the competitor's own radius. Only one saturation is needed:
the second follows from the actual switch tie. -/
theorem active_face_rod (i : Fin D.B) (f : D.Face) (j : Fin D.m)
    (ha : D.boundary.owner i∈f.val) (hb : D.boundary.owner (D.boundary.next i)∈f.val)
    (hj : j∈f.val) (hja : j≠D.boundary.owner i) (hjb : j≠D.boundary.owner (D.boundary.next i))
    (active : sqDist (D.boundary.switch i) (owner D i)=D.rho^2) :
    sqDist (D.center j)
      ((owner D i).1+(owner D (D.boundary.next i)).1-(D.boundary.switch i).1,
       (owner D i).2+(owner D (D.boundary.next i)).2-(D.boundary.switch i).2) ≤ D.rho^2 := by
  let a:=owner D i
  let b:=owner D (D.boundary.next i)
  let c:=D.witness f
  let q:=D.boundary.switch i
  let v:=D.center j
  have hcells:=D.boundary.switch_cells i
  have ha' : sqDist a q=D.rho^2 := (swap_dist _ _).trans active
  have hb' : sqDist b q=D.rho^2 := (swap_dist _ _).trans
    ((le_antisymm (hcells.2.2 _) (hcells.1.2 _)).trans active)
  have wa:=D.witness_nearest f ha
  have wb:=D.witness_nearest f hb
  have wj:=D.witness_nearest f hj
  have wab : sqDist b c=sqDist a c := (swap_dist _ _).trans
    ((le_antisymm (wb.2 _) (wa.2 _)).trans (swap_dist _ _))
  have wbj : sqDist b c=sqDist v c := (swap_dist _ _).trans
    ((le_antisymm (wb.2 _) (wj.2 _)).trans (swap_dist _ _))
  have wr : sqDist b c≤D.rho^2 := (swap_dist _ _).le.trans (D.witness_rods f hb)
  have hv : 0≤orient b v a := by
    rw [←orient_cyclic a b v]
    exact (boundary_face_third_left D.boundary D.normalizedCover D.rho_half i f ha hb hj hja hjb).le
  have hq : orient b q a≤0 := by
    rw [←orient_cyclic a b q]
    exact (switch_outside D i).le
  have rod := four_point_cap (sqDist_pos (different D i)) hb' ha' wab wbj wr hv hq
  change sqDist v (a.1+b.1-q.1,a.2+b.2-q.2) ≤ _
  change sqDist v (b.1 + a.1 - q.1, b.2 + a.2 - q.2) ≤ _ at rod
  simpa only [add_comm b.1 a.1, add_comm b.2 a.2] using rod

end
end DiskCovering.N30.Lower.B15.PhysicalFaceCap
