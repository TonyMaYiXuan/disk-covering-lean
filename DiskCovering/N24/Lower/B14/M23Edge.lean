module

public import DiskCovering.N24.Lower.B14.ActualLayers
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.Geometry.Circle.CircleTriangleSine

@[expose] public section

namespace DiskCovering.N24.Lower.B14.M23Edge
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross dot length length_sq sqDist_pos sqNorm vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

/-- Half the true owner chord, its signed perpendicular distance to the origin,
and the perpendicular displacement from its midpoint to the genuine switch.
Distances here are divided by the fixed comparison radius. -/
structure Frame (Q : ℝ) (a b : Point) where
  v : ℝ
  t : ℝ
  h : ℝ
  v_pos : 0<v
  t_pos : 0<t
  h_pos : 0<h
  ball : v^2+t^2≤1
  maximum : h+t≤Q
  wall : v^2≤h*t
  cross_eq : cross a b=2*v*h
  dot_eq : dot a b=Q^2-2*t*h-t^2-v^2
  chord_eq : sqDist a b=4*v^2

theorem physical_frame {a b w : Point} {Q s : ℝ} (hQ : 0<Q) (hS : s≤1) (hneq : a≠b)
    (hunit : sqNorm w=Q^2) (ha : sqDist w a=s) (hb : sqDist w b=s)
    (hwa : sqNorm a+s ≤ Q^2) (hwb : sqNorm b+s ≤ Q^2)
    (hor : 0<cross w (vsub b a)) : Nonempty (Frame Q a b) := by
  let m : Point := ((a.1+b.1)/2,(a.2+b.2)/2)
  let d : Point := ((b.1-a.1)/2,(b.2-a.2)/2)
  let x := vsub w m
  let v := length d
  let h := cross m d/v
  let t := cross x d/v
  have v2 : v^2=sqNorm d := length_sq _
  have vp : 0<v := by
    apply Real.sqrt_pos.mpr
    by_contra! hh
    have za : d.1=0 := by dsimp [sqNorm] at hh; nlinarith [sq_nonneg d.2,sq_nonneg d.1]
    have zb : d.2=0 := by dsimp [sqNorm] at hh; nlinarith [sq_nonneg d.1,sq_nonneg d.2]
    dsimp [d] at za zb
    exact hneq (Prod.ext (by linarith) (by linarith))
  have ortho : dot x d=0 := by dsimp [x,m,d,dot,vsub,sqDist] at *; linarith only [ha,hb]
  have lens : sqNorm d+sqNorm x=s := by
    dsimp [x,m,d,sqNorm,sqDist,vsub] at *; nlinarith only [ha,hb]
  have t2 : t^2=sqNorm x := by
    dsimp only [t]
    field_simp [vp.ne']
    have hh := DiskCovering.Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq x d
    rw [ortho] at hh
    nlinarith only [hh,congrArg (fun z : ℝ => sqNorm x*z) v2]
  have ht : h*t=dot m x := by
    dsimp only [h,t]
    field_simp [vp.ne']
    have id : cross m d*cross x d+dot m d*dot x d=sqNorm d*dot m x := by
      dsimp [cross,dot,sqNorm]; ring
    rw [ortho,mul_zero,add_zero] at id
    nlinarith only [id,congrArg (fun z : ℝ => z*dot m x) v2]
  have wdot : 2*dot m x+sqNorm m+sqNorm x=Q^2 := by
    dsimp only [x,vsub,dot,sqNorm] at hunit ⊢; nlinarith only [hunit]
  have wa : 2*sqNorm m+2*sqNorm d=sqNorm a+sqNorm b := by dsimp [m,d,sqNorm]; ring
  have wall : v^2≤h*t := by nlinarith only [v2,ht,lens,wa,hwa,hwb,wdot]
  have diag (z : Point) : cross z d = (cross z d/v)*v := by field_simp [vp.ne']
  have hs : (h+t)*v=cross w d := by
    rw [add_mul,←diag m,←diag x]
    dsimp [x,cross,vsub]; ring
  have orient : 0<cross w d := by
    dsimp [cross,d,vsub] at hor ⊢; linarith
  have sPos : 0<h+t := (mul_pos_iff_of_pos_right vp).mp (hs.symm ▸ orient)
  have htpos : 0<h*t := (sq_pos_of_pos vp).trans_le wall
  have hp : 0<h := by rcases (mul_pos_iff.mp htpos) with p|p <;> linarith [p.1,p.2]
  have tp : 0<t := (mul_pos_iff_of_pos_left hp).mp htpos
  have hi : cross w d ≤ Q*v := by
    apply (sq_le_sq₀ orient.le (mul_nonneg hQ.le vp.le)).mp
    rw [mul_pow,v2,←hunit]
    nlinarith only [DiskCovering.Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq w d,sq_nonneg (dot w d)]
  have upper : h+t≤Q := by
    by_contra! high
    nlinarith only [hs,hi,mul_pos (sub_pos.mpr high) vp]
  have area : cross a b=2*v*h := by
    have hm := diag m
    have eq : cross a b=2*cross m d := by dsimp [m,d,cross]; ring
    linarith only [eq,hm,mul_comm h v]
  have edge : sqDist a b=4*v^2 := by rw [v2]; dsimp [sqDist,sqNorm,d]; ring
  have inner : dot a b=sqNorm m-sqNorm d := by dsimp [dot,sqNorm,m,d]; ring
  exact ⟨⟨v,t,h,vp,tp,hp,by linarith only [v2,t2,lens,hS],upper,wall,area,
    by nlinarith only [inner,v2,ht,t2,wdot],edge⟩⟩

def scale := (1/comparisonRadius : ℝ)

theorem actual_frame {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hr : D.rho ≤ comparisonRadius) (i : Fin D.B) :
    Nonempty (Frame scale (vsmul scale (D.center (D.boundary.owner i)))
      (vsmul scale (D.center (D.boundary.owner (D.boundary.next i))))) := by
  let a := D.center (D.boundary.owner i)
  let b := D.center (D.boundary.owner (D.boundary.next i))
  let w := D.boundary.switch i
  have hp : 0 < comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have hs : 0<scale := div_pos one_pos hp
  have hd : D.rho^2 ≤ comparisonRadius^2 := sq_le_sq' (by linarith [D.radius_nonneg]) hr
  have sw := D.boundary.switch_cells i
  have rr : sqDist w a=sqDist w b := le_antisymm (sw.1.2 _) (sw.2.2 _)
  have dd : sqDist w a ≤ D.rho^2 := cell_distance_le D.covering sw.1
  have scaled : ∀ u z, sqDist (vsmul scale u) (vsmul scale z)=scale^2*sqDist u z :=
    fun u z => DiskCovering.Geometry.CentralPatch.DiskRayCone.sqDist_smul scale u z
  have scaledNorm : ∀ u, sqNorm (vsmul scale u)=scale^2*sqNorm u := fun u => by
    dsimp [vsmul,sqNorm]; ring
  have hseven := D.boundary.seven_le_count D.normalizedCover D.rho_half
  have ta : a≠b := D.distinct.ne (D.boundary.neighbor_labels_ne (by omega) i)
  have distpos : 0<sqDist a b := sqDist_pos ta
  apply physical_frame (w:=vsmul scale w) (s:=scale^2*sqDist w a) hs
  · have hcomp := mul_le_mul_of_nonneg_left (dd.trans hd) (sq_nonneg scale)
    convert hcomp using 1
    unfold scale
    field_simp [hp.ne']
  · intro h
    have h0 := congrArg (fun z => sqDist (vsmul scale a) z) h
    rw [scaled,scaled] at h0
    have eq : sqDist a a=0 := by simp [sqDist]
    nlinarith only [h0,eq,mul_pos (sq_pos_of_pos hs) distpos]
  · rw [scaledNorm,D.boundary.switch_unit,mul_one]
  · exact scaled _ _
  · rw [scaled,← rr]
  · rw [scaledNorm,←mul_add]
    apply (mul_le_mul_of_nonneg_left (show sqNorm a+sqDist w a≤1 by linarith [D.radial_wall (D.boundary.owner i)]) (sq_nonneg scale)).trans_eq
    ring
  · rw [scaledNorm,←mul_add]
    apply (mul_le_mul_of_nonneg_left (show sqNorm b+sqDist w a≤1 by linarith [D.radial_wall (D.boundary.owner (D.boundary.next i))]) (sq_nonneg scale)).trans_eq
    ring
  · have hh := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.switch_cross_negative D.boundary D.normalizedCover D.rho_half i
    change cross (vsub b a) w < 0 at hh
    change 0 < cross (vsmul scale w) (vsub (vsmul scale b) (vsmul scale a))
    have e : cross (vsmul scale w) (vsub (vsmul scale b) (vsmul scale a)) =
        scale^2*(-cross (vsub b a) w) := by dsimp [vsmul,vsub,cross]; ring
    rw [e]; exact mul_pos (sq_pos_of_pos hs) (neg_pos.mpr hh)

end
end DiskCovering.N24.Lower.B14.M23Edge
