module

public import DiskCovering.N23.Lower.Geometry.NNGeometry
public import DiskCovering.N23.Lower.Geometry.EarChordDistance
public import DiskCovering.Energy.SupportCapacity.SupportCircleCapacity

@[expose] public section

/-! A real rim edge followed by a real patch chord, sharing the SAME
shallow point. The rim's original outside witness is inserted into the
signed path. A positive half-plane for the witness, the common shallow
point and the far patch endpoint is produced by a squared-distance
identity; no principal-angle lift is assumed.

This is a geometric capacity kernel. It is not a claim of joint
concavity or an exclusion of the remaining C7 parent.
-/
namespace DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry
open Root (U U_pos)
open DiskCovering.Geometry.Basic (dot dot_comm dot_self length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqDist_eq sqNorm vadd vsmul vsub)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Geometry.EarChordDistance
noncomputable section

/-- If A lies in the radius-r circle about E, D is within 2r of A,
and the actual radii satisfy |E|>2r and |D|>r, all of E,A,D lie in one
strict half-plane through the origin. The explicit axis is
|D| E + |E| D; the proof never divides by either point radius.
-/
theorem shared_endpoint_halfPlane {r : ℝ} (hr : 0<r) {E A D : Point}
    (hE : 2*r<length E) (hD : r<length D)
    (hEA : sqDist E A≤r^2) (hAD : sqDist A D≤(2*r)^2) :
    ∃w : Point,0<dot w E ∧ 0<dot w A ∧ 0<dot w D := by
  let L:=length E
  let B:=length D
  let w:=vadd (vsmul B E) (vsmul L D)
  have hL : 0<L:=by dsimp only [L];linarith only [hE,hr]
  have hB : 0<B:=by dsimp only [B];linarith only [hD,hr]
  have hAnear : length (vsub E A)≤r:=length_le_of_sq_le hr.le hEA
  have hAlower : L-r≤length A:=length_lower_of_near (le_refl (length E)) hAnear
  have hA0 : 0≤L-r:=by dsimp only [L];linarith only [hE,hr]
  have hAsq : (L-r)^2≤sqNorm A := by
    rw [←length_sq A]
    exact (sq_le_sq₀ hA0 (length_nonneg A)).mpr hAlower
  have hEeq : sqNorm E=L^2:=(length_sq E).symm
  have hDeq : sqNorm D=B^2:=(length_sq D).symm
  have hEA' : sqNorm A+L^2-2*dot E A≤r^2 := by
    rw [sqDist_eq E A,hEeq] at hEA
    linarith only [hEA]
  have hAD' : sqNorm A+B^2-2*dot D A≤4*r^2 := by
    rw [sqDist_eq A D,hDeq,dot_comm A D] at hAD
    nlinarith only [hAD]
  have axis_dot (p : Point) : dot w p=B*dot E p+L*dot D p := by
    dsimp only [w,vadd,vsmul,dot]
    ring
  have h0:=mul_le_mul_of_nonneg_left hEA' hB.le
  have h1:=mul_le_mul_of_nonneg_left hAD' hL.le
  have h2:=mul_le_mul_of_nonneg_left hAsq (add_nonneg hL.le hB.le)
  have hpay : L*((L+B-r)^2-4*r^2)≤2*dot w A := by
    rw [axis_dot]
    nlinarith only [h0,h1,h2]
  have hsum : 2*r<L+B-r := by
    dsimp only [L,B]
    linarith only [hE,hD]
  have hsquare : 0<(L+B-r)^2-4*r^2 := by
    have hh:=mul_pos (sub_pos.mpr hsum)
      (show 0<L+B-r+2*r by linarith only [hsum,hr])
    nlinarith only [hh]
  have hwA : 0<dot w A := by
    have hh:=mul_pos hL hsquare
    linarith only [hh,hpay]
  have hnorm : sqNorm w=2*L*B*(L*B+dot E D) := by
    calc
      sqNorm w=B^2*sqNorm E+L^2*sqNorm D+2*B*L*dot E D := by
        dsimp only [w,vadd,vsmul,sqNorm,dot]
        ring
      _=2*L*B*(L*B+dot E D) := by rw [hEeq,hDeq];ring
  have hpositive : 0<L*B+dot E D := by
    have hw:=DiskCovering.Geometry.Basic.SignedAngle.norm_pos_of_dot_pos hwA
    rw [hnorm] at hw
    by_contra! hn
    have hm:=mul_nonpos_of_nonneg_of_nonpos
      (show 0≤2*L*B by positivity) hn
    linarith only [hw,hm]
  have hwE : dot w E=L*(L*B+dot E D) := by
    rw [axis_dot,dot_self,hEeq,dot_comm D E]
    ring
  have hwD : dot w D=B*(L*B+dot E D) := by
    rw [axis_dot,dot_self,hDeq]
    ring
  exact ⟨w,by rw [hwE];exact mul_pos hL hpositive,
    hwA,by rw [hwD];exact mul_pos hB hpositive⟩

/-- Insert the SAME actual outside witness into the two-edge signed
path. Even if the two original turns sum to more than half a turn,
both insertion identities remain true; they use proved half-planes.
-/
theorem shared_endpoint_turn_identity {r : ℝ} (hr : 0<r) {E Y A D : Point}
    (hE : 2*r<length E) (hD : r<length D)
    (hEY : sqDist E Y≤r^2) (hEA : sqDist E A≤r^2)
    (hAD : sqDist A D≤(2*r)^2) :
    DiskCovering.Geometry.Basic.SignedAngle.turn Y A+DiskCovering.Geometry.Basic.SignedAngle.turn A D=
      DiskCovering.Geometry.Basic.SignedAngle.turn Y E+DiskCovering.Geometry.Basic.SignedAngle.turn E D := by
  have hrE : r<length E:=by linarith only [hE,hr]
  have hEYdot:=DiskCovering.N23.Lower.Geometry.NNGeometry.owner_dot_positive hr.le hrE hEY
  have hEAdot:=DiskCovering.N23.Lower.Geometry.NNGeometry.owner_dot_positive hr.le hrE hEA
  have hEself : 0<dot E E := by
    rw [dot_self]
    exact DiskCovering.Geometry.Basic.SignedAngle.norm_pos_of_dot_pos hEAdot
  have hnormal:=DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane hEYdot hEself hEAdot
  obtain ⟨w,hwE,hwA,hwD⟩:=shared_endpoint_halfPlane hr hE hD hEA hAD
  have hpatch:=DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane hwE hwA hwD
  linarith only [hnormal,hpatch]

/-- The original common point supplies the 3r witness-to-endpoint
chord. All radial lower bounds concern those SAME two physical points.
-/
theorem shared_endpoint_turn_bound {r L B : ℝ} (hr : 0<r)
    (hL : 2<L) (hB : 1<B) {E Y A D : Point}
    (hE : r*L≤length E) (hD : r*B≤length D)
    (hEY : sqDist E Y≤r^2) (hEA : sqDist E A≤r^2)
    (hAD : sqDist A D≤(2*r)^2) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn Y A+DiskCovering.Geometry.Basic.SignedAngle.turn A D|≤
      Real.arcsin (1/L)/(2*Real.pi)+radialChordAngle L B 3/(2*Real.pi) := by
  have hL0 : 0<L:=by linarith only [hL]
  have hB0 : 0<B:=by linarith only [hB]
  have hEfar : 2*r<length E := by
    have hh:=mul_lt_mul_of_pos_left hL hr
    nlinarith only [hh,hE]
  have hDfar : r<length D := by
    have hh:=mul_lt_mul_of_pos_left hB hr
    nlinarith only [hh,hD]
  have hAE : edgeLength E A≤r:=length_le_of_sq_le hr.le hEA
  have hAD' : edgeLength A D≤2*r:=
    length_le_of_sq_le (by positivity) hAD
  have hED : edgeLength E D≤3*r := by
    have hh:=length_vsub_triangle E A D
    change edgeLength E D≤edgeLength E A+edgeLength A D at hh
    linarith only [hh,hAE,hAD']
  have hcenter:=disk_center_view_bound hr.le
    (show r<r*L by
      have hh:=mul_lt_mul_of_pos_left (show 1<L by linarith only [hL]) hr
      simpa only [mul_one] using hh) hE hEY
  have hratio : r/(r*L)=1/L := by field_simp [hr.ne',hL0.ne']
  rw [hratio] at hcenter
  have hangle:=angle_le_radialChordAngle (mul_pos hr hL0) (mul_pos hr hB0) hE hD hED
  rw [show 3*r=r*3 by ring,radialChordAngle_scale hr hL0 hB0] at hangle
  have hview : viewShare E D≤radialChordAngle L B 3/(2*Real.pi) :=
    div_le_div_of_nonneg_right hangle (by positivity)
  rw [shared_endpoint_turn_identity hr hEfar hDfar hEY hEA hAD]
  have habs:=abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn Y E) (DiskCovering.Geometry.Basic.SignedAngle.turn E D)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.VectorAngle.angle_symm Y E] at habs
  change |DiskCovering.Geometry.Basic.SignedAngle.turn Y E+DiskCovering.Geometry.Basic.SignedAngle.turn E D|≤viewShare E Y+viewShare E D at habs
  exact habs.trans (add_le_add hcenter hview)

/-- The actual N23 physical arcs remain the unique radial variables.
The arcs may be endpoints of their closed physical intervals.
-/
def capacity (a b : ℝ) : ℝ :=
  Real.arcsin (1/(radialT U a-1))/(2*Real.pi)+
    radialChordAngle (radialT U a-1) (radialT U b-2) 3/(2*Real.pi)

theorem physical_turn_bound {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    {E Y A D : Point}
    (hE : U*(radialT U a-1)≤length E)
    (hD : U*(radialT U b-2)≤length D)
    (hEY : sqDist E Y≤U^2) (hEA : sqDist E A≤U^2)
    (hAD : sqDist A D≤(2*U)^2) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn Y A+DiskCovering.Geometry.Basic.SignedAngle.turn A D|≤capacity a b := by
  have hta:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have htb:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.2.1
  exact shared_endpoint_turn_bound U_pos (by linarith only [hta])
    (by linarith only [htb]) hE hD hEY hEA hAD

end
end DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry
