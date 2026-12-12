module

public import DiskCovering.Geometry.Basic.PrincipalAngleLift
public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle



@[expose] public section

/-! One common reflection, rotation and positive scaling preserve all
physical distances.  A reflection reverses principal turns when the actual
endpoint angle is strictly below pi; this explicit condition rules out the
antipodal branch ambiguity. -/

namespace DiskCovering.Geometry.Basic.OrthogonalPhase

open DiskCovering.Geometry.Basic.SignedAngle DiskCovering.Geometry.Basic.VectorAngle Wheel.PolarChordDistance FiniteComplex.FiniteSectorPacking
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

def reflect (p : Point) : Point := (p.1,-p.2)
def reflected (b : Bool) (p : Point) : Point := if b then reflect p else p
def orientation (b : Bool) : ℝ := if b then -1 else 1

theorem reflect_norm (p : Point) : sqNorm (reflect p)=sqNorm p := by
  unfold reflect sqNorm
  ring

theorem reflect_distance (p q : Point) : sqDist (reflect p) (reflect q)=sqDist p q := by
  unfold reflect sqDist
  ring

theorem reflect_dot (p q : Point) : dot (reflect p) (reflect q)=dot p q := by
  unfold reflect dot
  ring

theorem reflect_cross (p q : Point) : cross (reflect p) (reflect q)= -cross p q := by
  unfold reflect cross
  ring

theorem reflect_length (p : Point) : length (reflect p)=length p := by
  unfold length
  rw [reflect_norm]

theorem reflected_length (b : Bool) (p : Point) : length (reflected b p)=length p := by
  cases b <;> simp [reflected,reflect_length]

theorem reflected_distance (b : Bool) (p q : Point) :
    sqDist (reflected b p) (reflected b q)=sqDist p q := by
  cases b <;> simp [reflected,reflect_distance]

theorem reflected_length_sub (b : Bool) (p q : Point) :
    length (vsub (reflected b p) (reflected b q))=length (vsub p q) := by
  change Real.sqrt (sqDist (reflected b p) (reflected b q))=Real.sqrt (sqDist p q)
  rw [reflected_distance]

theorem reflect_angle (p q : Point) : angle (reflect p) (reflect q)=angle p q := by
  unfold angle
  rw [reflect_dot,reflect_length,reflect_length]

private theorem angle_zero_of_cross_zero {p q : Point}
    (hp : 0<length p) (hq : 0<length q)
    (hπ : angle p q<Real.pi) (hx : cross p q=0) : angle p q=0 := by
  have hnon:=(angle_mem_Icc p q).1
  by_contra hn
  have ha : 0<angle p q := lt_of_le_of_ne hnon (Ne.symm hn)
  have hs:=Real.sin_pos_of_pos_of_lt_pi ha hπ
  have hh:=cross_eq_of_nonneg (show 0≤cross p q by rw [hx])
  have hpos:=mul_pos (mul_pos hp hq) hs
  rw [←hh,hx] at hpos
  exact (lt_irrefl 0) hpos

theorem reflect_value {p q : Point} (hp : 0<length p) (hq : 0<length q)
    (hπ : angle p q<Real.pi) :
    DiskCovering.Geometry.Basic.SignedAngle.value (reflect p) (reflect q)= -DiskCovering.Geometry.Basic.SignedAngle.value p q := by
  unfold DiskCovering.Geometry.Basic.SignedAngle.value
  rw [reflect_cross,reflect_angle]
  by_cases hx : 0<cross p q
  · rw [ite_eq_left hx.le,ite_eq_right (by linarith : ¬0≤-cross p q)]
  · by_cases hz : cross p q=0
    · rw [angle_zero_of_cross_zero hp hq hπ hz]
      simp
    · have hx' : cross p q<0 := lt_of_le_of_ne (le_of_not_gt hx) hz
      rw [ite_eq_right (by linarith : ¬0≤cross p q),ite_eq_left (by linarith : 0≤-cross p q)]
      ring

theorem reflected_turn (b : Bool) {p q : Point}
    (hp : 0<length p) (hq : 0<length q) (hπ : angle p q<Real.pi) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (reflected b p) (reflected b q)=
      orientation b*DiskCovering.Geometry.Basic.SignedAngle.turn p q := by
  cases b
  · simp [reflected,orientation]
  · simp only [reflected,orientation,ite_true,neg_one_mul,DiskCovering.Geometry.Basic.SignedAngle.turn,
      reflect_value hp hq hπ,neg_div]

theorem scale_length {s : ℝ} (hs : 0≤s) (p : Point) :
    length (vsmul s p)=s*length p := by
  have hsq : (length (vsmul s p))^2=(s*length p)^2 := by
    rw [mul_pow,length_sq,length_sq]
    unfold sqNorm vsmul
    ring
  have hp:=mul_nonneg hs (length_nonneg p)
  nlinarith [length_nonneg (vsmul s p)]

theorem scale_dot (s : ℝ) (p q : Point) :
    dot (vsmul s p) (vsmul s q)=s^2*dot p q := by
  unfold dot vsmul
  ring

theorem scale_cross (s : ℝ) (p q : Point) :
    cross (vsmul s p) (vsmul s q)=s^2*cross p q := by
  unfold cross vsmul
  ring

theorem scale_angle {s : ℝ} (hs : 0<s) (p q : Point) :
    angle (vsmul s p) (vsmul s q)=angle p q := by
  unfold angle
  rw [scale_dot,scale_length hs.le,scale_length hs.le]
  have he : (s*length p)*(s*length q)=s^2*(length p*length q) := by ring
  rw [he,mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]

theorem scale_turn {s : ℝ} (hs : 0<s) (p q : Point) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (vsmul s p) (vsmul s q)=DiskCovering.Geometry.Basic.SignedAngle.turn p q := by
  unfold DiskCovering.Geometry.Basic.SignedAngle.turn DiskCovering.Geometry.Basic.SignedAngle.value
  rw [scale_cross,scale_angle hs]
  have he : 0≤s^2*cross p q ↔ 0≤cross p q := mul_nonneg_iff_of_pos_left (sq_pos_of_pos hs)
  simp only [he]

theorem rotation_turn (t : ℝ) (p q : Point) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (rotatePoint t p) (rotatePoint t q)=DiskCovering.Geometry.Basic.SignedAngle.turn p q := by
  change DiskCovering.Geometry.Basic.SignedAngle.turn ((DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation t).apply p)
    ((DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation t).apply q)=DiskCovering.Geometry.Basic.SignedAngle.turn p q
  simp only [DiskCovering.Geometry.Basic.SignedAngle.turn,DiskCovering.Geometry.Basic.SignedAngle.rotation_value]

theorem rotation_angle (t : ℝ) (p q : Point) :
    angle (rotatePoint t p) (rotatePoint t q)=angle p q := by
  change angle ((DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation t).apply p)
    ((DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation t).apply q)=angle p q
  exact DiskCovering.Geometry.Basic.SignedAngle.rotation_angle _ _ _

theorem rotation_length (t : ℝ) (p : Point) : length (rotatePoint t p)=length p := by
  change length ((DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation t).apply p)=length p
  simp only [length,DiskCovering.Geometry.Basic.Rotation.sqNorm_apply]

theorem rotation_comp (s t : ℝ) (p : Point) :
    rotatePoint s (rotatePoint t p)=rotatePoint (s+t) p := by
  apply Prod.ext <;>
    simp only [rotatePoint,mul_add,Real.cos_add,Real.sin_add] <;> ring

theorem rotation_scale (t s : ℝ) (p : Point) :
    rotatePoint t (vsmul s p)=vsmul s (rotatePoint t p) := by
  apply Prod.ext <;> unfold rotatePoint vsmul <;> ring

theorem scaled_reflected_turn (b : Bool) (t : ℝ) {s : ℝ} (hs : 0<s)
    {p q : Point} (hp : 0<length p) (hq : 0<length q) (hπ : angle p q<Real.pi) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (vsmul s (rotatePoint t (reflected b p)))
      (vsmul s (rotatePoint t (reflected b q)))=
      orientation b*DiskCovering.Geometry.Basic.SignedAngle.turn p q := by
  rw [scale_turn hs,rotation_turn,reflected_turn b hp hq hπ]


end
end DiskCovering.Geometry.Basic.OrthogonalPhase
