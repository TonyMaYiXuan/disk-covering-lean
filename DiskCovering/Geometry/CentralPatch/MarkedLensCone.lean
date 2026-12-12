module

public import DiskCovering.Geometry.Rod.AngularSegment
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-!
A support-half-plane proof for the marked two-face lens.

After scaling the physical radius to one and rotating the owner to (d,0),
the witnesses belong to D(0,2) intersect D((d,0),1).  The intersection point
(a,b) determines two unit normals.  Their nonnegative combination supports
the entire lens at value -1, and adding a unit disk gives a directional cone.
This proof treats the degenerate d=3 endpoint directly; it uses no sampled
maximization, derivative oracle, or unproved lens-envelope premise.
-/

namespace DiskCovering.Geometry.CentralPatch.MarkedLensCone
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le sqNorm vsub)

open Wheel.PolarChordDistance Wheel.RelativeBoundaryAngle DiskCovering.Geometry.CentralPatch.DiskRayCone DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

def coneCos (a b : ℝ) : ℝ := (Real.sqrt 3*a-b)/4
def coneSin (a b : ℝ) : ℝ := (Real.sqrt 3*b+a)/4

theorem sqrt_three_bounds : (5/3 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  have hn := Real.sqrt_nonneg (3 : ℝ)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor <;> nlinarith

theorem intersection_bounds {d a b : ℝ}
    (hd : 11/4 ≤ d) (hd' : d ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcircle : a^2+b^2=4) (hintersection : 2*d*a=d^2+3) :
    19/10 ≤ a ∧ a ≤ 2 ∧ b ≤ 2/3 ∧ 0 < coneCos a b ∧ 0 < coneSin a b := by
  have hd0 : 0 < d := by linarith
  have hproduct : 0 ≤ (d-11/4)*(d-21/20) :=
    mul_nonneg (by linarith) (by linarith)
  have ha19 : 19/10 ≤ a := by
    by_contra! hbad
    have hmul := mul_lt_mul_of_pos_left hbad (by positivity : 0 < 2*d)
    nlinarith
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg b]
  have hb23 : b ≤ 2/3 := by nlinarith
  have hk := sqrt_three_bounds
  have hmul := mul_le_mul hk.1 ha19 (by norm_num : (0 : ℝ) ≤ 19/10)
    (Real.sqrt_nonneg (3 : ℝ))
  refine ⟨ha19,ha2,hb23,?_,?_⟩
  · dsimp [coneCos]
    linarith
  · dsimp [coneSin]
    have hp : 0 ≤ Real.sqrt 3*b := mul_nonneg (Real.sqrt_nonneg _) hb
    linarith

theorem cone_unit {a b : ℝ} (hcircle : a^2+b^2=4) :
    (coneCos a b)^2+(coneSin a b)^2=1 := by
  have hk := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    _ = ((Real.sqrt 3)^2+1)*(a^2+b^2)/16 := by dsimp [coneCos,coneSin]; ring
    _ = 1 := by rw [hk,hcircle]; norm_num

theorem support_multiplier_nonneg {d a b : ℝ}
    (hd : 11/4 ≤ d) (hd' : d ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcircle : a^2+b^2=4) (hintersection : 2*d*a=d^2+3) :
    0 ≤ d*coneCos a b-Real.sqrt 3 := by
  have hbounds := intersection_bounds hd hd' ha hb hcircle hintersection
  have hk := sqrt_three_bounds
  have hd0 : 0 ≤ d := by linarith
  have hda : 41/32 ≤ d*a-4 := by nlinarith
  have hprod := mul_le_mul hk.1 hda (by norm_num : (0 : ℝ) ≤ 41/32)
    (Real.sqrt_nonneg (3 : ℝ))
  have hdb : d*b ≤ 2 := by
    have hh := mul_le_mul hd' hbounds.2.2.1 hb (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith
  have hid : 4*(d*coneCos a b-Real.sqrt 3)=
      Real.sqrt 3*(d*a-4)-d*b := by dsimp [coneCos]; ring
  linarith

theorem upper_support {d a b : ℝ} {w : Point}
    (hd : 11/4 ≤ d) (hd' : d ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcircle : a^2+b^2=4) (hintersection : 2*d*a=d^2+3)
    (hw0 : sqNorm w ≤ 4) (hwO : sqDist w (d,0) ≤ 1) :
    -(coneSin a b)*w.1+coneCos a b*w.2 ≤ -1 := by
  have hbounds := intersection_bounds hd hd' ha hb hcircle hintersection
  have hd0 : 0 < d := by linarith
  by_cases hb0 : b=0
  · have ha2 : a=2 := by rw [hb0] at hcircle; nlinarith
    have hd3 : d=3 := by rw [ha2] at hintersection; nlinarith
    have hx : w.1=2 := by
      dsimp [sqNorm] at hw0
      dsimp [sqDist] at hwO
      rw [hd3] at hwO
      nlinarith [sq_nonneg w.2]
    have hy : w.2=0 := by dsimp [sqNorm] at hw0; rw [hx] at hw0; nlinarith
    norm_num [ha2,hb0,hx,hy,coneSin,coneCos]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let v : Point := (a,b)
    let O : Point := (d,0)
    let A : ℝ := d*coneCos a b-Real.sqrt 3
    have hA : 0 ≤ A := support_multiplier_nonneg hd hd' ha hb hcircle hintersection
    have hv : length v=2 := by
      unfold length
      change Real.sqrt (a^2+b^2)=2
      rw [hcircle]
      norm_num
    have hvO : length (vsub v O)=1 := by
      have hs : sqNorm (vsub v O)=1 := by
        dsimp [sqNorm,vsub,v,O]
        nlinarith
      simp [length,hs]
    have hw : length w ≤ 2 := length_le_of_sq_le (by norm_num)
      (by simpa only [show (2 : ℝ)^2 = 4 by norm_num] using hw0)
    have hw' : length (vsub w O) ≤ 1 :=
      length_le_of_sq_le (by norm_num) (by simpa [sqNorm, vsub, sqDist, O] using hwO)
    have hleft : dot v w ≤ 4 := by
      have h := dot_le_length_mul v w
      rw [hv] at h
      linarith
    have hright : dot (vsub v O) (vsub w O) ≤ 1 := by
      have h := dot_le_length_mul (vsub v O) (vsub w O)
      rw [hvO,one_mul] at h
      exact h.trans hw'
    have hsum : A*(dot v w-4)+Real.sqrt 3*(dot (vsub v O) (vsub w O)-1) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA (by linarith))
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by linarith))
    have hid : A*(dot v w-4)+Real.sqrt 3*(dot (vsub v O) (vsub w O)-1)=
        d*b*(-coneSin a b*w.1+coneCos a b*w.2+1) := by
      have he : A*(dot v w-4)+Real.sqrt 3*(dot (vsub v O) (vsub w O)-1)-
          d*b*(-coneSin a b*w.1+coneCos a b*w.2+1)=
          Real.sqrt 3*d*w.1*(a^2+b^2-4)/4 +
            Real.sqrt 3*(d^2+3-2*d*a) := by
        dsimp [A,v,O,dot,vsub,coneSin,coneCos]
        ring
      rw [hcircle,hintersection] at he
      nlinarith
    rw [hid] at hsum
    have hdb : 0 < d*b := mul_pos hd0 hbpos
    have hh : -coneSin a b*w.1+coneCos a b*w.2+1 ≤ 0 := by
      by_contra! hbad
      have hp := mul_pos hdb hbad
      linarith
    linarith

/-- Every unit disk centered anywhere in the same marked lens lies in
both tangent half-planes.  In particular both actual face witnesses may
be different; their common owner and origin-covering vertex are retained. -/
theorem lens_direction_wedge {d a b : ℝ} {w p : Point}
    (hd : 11/4 ≤ d) (hd' : d ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcircle : a^2+b^2=4) (hintersection : 2*d*a=d^2+3)
    (hw0 : sqNorm w ≤ 4) (hwO : sqDist w (d,0) ≤ 1)
    (hpw : sqDist p w ≤ 1) :
    0 < p.1 ∧ coneCos a b*|p.2| ≤ coneSin a b*p.1 := by
  have hupper := upper_support hd hd' ha hb hcircle hintersection hw0 hwO
  have hlower : -coneSin a b*w.1-coneCos a b*w.2 ≤ -1 := by
    have hw0' : sqNorm (w.1,-w.2) ≤ 4 := by simpa [sqNorm] using hw0
    have hwO' : sqDist (w.1,-w.2) (d,0) ≤ 1 := by simpa [sqDist] using hwO
    have h := upper_support hd hd' ha hb hcircle hintersection hw0' hwO'
    simpa only [Prod.fst,Prod.snd,mul_neg,sub_eq_add_neg] using h
  have hn := cone_unit hcircle
  have hdist : length (vsub p w) ≤ 1 :=
    length_le_of_sq_le (by norm_num) (by simpa [sqNorm, vsub, sqDist] using hpw)
  have hnormal (sign : ℝ) (hsign : sign^2=1) :
      dot (vsub p w) (-coneSin a b,sign*coneCos a b) ≤ 1 := by
    have hlen : length (-coneSin a b,sign*coneCos a b)=1 := by
      have hs : sqNorm (-coneSin a b,sign*coneCos a b)=1 := by
        dsimp [sqNorm]
        nlinarith [congrArg (fun z : ℝ => z*(coneCos a b)^2) hsign]
      simp [length,hs]
    have hh := dot_le_length_mul (vsub p w) (-coneSin a b,sign*coneCos a b)
    rw [hlen,mul_one] at hh
    exact hh.trans hdist
  have hpup := hnormal 1 (by norm_num)
  have hplo := hnormal (-1) (by norm_num)
  dsimp [dot,vsub] at hpup hplo
  have hwO' : sqDist (d,0) w ≤ 1 := by
    have he : sqDist (d,0) w=sqDist w (d,0) := by dsimp [sqDist]; ring
    rwa [he]
  have hpO : sqDist p (d,0) ≤ 4 := by
    simpa using Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      (r := (1 : ℝ)) (by simpa using hpw) (by simpa using hwO')
  have hpx : 0 < p.1 := by
    dsimp [sqDist] at hpO
    by_contra! hbad
    have hprod : d*p.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hbad
    nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  refine ⟨hpx,?_⟩
  rcases le_total 0 p.2 with hpy | hpy
  · rw [abs_of_nonneg hpy]
    nlinarith
  · rw [abs_of_nonpos hpy]
    nlinarith

end
end DiskCovering.Geometry.CentralPatch.MarkedLensCone
