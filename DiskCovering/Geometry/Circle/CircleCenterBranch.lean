module

public import DiskCovering.Geometry.Wheel.TouchingTwoDiskArc

@[expose] public section

/-!
Explicit continuous branches of the two radius-r
circle centers through a fixed point p and a moving unit-circle endpoint.

This is the local geometric ingredient for the footprint extremum: if an
outside endpoint is strictly less than 2r from p, the original circle can be
continued as that endpoint moves in either direction. A fixed point strictly
inside the old circle stays inside. There is no endpoint differentiability
assumption and no implicit-function or stationary-angle oracle.
-/

namespace DiskCovering.Geometry.Circle.CircleCenterBranch
open DiskCovering.Geometry.Basic (cross dot dot_comm length length_sq sqNorm vadd vsmul vsub)

open Wheel.RelativeBoundaryAngle Wheel.WheelTriangleGeometry DiskCovering.Geometry.Circle.CircleTriangleSine
noncomputable section

def midpoint (p A : Point) : Point := vsmul (1/2 : ℝ) (vadd p A)

def center (p : Point) (r sign : ℝ) (A : Point) : Point :=
  vadd (midpoint p A)
    (vsmul (sign*Real.sqrt (r^2-sqDist A p/4)/length (vsub A p))
      (quarterTurn (vsub A p)))

def coefficient (p A c : Point) : ℝ :=
  cross (vsub A p) (vsub c (midpoint p A))

def branchSign (p A c : Point) (r : ℝ) : ℝ :=
  coefficient p A c /
    (length (vsub A p)*Real.sqrt (r^2-sqDist A p/4))

theorem offset_distance (p A : Point) (k : ℝ) :
    sqDist p (vadd (midpoint p A) (vsmul k (quarterTurn (vsub A p)))) =
        (1/4+k^2)*sqDist A p ∧
      sqDist A (vadd (midpoint p A) (vsmul k (quarterTurn (vsub A p)))) =
        (1/4+k^2)*sqDist A p := by
  constructor <;> unfold sqDist midpoint vadd vsmul quarterTurn vsub <;> ring

theorem center_distances {p A : Point} {r sign : ℝ}
    (hsign : sign^2 = 1) (hD : 0 < sqDist A p) (hcap : sqDist A p ≤ 4*r^2) :
    sqDist p (center p r sign A) = r^2 ∧
      sqDist A (center p r sign A) = r^2 := by
  let D := length (vsub A p)
  let q := Real.sqrt (r^2-sqDist A p/4)
  have hD0 : 0 < D := Real.sqrt_pos.2 hD
  have hDne : D ≠ 0 := ne_of_gt hD0
  have hD2 : D^2 = sqDist A p := length_sq _
  have hq2 : q^2 = r^2-sqDist A p/4 := Real.sq_sqrt (by linarith)
  have hcoef : (1/4+(sign*q/D)^2)*sqDist A p = r^2 := by
    rw [div_pow, mul_pow, hsign, one_mul]
    calc
      _ = sqDist A p/4+q^2 := by rw [← hD2]; field_simp [hDne]
      _ = r^2 := by rw [hq2]; ring
  obtain ⟨h1,h2⟩ := offset_distance p A (sign*q/D)
  exact ⟨h1.trans hcoef,h2.trans hcoef⟩

theorem circle_offset {p A c : Point} {r : ℝ}
    (hp : sqDist p c = r^2) (hA : sqDist A c = r^2) :
    dot (vsub c (midpoint p A)) (vsub A p) = 0 ∧
      sqNorm (vsub c (midpoint p A)) = r^2-sqDist A p/4 := by
  have horth : 2*dot (vsub c (midpoint p A)) (vsub A p) =
      sqDist p c-sqDist A c := by
    unfold midpoint vsmul vadd vsub dot sqDist
    ring
  have hnorm : sqNorm (vsub c (midpoint p A)) =
      (sqDist p c+sqDist A c)/2-sqDist A p/4 := by
    unfold midpoint vsmul vadd vsub sqNorm sqDist
    ring
  rw [hp,hA] at horth hnorm
  exact ⟨by linarith, by linarith⟩

theorem coefficient_sq {p A c : Point} {r : ℝ}
    (hp : sqDist p c = r^2) (hA : sqDist A c = r^2) :
    (coefficient p A c)^2 = sqDist A p*(r^2-sqDist A p/4) := by
  obtain ⟨horth,hnorm⟩ := circle_offset hp hA
  have h := cross_sq_add_dot_sq (vsub A p) (vsub c (midpoint p A))
  rw [dot_comm, horth] at h
  norm_num at h
  rw [hnorm] at h
  exact h

theorem branchSign_sq {p A c : Point} {r : ℝ}
    (hp : sqDist p c = r^2) (hA : sqDist A c = r^2)
    (hD : 0 < sqDist A p) (hcap : sqDist A p < 4*r^2) :
    (branchSign p A c r)^2 = 1 := by
  have hD0 : 0 < length (vsub A p) := Real.sqrt_pos.2 hD
  have hq0 : 0 < Real.sqrt (r^2-sqDist A p/4) := Real.sqrt_pos.2 (by linarith)
  have hden : length (vsub A p)*Real.sqrt (r^2-sqDist A p/4) ≠ 0 := by positivity
  unfold branchSign
  rw [div_pow]
  apply (div_eq_one_iff_eq (pow_ne_zero 2 hden)).2
  rw [mul_pow, length_sq, Real.sq_sqrt (by linarith)]
  exact coefficient_sq hp hA

theorem perpendicular_reconstruction {e V : Point} (horth : dot V e = 0) :
    vsmul (sqNorm e) V = vsmul (cross e V) (quarterTurn e) := by
  have hid : vsmul (sqNorm e) V =
      vadd (vsmul (dot V e) e) (vsmul (cross e V) (quarterTurn e)) := by
    apply Prod.ext <;> unfold vsmul sqNorm vadd dot cross quarterTurn <;> ring
  simpa only [horth, vsmul, zero_mul, vadd, zero_add] using hid

/-- The selected continuous branch is the original actual circle center,
not just an unspecified circle with the same endpoint distances. -/
theorem center_at_original {p A c : Point} {r : ℝ}
    (hp : sqDist p c = r^2) (hA : sqDist A c = r^2)
    (hD : 0 < sqDist A p) (hcap : sqDist A p < 4*r^2) :
    center p r (branchSign p A c r) A = c := by
  let D := length (vsub A p)
  let q := Real.sqrt (r^2-sqDist A p/4)
  have hD0 : 0 < D := Real.sqrt_pos.2 hD
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hDne := ne_of_gt hD0
  have hqne := ne_of_gt hq0
  have hD2 : D^2 = sqDist A p := length_sq _
  have hcoef : branchSign p A c r*q/D = coefficient p A c/(D^2) := by
    unfold branchSign
    change coefficient p A c/(D*q)*q/D = coefficient p A c/(D^2)
    field_simp [hDne,hqne]
  have hrec := perpendicular_reconstruction (circle_offset hp hA).1
  have hx := congrArg Prod.fst hrec
  have hy := congrArg Prod.snd hrec
  change sqDist A p*(c.1-(midpoint p A).1) =
    coefficient p A c*(quarterTurn (vsub A p)).1 at hx
  change sqDist A p*(c.2-(midpoint p A).2) =
    coefficient p A c*(quarterTurn (vsub A p)).2 at hy
  rw [← hD2] at hx hy
  unfold center
  change vadd (midpoint p A)
    (vsmul (branchSign p A c r*q/D) (quarterTurn (vsub A p))) = c
  rw [hcoef]
  apply Prod.ext <;> dsimp [vadd,vsmul]
  · field_simp [hDne]
    nlinarith [hx]
  · field_simp [hDne]
    nlinarith [hy]

theorem continuous_unit_branch {p : Point} (hp : sqNorm p < 1) (r sign : ℝ) :
    Continuous (fun a : ℝ => center p r sign (unitPoint a)) := by
  have hD : Continuous (fun a : ℝ => length (vsub (unitPoint a) p)) := by
    fun_prop [length,vsub,sqNorm,unitPoint,Wheel.PolarChordDistance.polarPoint]
  have hDne : ∀ a : ℝ, length (vsub (unitPoint a) p) ≠ 0 := by
    intro a
    exact ne_of_gt (length_to_unit_pos hp (unitPoint_sqNorm a))
  have hroot : Continuous (fun a : ℝ => Real.sqrt (r^2-sqDist (unitPoint a) p/4)) := by
    fun_prop [sqDist,unitPoint,Wheel.PolarChordDistance.polarPoint]
  have hquot : Continuous (fun a : ℝ =>
      sign * Real.sqrt (r^2-sqDist (unitPoint a) p/4) /
        length (vsub (unitPoint a) p)) :=
    (continuous_const.mul hroot).div₀ hD hDne
  unfold center
  fun_prop [midpoint,vadd,vsmul,quarterTurn,vsub,unitPoint,Wheel.PolarChordDistance.polarPoint]

/-- The original common strict interior point persists while the endpoint
moves a little to either side. This is the exact local replacement for a
stationary-endpoint/implicit-function argument. -/
theorem two_sided_extension {p c W : Point} {r a lower upper : ℝ}
    (hpunit : sqNorm p < 1)
    (hp : sqDist p c = r^2) (hA : sqDist (unitPoint a) c = r^2)
    (hcap : sqDist (unitPoint a) p < 4*r^2)
    (hW : sqDist W c < r^2)
    (hlower : lower < a) (hupper : a < upper) :
    (∃ a' c', lower < a' ∧ a' < a ∧
      sqDist p c' = r^2 ∧ sqDist (unitPoint a') c' = r^2 ∧ sqDist W c' < r^2) ∧
    (∃ a' c', a < a' ∧ a' < upper ∧
      sqDist p c' = r^2 ∧ sqDist (unitPoint a') c' = r^2 ∧ sqDist W c' < r^2) := by
  let sign := branchSign p (unitPoint a) c r
  let C : ℝ → Point := fun x => center p r sign (unitPoint x)
  have hD : 0 < sqDist (unitPoint a) p := by
    have hpos := length_to_unit_pos hpunit (unitPoint_sqNorm a)
    have hsq := length_sq (vsub (unitPoint a) p)
    change length (vsub (unitPoint a) p)^2 = sqDist (unitPoint a) p at hsq
    nlinarith [sq_pos_of_pos hpos]
  have hsign : sign^2 = 1 := branchSign_sq hp hA hD hcap
  have hCa : C a = c := center_at_original hp hA hD hcap
  have hCcont : Continuous C := continuous_unit_branch hpunit r sign
  let S : Set ℝ := {x | sqDist W (C x) < r^2 ∧ sqDist (unitPoint x) p < 4*r^2}
  have hopen : IsOpen S := by
    have hfirst : Continuous (fun x : ℝ => sqDist W (C x)) := by
      fun_prop [sqDist]
    have hsecond : Continuous (fun x : ℝ => sqDist (unitPoint x) p) := by
      fun_prop [sqDist, unitPoint, Wheel.PolarChordDistance.polarPoint]
    exact (isOpen_lt hfirst continuous_const).inter (isOpen_lt hsecond continuous_const)
  have haS : a ∈ S := by change sqDist W (C a) < _ ∧ _; rw [hCa]; exact ⟨hW,hcap⟩
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds haS)
  let epsilon := min delta (min (a-lower) (upper-a))/2
  have heps : 0 < epsilon := by
    dsimp [epsilon]
    exact half_pos (lt_min hdelta (lt_min (sub_pos.mpr hlower) (sub_pos.mpr hupper)))
  have hepsD : epsilon < delta := by
    have h := min_le_left delta (min (a-lower) (upper-a))
    dsimp [epsilon] at *
    linarith
  have hepsL : epsilon < a-lower := by
    have h1 := min_le_right delta (min (a-lower) (upper-a))
    have h2 := min_le_left (a-lower) (upper-a)
    dsimp [epsilon] at *
    linarith
  have hepsU : epsilon < upper-a := by
    have h1 := min_le_right delta (min (a-lower) (upper-a))
    have h2 := min_le_right (a-lower) (upper-a)
    dsimp [epsilon] at *
    linarith
  have hmem (x : ℝ) (hx : |x-a| < delta) : x ∈ S :=
    hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hx)
  have hleft : a-epsilon ∈ S := hmem _ (by
    rw [show a-epsilon-a = -epsilon by ring, abs_neg, abs_of_pos heps]
    exact hepsD)
  have hright : a+epsilon ∈ S := hmem _ (by
    rw [show a+epsilon-a = epsilon by ring, abs_of_pos heps]
    exact hepsD)
  have hdists (x : ℝ) (hx : x ∈ S) :
      sqDist p (C x) = r^2 ∧ sqDist (unitPoint x) (C x) = r^2 := by
    apply center_distances hsign _ hx.2.le
    have hpos := length_to_unit_pos hpunit (unitPoint_sqNorm x)
    have hsq := length_sq (vsub (unitPoint x) p)
    change length (vsub (unitPoint x) p)^2 = sqDist (unitPoint x) p at hsq
    nlinarith [sq_pos_of_pos hpos]
  exact ⟨⟨a-epsilon,C (a-epsilon),by linarith,by linarith,
      (hdists _ hleft).1,(hdists _ hleft).2,hleft.1⟩,
    ⟨a+epsilon,C (a+epsilon),by linarith,by linarith,
      (hdists _ hright).1,(hdists _ hright).2,hright.1⟩⟩

end
end DiskCovering.Geometry.Circle.CircleCenterBranch
