module

public import DiskCovering.N10.Lower.Geometry.TwoCircleExtremalGeometry

@[expose] public section

/-!
Complete local two-circle radial obstruction in the
project's original coordinate plane. The input is two actual radius-r
circles through p and three ordered unit-circle points, with the adjacent
endpoint pairs contained in the corresponding disks. It permits those
endpoints to be inside their disks; no false inscribed-angle assertion is
used for them. The extremal reduction constructs new physical endpoint
circles before applying the circle sine law.

The principal frame is produced from the actual common unit point. A unit
point perpendicular to p cannot be within distance 2r<1 of p. This fact and
the true short-arc containment force the whole given arc into that frame's
principal half-turn, without assuming a compatible angle representative.
-/

namespace DiskCovering.N10.Lower.Geometry.TwoDiskCommonPoint
open DiskCovering.Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq sqDist_eq sqNorm)

open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.Geometry.Wheel.PolarChordDistance
open DiskCovering.Geometry.Wheel.UnitArcView DiskCovering.Geometry.Circle.CircleArcConvexity DiskCovering.N10.Lower.Geometry.TwoCircleCompactMaximum DiskCovering.N10.Lower.Geometry.TwoCircleExtremalGeometry
open DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
noncomputable section

theorem frame_polar_self (R phi : ℝ) :
    frame (unitPoint phi) (polarPoint R phi) = (R,0) := by
  have hcircle := Real.cos_sq_add_sin_sq phi
  apply Prod.ext
  · dsimp [frame,unitPoint,polarPoint,dot]
    have hscaled := congrArg (fun z : ℝ => R*z) hcircle
    nlinarith [hscaled]
  · dsimp [frame,unitPoint,polarPoint,cross]
    ring

theorem frame_unit (phi a : ℝ) :
    frame (unitPoint phi) (unitPoint a) = unitPoint (a-phi) := by
  simpa only [unitPoint,polarPoint,one_mul] using frame_unitPoint phi a

/-- Actual two-circle, connected two-arc theorem. Every premise is a real
point/circle/arc incidence or a genuine short-arc branch condition. -/
theorem height_le_length_of_two_arcs {p cL cR : Point} {r a j b : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1/2) (hpunit : sqNorm p < 1)
    (haj : a < j) (hjb : j < b)
    (hleftShort : j-a ≤ Real.pi) (hrightShort : b-j ≤ Real.pi)
    (hpL : sqDist p cL = r^2) (hpR : sqDist p cR = r^2)
    (hA : sqDist (unitPoint a) cL ≤ r^2)
    (hJL : sqDist (unitPoint j) cL ≤ r^2)
    (hJR : sqDist (unitPoint j) cR ≤ r^2)
    (hB : sqDist (unitPoint b) cR ≤ r^2) :
    height r (b-a) ≤ length p := by
  let phi := angleLift p j
  let R := length p
  let e := unitPoint phi
  have hclose := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpL.le hJL
  have hproj := projection_pos_of_close hr0.le hrhalf hclose
  have hR0 : 0 < R := length_pos_of_projection hproj
  have hR1 : R < 1 := by
    have hsq := length_sq p
    have hnonneg := length_nonneg p
    dsimp [R]
    nlinarith [hsq,hpunit,hnonneg]
  have hp : p = polarPoint R phi := angleLift_represents hproj
  have hphi := angleLift_mem p j
  have hphiLow : -(Real.pi/2) ≤ phi-j := hphi.1
  have hphiHigh : phi-j ≤ Real.pi/2 := hphi.2
  have hrsmall : r^2 < 1 := by nlinarith [hr0,hrhalf]
  have hlow : -(Real.pi/2) ≤ a-phi := by
    by_contra! hbad
    have hangleA : a ≤ phi-Real.pi/2 := by linarith
    have hangleJ : phi-Real.pi/2 ≤ j := by linarith [hphiHigh]
    have hcircle := unit_arc_mem_disk hrsmall hangleA hangleJ hleftShort hA hJL
    have hdist := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpL.le hcircle
    have hpositive := projection_pos_of_close hr0.le hrhalf hdist
    have hzero : dot (unitPoint (phi-Real.pi/2)) p = 0 := by
      rw [hp]
      unfold unitPoint
      rw [dot_polarPoint,show phi-(phi-Real.pi/2) = Real.pi/2 by ring,
        Real.cos_pi_div_two]
      ring
    rw [hzero] at hpositive
    linarith
  have hhigh : b-phi ≤ Real.pi/2 := by
    by_contra! hbad
    have hangleJ : j ≤ phi+Real.pi/2 := by linarith [hphiLow]
    have hangleB : phi+Real.pi/2 ≤ b := by linarith
    have hcircle := unit_arc_mem_disk hrsmall hangleJ hangleB hrightShort hJR hB
    have hdist := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpR.le hcircle
    have hpositive := projection_pos_of_close hr0.le hrhalf hdist
    have hzero : dot (unitPoint (phi+Real.pi/2)) p = 0 := by
      rw [hp]
      unfold unitPoint
      rw [dot_polarPoint,show phi-(phi+Real.pi/2) = -(Real.pi/2) by ring,
        Real.cos_neg,Real.cos_pi_div_two]
      ring
    rw [hzero] at hpositive
    linarith
  have he : sqNorm e = 1 := unitPoint_sqNorm phi
  have hpFrame : frame e p = (R,0) := by rw [hp]; exact frame_polar_self R phi
  have hunitFrame (x : ℝ) : frame e (unitPoint x) = unitPoint (x-phi) := frame_unit phi x
  let S : Config := ⟨frame e cL,frame e cR,a-phi,j-phi,b-phi⟩
  have hpointL : sqDist (R,0) (frame e cL) = r^2 := by
    rw [← hpFrame,frame_sqDist he,hpL]
  have hpointR : sqDist (R,0) (frame e cR) = r^2 := by
    rw [← hpFrame,frame_sqDist he,hpR]
  have hleftA : sqDist (unitPoint (a-phi)) (frame e cL) ≤ r^2 := by
    rw [← hunitFrame a,frame_sqDist he]
    exact hA
  have hleftJ : sqDist (unitPoint (j-phi)) (frame e cL) ≤ r^2 := by
    rw [← hunitFrame j,frame_sqDist he]
    exact hJL
  have hrightJ : sqDist (unitPoint (j-phi)) (frame e cR) ≤ r^2 := by
    rw [← hunitFrame j,frame_sqDist he]
    exact hJR
  have hrightB : sqDist (unitPoint (b-phi)) (frame e cR) ≤ r^2 := by
    rw [← hunitFrame b,frame_sqDist he]
    exact hB
  have hS : Valid (R,0) r S :=
    ⟨hpointL,hpointR,hlow,hhigh,by dsimp [S]; linarith,
      by dsimp [S]; linarith,hleftA,hleftJ,hrightJ,hrightB⟩
  have hbound := height_le_length_principal hR0 hR1 hr0 hrhalf S hS
    (by dsimp [width,S]; linarith)
  have hwidth : width S = b-a := by dsimp [width,S]; ring
  simpa only [hwidth] using hbound

theorem two_arc_span_le {cL cR : Point} {r a j b : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (haj : a ≤ j) (hjb : j ≤ b)
    (hleftShort : j-a ≤ Real.pi) (hrightShort : b-j ≤ Real.pi)
    (hA : sqDist (unitPoint a) cL ≤ r^2)
    (hJL : sqDist (unitPoint j) cL ≤ r^2)
    (hJR : sqDist (unitPoint j) cR ≤ r^2)
    (hB : sqDist (unitPoint b) cR ≤ r^2) : b-a ≤ 4*Real.arcsin r := by
  have hleft := short_arc_length_le hr0 hr1 haj hleftShort hA hJL
  have hright := short_arc_length_le hr0 hr1 hjb hrightShort hJR hB
  linarith

/-- The nonempty zero-length arc has the correct endpoint obstruction.
An empty set of boundary points is not mistaken for a covered zero arc. -/
theorem height_zero_le_length {p c : Point} {r a : ℝ}
    (hr0 : 0 ≤ r) (hp : sqDist p c ≤ r^2)
    (hA : sqDist (unitPoint a) c ≤ r^2) : height r 0 ≤ length p := by
  rw [height_zero hr0]
  have hd := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hp hA
  have hdot := dot_le_length_mul p (unitPoint a)
  rw [unitPoint_length,mul_one] at hdot
  rw [sqDist_eq,unitPoint_sqNorm,← length_sq p] at hd
  by_contra! hbad
  have hfirst : 0 < 1-length p-2*r := by linarith
  have hsecond : 0 < 1-length p+2*r := by linarith
  have hproduct := mul_pos hfirst hsecond
  nlinarith [hd,hdot,hproduct]

theorem height_le_length_of_one_arc {p c : Point} {r a b : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1/2) (hpunit : sqNorm p < 1)
    (hab : a < b) (hshort : b-a ≤ Real.pi)
    (hp : sqDist p c = r^2)
    (hA : sqDist (unitPoint a) c ≤ r^2)
    (hB : sqDist (unitPoint b) c ≤ r^2) :
    height r (b-a) ≤ length p := by
  have hrsmall : r^2 < 1 := by nlinarith [hr0,hrhalf]
  have hmid := unit_arc_mem_disk hrsmall
    (show a ≤ (a+b)/2 by linarith) (show (a+b)/2 ≤ b by linarith)
    hshort hA hB
  exact height_le_length_of_two_arcs hr0 hrhalf hpunit
    (show a < (a+b)/2 by linarith) (show (a+b)/2 < b by linarith)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hp hp hA hmid hmid hB

/-- Closed endpoint version, including a zero piece, one-circle coverage,
and a single genuinely covered unit point. This is the full local interface
behind the connected-two-footprint lemma. -/
theorem height_le_length_of_closed_two_arcs {p cL cR : Point} {r a j b : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1/2) (hpunit : sqNorm p < 1)
    (haj : a ≤ j) (hjb : j ≤ b)
    (hleftShort : j-a ≤ Real.pi) (hrightShort : b-j ≤ Real.pi)
    (hpL : sqDist p cL = r^2) (hpR : sqDist p cR = r^2)
    (hA : sqDist (unitPoint a) cL ≤ r^2)
    (hJL : sqDist (unitPoint j) cL ≤ r^2)
    (hJR : sqDist (unitPoint j) cR ≤ r^2)
    (hB : sqDist (unitPoint b) cR ≤ r^2) :
    height r (b-a) ≤ length p := by
  by_cases hab : a=b
  · rw [hab,sub_self]
    exact height_zero_le_length hr0.le hpL.le hA
  have hablt : a<b := lt_of_le_of_ne (haj.trans hjb) hab
  rcases lt_or_eq_of_le haj with hajlt | hajeq
  · rcases lt_or_eq_of_le hjb with hjblt | hjbeq
    · exact height_le_length_of_two_arcs hr0 hrhalf hpunit hajlt hjblt
        hleftShort hrightShort hpL hpR hA hJL hJR hB
    · subst j
      exact height_le_length_of_one_arc hr0 hrhalf hpunit hablt hleftShort hpL hA hJL
  · subst j
    exact height_le_length_of_one_arc hr0 hrhalf hpunit hablt hrightShort hpR hJR hB

end
end DiskCovering.N10.Lower.Geometry.TwoDiskCommonPoint
