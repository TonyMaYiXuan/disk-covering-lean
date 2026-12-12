module

public import DiskCovering.Geometry.Circle.CircularCap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! Unit-circle turns, short chord caps, and rotations, with no covering-radius threshold. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Circle (CircularCap)
open DiskCovering.Geometry.Basic (dot dot_self length sqDist_eq sqNorm unitDisk_iff vadd vsub)

noncomputable section

noncomputable def boundaryPoint (u : ℝ) : Point :=
  (Real.cos (2*Real.pi*u), Real.sin (2*Real.pi*u))

theorem boundaryPoint_sqNorm (u : ℝ) : sqNorm (boundaryPoint u) = 1 := by
  simp [boundaryPoint, sqNorm, Real.cos_sq_add_sin_sq]

theorem boundaryPoint_period_one (u : ℝ) :
    boundaryPoint (u+1) = boundaryPoint u := by
  have harg : 2*Real.pi*(u+1) = 2*Real.pi*u+2*Real.pi := by ring
  unfold boundaryPoint
  rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem boundaryPoint_chord_sq (u v : ℝ) :
    sqDist (boundaryPoint u) (boundaryPoint v) =
      4*(Real.sin (Real.pi*(u-v)))^2 := by
  have hu := boundaryPoint_sqNorm u
  have hv := boundaryPoint_sqNorm v
  have hdot : dot (boundaryPoint u) (boundaryPoint v) =
      Real.cos (2*Real.pi*(u-v)) := by
    unfold dot boundaryPoint
    have harg : 2*Real.pi*(u-v) = 2*Real.pi*u-2*Real.pi*v := by ring
    rw [harg, Real.cos_sub]
  rw [sqDist_eq, hu, hv, hdot]
  have harg : 2*Real.pi*(u-v) = 2*(Real.pi*(u-v)) := by ring
  rw [harg, Real.cos_two_mul_eq_one_sub]
  ring

theorem boundaryPoint_dot (u v : ℝ) :
    dot (boundaryPoint u) (boundaryPoint v) =
      Real.cos (2*Real.pi*(u-v)) := by
  unfold dot boundaryPoint
  rw [show 2*Real.pi*(u-v) = 2*Real.pi*u-2*Real.pi*v by ring,
    Real.cos_sub]

/-- A boundary point between two endpoints on a short circular arc lies in
their exact chord cap. -/
theorem boundaryPoint_short_arc_cap {u v w : ℝ}
    (huw : u ≤ w) (hwv : w ≤ v) (hspan : v-u ≤ 1/2) :
    CircularCap (boundaryPoint u) (boundaryPoint v) (boundaryPoint w) := by
  let δ : ℝ := Real.pi*(v-u)
  let ε : ℝ := Real.pi*(2*w-u-v)
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    exact mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr (huw.trans hwv))
  have hδhalf : δ ≤ Real.pi/2 := by
    dsimp [δ]
    nlinarith [Real.pi_pos, hspan]
  have hεplus : ε+δ = 2*Real.pi*(w-u) := by
    dsimp [δ, ε]
    ring
  have hδminusε : δ-ε = 2*Real.pi*(v-w) := by
    dsimp [δ, ε]
    ring
  have hεlo : -δ ≤ ε := by
    have hnonneg : 0 ≤ 2*Real.pi*(w-u) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr huw)
    linarith [hεplus]
  have hεhi : ε ≤ δ := by
    have hnonneg : 0 ≤ 2*Real.pi*(v-w) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hwv)
    linarith [hδminusε]
  have hεabs : |ε| ≤ δ := (abs_le).2 ⟨hεlo, hεhi⟩
  have hcosδ : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδhalf⟩
  have hcosCmp : Real.cos δ ≤ Real.cos ε := by
    have hcmp := Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg ε) (by linarith [hδhalf, Real.pi_pos]) hεabs
    simpa only [Real.cos_abs] using hcmp
  let a := boundaryPoint u
  let b := boundaryPoint v
  let x := boundaryPoint w
  have hdx : dot (vadd a b) x = 2*Real.cos δ*Real.cos ε := by
    have hsum : dot (vadd a b) x = dot a x+dot b x := by
      simp [a, b, x, dot, vadd]
      ring
    have hax := boundaryPoint_dot u w
    have hbx := boundaryPoint_dot v w
    have hargA : 2*Real.pi*(u-w) = -(δ+ε) := by
      dsimp [δ, ε]
      ring
    have hargB : 2*Real.pi*(v-w) = δ-ε := by
      dsimp [δ, ε]
      ring
    calc
      dot (vadd a b) x = dot a x+dot b x := hsum
      _ = Real.cos (δ+ε)+Real.cos (δ-ε) := by
        rw [hax, hbx, hargA, hargB, Real.cos_neg]
      _ = 2*Real.cos δ*Real.cos ε := by
        rw [Real.cos_add, Real.cos_sub]
        ring
  have hdaa : dot a a = 1 := by
    rw [dot_self]
    simp [a, boundaryPoint_sqNorm]
  have hba := boundaryPoint_dot v u
  have harg : 2*Real.pi*(v-u) = 2*δ := by
    dsimp [δ]
    ring
  have hcosDouble : Real.cos (2*δ) =
      Real.cos δ*Real.cos δ-Real.sin δ*Real.sin δ := by
    rw [show 2*δ = δ+δ by ring, Real.cos_add]
  have htrig := Real.sin_sq_add_cos_sq δ
  have hlevel : dot (vadd a b) a = 2*Real.cos δ*Real.cos δ := by
    have hsum : dot (vadd a b) a = dot a a+dot b a := by
      simp [dot, vadd]
      ring
    rw [hsum, hdaa, hba, harg, hcosDouble]
    nlinarith [htrig]
  have hcap : dot (vadd a b) a ≤ dot (vadd a b) x := by
    rw [hlevel, hdx]
    have hprod := mul_le_mul_of_nonneg_left hcosCmp hcosδ
    nlinarith
  have hx : inUnitDisk x := by
    apply (unitDisk_iff x).2
    rw [boundaryPoint_sqNorm]
  exact ⟨hx, hcap⟩

/-- Rotation by `2*pi*turn` about the origin. -/
def rotatePoint (turn : ℝ) (p : Point) : Point :=
  (Real.cos (2*Real.pi*turn)*p.1-Real.sin (2*Real.pi*turn)*p.2,
   Real.sin (2*Real.pi*turn)*p.1+Real.cos (2*Real.pi*turn)*p.2)

theorem sqNorm_rotatePoint (turn : ℝ) (p : Point) :
    sqNorm (rotatePoint turn p)=sqNorm p := by
  let c : ℝ := Real.cos (2*Real.pi*turn)
  let s : ℝ := Real.sin (2*Real.pi*turn)
  have hcs : c^2+s^2=1 := by
    dsimp [c,s]
    exact Real.cos_sq_add_sin_sq _
  have hrotation (x y : ℝ) :
      (c*x-s*y)^2+(s*x+c*y)^2=(c^2+s^2)*(x^2+y^2) := by ring
  calc
    sqNorm (rotatePoint turn p) =
        (c^2+s^2)*sqNorm p := by
      change (c*p.1-s*p.2)^2+(s*p.1+c*p.2)^2=
        (c^2+s^2)*(p.1^2+p.2^2)
      exact hrotation p.1 p.2
    _=sqNorm p := by rw [hcs]; simp [sqNorm]

theorem rotatePoint_vsub (turn : ℝ) (p q : Point) :
    vsub (rotatePoint turn p) (rotatePoint turn q)=
      rotatePoint turn (vsub p q) := by
  unfold rotatePoint vsub
  apply Prod.ext <;> ring

theorem length_vsub_rotatePoint (turn : ℝ) (p q : Point) :
    length (vsub (rotatePoint turn p) (rotatePoint turn q))=
      length (vsub p q) := by
  rw [rotatePoint_vsub]
  unfold length
  rw [sqNorm_rotatePoint]

theorem rotatePoint_boundaryPoint (turn u : ℝ) :
    rotatePoint turn (boundaryPoint u)=boundaryPoint (u+turn) := by
  apply Prod.ext
  · change Real.cos (2*Real.pi*turn)*Real.cos (2*Real.pi*u)-
        Real.sin (2*Real.pi*turn)*Real.sin (2*Real.pi*u)=
      Real.cos (2*Real.pi*(u+turn))
    calc
      _=Real.cos ((2*Real.pi*u)+(2*Real.pi*turn)) := by
        rw [Real.cos_add]
        ring
      _=Real.cos (2*Real.pi*(u+turn)) := by congr 1; ring
  · change Real.sin (2*Real.pi*turn)*Real.cos (2*Real.pi*u)+
        Real.cos (2*Real.pi*turn)*Real.sin (2*Real.pi*u)=
      Real.sin (2*Real.pi*(u+turn))
    calc
      _=Real.sin ((2*Real.pi*u)+(2*Real.pi*turn)) := by
        rw [Real.sin_add]
        ring
      _=Real.sin (2*Real.pi*(u+turn)) := by congr 1; ring

end
end DiskCovering.Geometry.UnitDiskVoronoi
