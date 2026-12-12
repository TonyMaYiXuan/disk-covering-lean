module

public import DiskCovering.Geometry.Basic.Planar
import Mathlib.Tactic

@[expose] public section

/-! Coordinates of the Neville–Bezdek configuration, with the first boundary
join at `(1, 0)` and the reflection axis horizontal. The parameters are the
small disk radius and half the chord joining the common interior contact to
the first boundary join. -/

namespace DiskCovering.N5.Root.Construction
open Geometry.Basic (blend dot sqDist_eq sqNorm)

noncomputable section

def a (u : ℝ) : ℝ := 1 - u
def b (r u : ℝ) : ℝ := Real.sqrt (r^2 - u^2)
def q (r u : ℝ) : ℝ := 2*u + r - 1
def d (r u : ℝ) : ℝ := 1 - 2*u + r^2
def cc (r : ℝ) : ℝ := 1 - 2*r^2
def ss (r : ℝ) : ℝ := 2*r*Real.sqrt (1-r^2)

def x2 (r u : ℝ) : ℝ := (a u^2 - b r u^2) / d r u
def y2 (r u : ℝ) : ℝ := 2*a u*b r u / d r u
def x3 (r u : ℝ) : ℝ := cc r*x2 r u - ss r*y2 r u
def y3 (r u : ℝ) : ℝ := ss r*x2 r u + cc r*y2 r u

def join2 (r u : ℝ) : Point := (x2 r u, y2 r u)
def join3 (r u : ℝ) : Point := (x3 r u, y3 r u)
def inner (u : ℝ) : Point := (1 - 2*u, 0)
def right (r u : ℝ) : Point := (a u, b r u)
def shoulder (r u : ℝ) : Point := blend (1/2) (join2 r u) (join3 r u)
def left (r u : ℝ) : Point := (-q r u, 0)

def reflect (p : Point) : Point := (p.1, -p.2)

def points (r u : ℝ) : Fin 5 → Point :=
  ![right r u, shoulder r u, left r u, reflect (shoulder r u), reflect (right r u)]

def residual (r u : ℝ) : ℝ := 1 + q r u^2 + 2*q r u*x3 r u - r^2

theorem d_eq {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) :
    d r u = a u^2 + b r u^2 := by
  have hb := Real.sq_sqrt (show 0 ≤ r^2 - u^2 by nlinarith)
  unfold d a b
  rw [hb]
  ring

theorem join2_unit {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hu1 : u < 1) :
    sqNorm (join2 r u) = 1 := by
  have hd := d_eq hu hur
  have hd0 : d r u ≠ 0 := by
    rw [hd]
    unfold a
    positivity
  unfold sqNorm join2 x2 y2
  dsimp only []
  field_simp
  rw [hd]
  ring

theorem rotation_unit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    cc r^2 + ss r^2 = 1 := by
  have hz := Real.sq_sqrt (show 0 ≤ 1 - r^2 by nlinarith)
  unfold cc ss
  linear_combination (4*r^2) * hz

theorem join3_unit {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hu1 : u < 1) (hr1 : r ≤ 1) :
    sqNorm (join3 r u) = 1 := by
  have h2 := join2_unit hu hur hu1
  have hc := rotation_unit (hu.trans hur) hr1
  change x2 r u^2 + y2 r u^2 = 1 at h2
  change x3 r u^2 + y3 r u^2 = 1
  unfold x3 y3
  linear_combination (cc r^2 + ss r^2) * h2 + hc

theorem right_first {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) :
    sqDist (1, 0) (right r u) = r^2 := by
  have hb := Real.sq_sqrt (show 0 ≤ r^2 - u^2 by nlinarith)
  unfold sqDist right a b
  dsimp only []
  rw [zero_sub, neg_sq, hb]
  ring

theorem right_inner {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) :
    sqDist (inner u) (right r u) = r^2 := by
  have h := right_first hu hur
  unfold sqDist right inner a at *
  dsimp only [] at *
  linear_combination h

theorem right_join2 {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hu1 : u < 1) :
    sqDist (join2 r u) (right r u) = r^2 := by
  have hd := d_eq hu hur
  have hd0 : d r u ≠ 0 := by
    rw [hd]
    unfold a
    positivity
  have hdots : dot (join2 r u) (right r u) = a u := by
    unfold dot join2 right x2 y2
    dsimp only []
    field_simp
    rw [hd]
    ring
  rw [sqDist_eq, join2_unit hu hur hu1, hdots]
  have h := right_first hu hur
  unfold sqDist right sqNorm at *
  dsimp only [] at *
  linear_combination h

theorem shoulder_contacts {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hu1 : u < 1) (hr1 : r ≤ 1) :
    sqDist (join2 r u) (shoulder r u) = r^2 ∧
      sqDist (join3 r u) (shoulder r u) = r^2 := by
  have h2 := join2_unit hu hur hu1
  have h3 := join3_unit hu hur hu1 hr1
  have hd : dot (join2 r u) (join3 r u) = cc r := by
    change x2 r u * x3 r u + y2 r u * y3 r u = cc r
    change x2 r u^2 + y2 r u^2 = 1 at h2
    unfold x3 y3
    linear_combination cc r * h2
  have hchord : sqDist (join2 r u) (join3 r u) = 4*r^2 := by
    rw [sqDist_eq, h2, h3, hd]
    unfold cc
    ring
  unfold sqDist shoulder blend at *
  dsimp only [] at *
  constructor <;> linear_combination hchord / 4

theorem left_inner (r u : ℝ) : sqDist (inner u) (left r u) = r^2 := by
  unfold sqDist inner left q
  dsimp only []
  ring

theorem left_join3 {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hu1 : u < 1) (hr1 : r ≤ 1)
    (h : residual r u = 0) : sqDist (join3 r u) (left r u) = r^2 := by
  rw [sqDist_eq, join3_unit hu hur hu1 hr1]
  unfold left dot sqNorm join3
  unfold residual at h
  dsimp only []
  linear_combination h


/-- Rational bounds for the contacts and centers in the atlas branch box. -/
theorem coordinates_bounds {r u : ℝ} (hr : 0.6093 < r ∧ r < 0.6095)
    (hu : 0.4856 < u ∧ u < 0.4859) :
    (0.514 < a u ∧ a u < 0.515) ∧ (0.367 < b r u ∧ b r u < 0.369) ∧
    (0.580 < q r u ∧ q r u < 0.582) ∧
    (0.31 < x2 r u ∧ x2 r u < 0.34) ∧ (0.94 < y2 r u ∧ y2 r u < 0.96) ∧
    (-0.86 < x3 r u ∧ x3 r u < -0.81) ∧ (0.53 < y3 r u ∧ y3 r u < 0.59) := by
  obtain ⟨hrl, hru⟩ := hr
  obtain ⟨hul, huu⟩ := hu
  have hrs : 0.6093^2 < r^2 ∧ r^2 < 0.6095^2 := by constructor <;> gcongr
  have hus : 0.4856^2 < u^2 ∧ u^2 < 0.4859^2 := by constructor <;> gcongr
  have ha : 0.514 < a u ∧ a u < 0.515 := by unfold a; constructor <;> linarith
  have hb2 : b r u^2 = r^2-u^2 := Real.sq_sqrt (by linarith [hrs.1, hus.2])
  have hb : 0.367 < b r u ∧ b r u < 0.369 := by
    constructor <;> apply lt_of_pow_lt_pow_left₀ 2 (by
      first | exact Real.sqrt_nonneg _ | positivity) <;> rw [hb2] <;> linarith [hrs.1, hrs.2, hus.1, hus.2]
  have hq : 0.580 < q r u ∧ q r u < 0.582 := by unfold q; constructor <;> linarith
  have hd : 0.398 < d r u ∧ d r u < 0.401 := by
    unfold d
    constructor <;> linarith [hrs.1, hrs.2]
  have hd0 : 0 < d r u := by linarith [hd.1]
  have ha0 : 0 < a u := by linarith [ha.1]
  have hb0 : 0 < b r u := by linarith [hb.1]
  have hax : 0.514^2 < a u^2 ∧ a u^2 < 0.515^2 := by constructor <;> gcongr <;> first | exact ha.1 | exact ha.2
  have hbx : 0.367^2 < b r u^2 ∧ b r u^2 < 0.369^2 := by constructor <;> gcongr <;> first | exact hb.1 | exact hb.2
  have hx2 : 0.31 < x2 r u ∧ x2 r u < 0.34 := by
    unfold x2
    constructor
    · apply (lt_div_iff₀ hd0).2
      linarith [hax.1, hbx.2, hd.2]
    · apply (div_lt_iff₀ hd0).2
      linarith [hax.2, hbx.1, hd.1]
  have hay : 2*0.514*0.367 < 2*a u*b r u := by gcongr <;> first | exact ha.1 | exact hb.1
  have hby : 2*a u*b r u < 2*0.515*0.369 := by gcongr <;> first | exact ha.2 | exact hb.2
  have hy2 : 0.94 < y2 r u ∧ y2 r u < 0.96 := by
    unfold y2
    constructor
    · exact (lt_div_iff₀ hd0).2 (by linarith [hd.2])
    · exact (div_lt_iff₀ hd0).2 (by linarith [hd.1])
  have hc : 0.256 < cc r ∧ cc r < 0.258 := by unfold cc; constructor <;> linarith [hrs.1, hrs.2]
  have hz2 : (Real.sqrt (1-r^2))^2 = 1-r^2 := Real.sq_sqrt (by linarith [hrs.2])
  have hz : 0.792 < Real.sqrt (1-r^2) ∧ Real.sqrt (1-r^2) < 0.794 := by
    constructor <;> apply lt_of_pow_lt_pow_left₀ 2 (by positivity) <;>
      rw [hz2] <;> linarith [hrs.1, hrs.2]
  have hsl : 2*0.6093*0.792 < ss r := by unfold ss; gcongr; exact hz.1
  have hsu : ss r < 2*0.6095*0.794 := by unfold ss; gcongr; exact hz.2
  have hneg : 0 < ss r := by linarith
  have hc0 : 0 < cc r := by linarith [hc.1]
  have hx20 : 0 < x2 r u := by linarith [hx2.1]
  have hy20 : 0 < y2 r u := by linarith [hy2.1]
  have hp1 : 0.256*0.31 < cc r*x2 r u := by gcongr <;> first | exact hc.1 | exact hx2.1
  have hp2 : cc r*x2 r u < 0.258*0.34 := by gcongr <;> first | exact hc.2 | exact hx2.2
  have hp3 : 2*0.6093*0.792*0.94 < ss r*y2 r u := by gcongr; exact hy2.1
  have hp4 : ss r*y2 r u < 2*0.6095*0.794*0.96 := by gcongr; exact hy2.2
  have hp5 : 2*0.6093*0.792*0.31 < ss r*x2 r u := by gcongr; exact hx2.1
  have hp6 : ss r*x2 r u < 2*0.6095*0.794*0.34 := by gcongr; exact hx2.2
  have hp7 : 0.256*0.94 < cc r*y2 r u := by gcongr <;> first | exact hc.1 | exact hy2.1
  have hp8 : cc r*y2 r u < 0.258*0.96 := by gcongr <;> first | exact hc.2 | exact hy2.2
  refine ⟨ha, hb, hq, hx2, hy2, ?_, ?_⟩
  · unfold x3
    constructor <;> linarith
  · unfold y3
    constructor <;> linarith

end
end DiskCovering.N5.Root.Construction
