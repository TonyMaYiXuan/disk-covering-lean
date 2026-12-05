module

public import DiskCovering.Basic
public import DiskCovering.Geometry.Basic.Plane
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace DiskCovering.N16.Root

-- These rational constants are copied exactly from the exact certificate input
def tCenter : ℚ := (6489416646611306834602469960717239527588084787384072534437521251773303115210944958600117845917 : ℚ) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def RCenter : ℚ := (32444378779041850506063316654949382029599647335637148068837944331433459708065859981723890991657 : ℚ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def boxRadius : ℚ := 1 / 10^60

noncomputable def s (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
noncomputable def h (t : ℝ) : ℝ := 2*t/(1+t^2)
noncomputable def b (t R : ℝ) : ℝ := (R+s t+1)/2
noncomputable def c (t R : ℝ) : ℝ := Real.sqrt (1-(R-s t-1)^2/4)
noncomputable def g (t R : ℝ) : ℝ := (R+h t+2)/2
noncomputable def f (t R : ℝ) : ℝ := Real.sqrt (1-(R-h t-2)^2/4)

noncomputable def W (t R : ℝ) : Point :=
  (R*((b t R)^2-(c t R)^2)/((b t R)^2+(c t R)^2),
   2*R*b t R*c t R/((b t R)^2+(c t R)^2))

noncomputable def V (t R : ℝ) : Point :=
  (2*R*f t R*g t R/((f t R)^2+(g t R)^2),
   R*((g t R)^2-(f t R)^2)/((f t R)^2+(g t R)^2))

noncomputable def delta (t R : ℝ) : ℝ :=
  (2*((W t R).1-s t))*(2*((V t R).2-1)) -
  (2*((W t R).2-1))*(2*((V t R).1-s t))

noncomputable def Q (t R : ℝ) : Point :=
  ((R^2-(s t)^2-1)*(2*((V t R).2-1)-2*((W t R).2-1))/delta t R,
   (R^2-(s t)^2-1)*(2*((W t R).1-s t)-2*((V t R).1-s t))/delta t R)

noncomputable def F (t R : ℝ) : ℝ := sqDist (Q t R) (s t,1)-1

def InRootBox (t R : ℝ) : Prop :=
  ((tCenter-boxRadius : ℚ) : ℝ) ≤ t ∧ t ≤ ((tCenter+boxRadius : ℚ) : ℝ) ∧
  ((RCenter-boxRadius : ℚ) : ℝ) ≤ R ∧ R ≤ ((RCenter+boxRadius : ℚ) : ℝ)

noncomputable def Stationary (t R : ℝ) : Prop :=
  F t R = 0 ∧ deriv (fun u => F u R) t = 0

/-- A root with its actual box and stationary equations. This structure does
not assert existence of a root; proving that is a separate obligation. -/
structure ExactRoot where
  t : ℝ
  R : ℝ
  inBox : InRootBox t R
  stationary : Stationary t R

noncomputable def ExactRoot.radius (root : ExactRoot) : ℝ := 1/root.R

theorem root_box_R_positive : (0 : ℝ) < ((RCenter-boxRadius : ℚ) : ℝ) := by
  norm_num [RCenter, boxRadius]

theorem ExactRoot.R_positive (root : ExactRoot) : 0 < root.R :=
  lt_of_lt_of_le root_box_R_positive root.inBox.2.2.1

theorem ExactRoot.radius_positive (root : ExactRoot) : 0 < root.radius :=
  one_div_pos.mpr root.R_positive

/-- The rational exclusion threshold used by every current force certificate
strictly exceeds the radius of every point in the specified root box. -/
theorem ExactRoot.radius_lt_force_upper (root : ExactRoot) :
    root.radius < (30821980189863 : ℝ)/10^14 := by
  change 1/root.R < (30821980189863 : ℝ)/10^14
  apply (div_lt_iff₀ root.R_positive).mpr
  have hlow : (1 : ℝ) < ((30821980189863 : ℝ)/10^14) *
      ((RCenter-boxRadius : ℚ) : ℝ) := by
    norm_num [RCenter, boxRadius]
  exact hlow.trans_le (mul_le_mul_of_nonneg_left root.inBox.2.2.1 (by norm_num))

theorem optimality_of_cover_and_exclusion (root : ExactRoot)
    (hcover : feasible 16 root.radius)
    (hexclude : ∀ r, r < root.radius → ¬ feasible 16 r) :
    optimalRadius 16 = root.radius := by
  apply optimalRadius_eq_of_feasible_of_lower_bound hcover
  intro r hr
  exact le_of_not_gt (fun h => hexclude r h hr)

end DiskCovering.N16.Root
