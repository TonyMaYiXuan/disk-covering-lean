module

public import DiskCovering.N25.Lower.Candidate.Angles
public import DiskCovering.N25.Lower.Candidate.LowerBound
public import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.N25.Lower.Candidate.LowerBound
meta import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! A real ordered lift of the original exact candidate anchors, and its
stationary zero for the same harmonic target-variance function. -/

namespace DiskCovering.N25.Lower.Candidate
open Root (radius)
open Energy.Harmonic (targetVarianceGap_deriv_of_contacts_zero targetVarianceGap_zero_of_contacts)
open Geometry.Basic (dot vsmul)

open scoped BigOperators

/-- The eight exact eighth-turn unit vectors.  These are mathematical
constants; the actual compact contact rows are bound to them by a finite
identity gate below, rather than unfolded by real-arithmetic tactics. -/
def octantPointQ : Fin 8 → QPoint := ![
  ((1,0),(0,0)), ((0,1/2),(0,1/2)),
  ((0,0),(1,0)), ((0,-1/2),(0,1/2)),
  ((-1,0),(0,0)), ((0,-1/2),(0,-1/2)),
  ((0,0),(-1,0)), ((0,1/2),(0,-1/2))]

def contactAnglePointQ (i : Anchor) : QPoint :=
  let q := octantPointQ ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then q else
    (Upper.QuadraticPair.mul 2 q.1 (2/3,1/6) - Upper.QuadraticPair.mul 2 q.2 (2/3,-1/6),
     Upper.QuadraticPair.mul 2 q.2 (2/3,1/6) + Upper.QuadraticPair.mul 2 q.1 (2/3,-1/6))

def checkContactAngleRows : Bool :=
  decide (∀ i : Anchor,
    contactQ actualResponse (Fin.castAdd 57 i) = contactAnglePointQ i)

theorem actual_contactAngleRows_check : checkContactAngleRows = true := by
  native_decide

theorem contactAngleRows_identity (i : Anchor) :
    contactQ actualResponse (Fin.castAdd 57 i) = contactAnglePointQ i :=
  (of_decide_eq_true actual_contactAngleRows_check) i

noncomputable section

def contactAlpha : ℝ := Real.arcsin (2/3-Real.sqrt 2/6)

theorem contactAlpha_bounds : (2/5 : ℝ) ≤ contactAlpha ∧ contactAlpha ≤ 9/20 := by
  have hs := Upper.QuadraticPair.sqrtTwo_mem
  have hy : Exact.Interval.Contains ⟨43/100,54/125⟩ (2/3-Real.sqrt 2/6) := by
    constructor <;>
      norm_num [Exact.Interval.Contains, Upper.QuadraticPair.sqrtTwoBounds] at hs ⊢ <;>
      linarith [hs.1,hs.2]
  have h := Exact.Interval.ScalarTrigInterval.arcsin_contains
    (a := ⟨43/100,54/125⟩) (b := ⟨2/5,9/20⟩)
    (389/1000) (39/100) (217/500) (109/250)
    (by native_decide) (by native_decide) (by norm_num) hy
  norm_num [Exact.Interval.Contains, contactAlpha] at h ⊢
  exact h

theorem contactAlpha_sin : Real.sin contactAlpha = 2/3-Real.sqrt 2/6 := by
  have hs := Upper.QuadraticPair.sqrtTwo_mem
  unfold contactAlpha
  apply Real.sin_arcsin <;>
    norm_num [Exact.Interval.Contains, Upper.QuadraticPair.sqrtTwoBounds] at hs ⊢ <;>
    linarith [hs.1,hs.2]

theorem contactAlpha_cos : Real.cos contactAlpha = 2/3+Real.sqrt 2/6 := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.cos contactAlpha := Real.cos_arcsin_nonneg _
  have hright : 0 ≤ 2/3+Real.sqrt 2/6 := by positivity
  have hunit := Real.sin_sq_add_cos_sq contactAlpha
  rw [contactAlpha_sin] at hunit
  nlinarith

/-- The original order has alternating gaps α and π/4−α. -/
def contactAngles : Angle := (fun k => match k.val with
  | 0 => 0
  | 1 => contactAlpha
  | 2 => Real.pi/4
  | 3 => Real.pi/4+contactAlpha
  | 4 => Real.pi/2
  | 5 => Real.pi/2+contactAlpha
  | 6 => Real.pi-Real.pi/4
  | 7 => Real.pi-Real.pi/4+contactAlpha
  | 8 => Real.pi
  | 9 => Real.pi+contactAlpha
  | 10 => Real.pi+Real.pi/4
  | 11 => Real.pi+Real.pi/4+contactAlpha
  | 12 => Real.pi+Real.pi/2
  | 13 => Real.pi+Real.pi/2+contactAlpha
  | 14 => 2*Real.pi-Real.pi/4
  | _ => 2*Real.pi-Real.pi/4+contactAlpha)

theorem contactAngles_ordered : OrderedDomain contactAngles := by
  constructor
  · simp [contactAngles]
  · intro i
    have ha := contactAlpha_bounds
    have hπlo := Real.pi_gt_three
    have hπhi := Real.pi_lt_d2
    fin_cases i <;> norm_num [cyclicGap,contactAngles,gapCap] <;> constructor <;> linarith

/-- This finite coordinate proof identifies the analytic angle lift with
all 16 actual algebraic anchor rows, not with a newly chosen model. -/
theorem contactAngles_anchor (i : Anchor) :
    circlePoint (contactAngles i) = contact actualResponse (Fin.castAdd 57 i) := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hc := contactAlpha_cos
  have hn := contactAlpha_sin
  change circlePoint (contactAngles i) =
    pointValue (contactQ actualResponse (Fin.castAdd 57 i))
  rw [contactAngleRows_identity]
  fin_cases i <;> apply Prod.ext <;>
    norm_num [circlePoint,contactAngles,pointValue,contactAnglePointQ,octantPointQ,
      Upper.QuadraticPair.mul,Upper.QuadraticPair.real,Upper.QuadraticPair.value,
      Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub,
      Real.cos_pi,Real.sin_pi,Real.cos_two_pi,Real.sin_two_pi,
      Real.cos_pi_div_two,Real.sin_pi_div_two,
      Real.cos_pi_div_four,Real.sin_pi_div_four,hc,hn] <;> nlinarith

theorem harmonic_contactAngles : harmonic actualResponse contactAngles = contact actualResponse :=
  harmonic_reproduces actualResponse actualResponse_check contactAngles contactAngles_anchor

theorem varianceGap_contact_zero : varianceGap contactAngles = 0 := by
  unfold varianceGap varianceGapFor
  rw [harmonic_contactAngles]
  exact targetVarianceGap_zero_of_contacts edges (weight actualResponse)
    (contact actualResponse) radius (1/10)
    (response_weight_sum actualResponse actualResponse_check)
    (contact_rods actualResponse actualResponse_check)

def harmonicVelocity (h : Angle) (v : Vertex) : Point :=
  (∑ i, response actualResponse v i*(-Real.sin (contactAngles i)*h i),
   ∑ i, response actualResponse v i*(Real.cos (contactAngles i)*h i))

theorem harmonic_line_deriv_x (h : Angle) (v : Vertex) :
    HasDerivAt (fun s => (harmonic actualResponse
      (fun i => contactAngles i+s*h i) v).1) (harmonicVelocity h v).1 0 := by
  have hterm (i : Anchor) :
      HasDerivAt (fun s : ℝ => response actualResponse v i *
        Real.cos (contactAngles i+s*h i))
        (response actualResponse v i * (-Real.sin (contactAngles i)*h i)) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (contactAngles i)).cos).const_mul
      (response actualResponse v i) using 1 <;> (first | rfl | simp)
  simpa [harmonic, Energy.Harmonic.HarmonicFourier.realization,Energy.Harmonic.HarmonicFourier.point,harmonicVelocity] using
    HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Anchor)) => hterm i)

theorem harmonic_line_deriv_y (h : Angle) (v : Vertex) :
    HasDerivAt (fun s => (harmonic actualResponse
      (fun i => contactAngles i+s*h i) v).2) (harmonicVelocity h v).2 0 := by
  have hterm (i : Anchor) :
      HasDerivAt (fun s : ℝ => response actualResponse v i *
        Real.sin (contactAngles i+s*h i))
        (response actualResponse v i * (Real.cos (contactAngles i)*h i)) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (contactAngles i)).sin).const_mul
      (response actualResponse v i) using 1 <;> (first | rfl | simp)
  simpa [harmonic, Energy.Harmonic.HarmonicFourier.realization,Energy.Harmonic.HarmonicFourier.point,harmonicVelocity] using
    HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Anchor)) => hterm i)

theorem harmonicVelocity_anchor (h : Angle) (i : Anchor) :
    harmonicVelocity h (Fin.castAdd 57 i) =
      (-Real.sin (contactAngles i)*h i, Real.cos (contactAngles i)*h i) := by
  apply Prod.ext <;>
    simp [harmonicVelocity,response_anchor_row actualResponse actualResponse_check]

/-- Stationarity follows from checked radial anchor stress and free balance.
It does not follow from an approximate minimizer or a small residual norm. -/
theorem varianceGap_contact_stationary (h : Angle) :
    HasDerivAt (fun s : ℝ => varianceGap (fun i => contactAngles i+s*h i)) 0 0 := by
  have hzero : (fun i => contactAngles i+(0 : ℝ)*h i) = contactAngles := by funext i; simp
  apply targetVarianceGap_deriv_of_contacts_zero edges (weight actualResponse)
    (fun s => harmonic actualResponse (fun i => contactAngles i+s*h i))
    (harmonicVelocity h) 0 radius (1/10)
    (harmonic_line_deriv_x h) (harmonic_line_deriv_y h)
  · intro e
    rw [hzero,harmonic_contactAngles]
    exact contact_rods actualResponse actualResponse_check e
  · intro v
    rw [hzero,harmonic_contactAngles,
      contact_divergence actualResponse actualResponse_check]
    refine Fin.addCases (m := 16) (n := 57) (fun i => ?_) (fun j => ?_) v
    · simp only [Fin.val_castAdd,i.isLt,ite_eq_left]
      rw [← contactAngles_anchor i,harmonicVelocity_anchor]
      simp only [dot,vsmul,circlePoint]
      ring
    · simp [dot]

end
end DiskCovering.N25.Lower.Candidate
