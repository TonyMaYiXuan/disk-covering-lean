module

public import DiskCovering.N29.Root.Contraction
meta import DiskCovering.N29.Root.Contraction

@[expose] public section

/-! Exact rational centre and equality-contact contributions at the fixed Newton
midpoint. Each nonrational seam value uses a checked enclosure of the positive
square root of its original rational radicand. -/
namespace DiskCovering.N29.Root.Contraction
open Geometry.Basic (cross sqNorm vsub)

open Exact.Interval
open scoped BigOperators

abbrev QPoint := ℚ × ℚ

def slotQ : Slot → ℚ
  | .zero => 0
  | .pos j => midpoint (paramIndex j)
  | .neg j => -midpoint (paramIndex j)

def centerQ (i : Fin 29) : QPoint := (slotQ (slots i).1, slotQ (slots i).2)
private def pointR (p : QPoint) : Point := ((p.1 : ℝ),(p.2 : ℝ))
def qsub (a b : QPoint) : QPoint := (a.1-b.1,a.2-b.2)
def qnorm (a : QPoint) : ℚ := a.1^2+a.2^2
def qdist (a b : QPoint) : ℚ := qnorm (qsub a b)
def qdet (a b : QPoint) : ℚ := a.1*b.2-a.2*b.1

private theorem slot_cast (s : Slot) : (slotQ s : ℝ) = s.eval c := by
  cases s <;> simp [slotQ, Slot.eval, c]

private theorem center_cast (i : Fin 29) : pointR (centerQ i) = center c i := by
  simp [pointR, centerQ, center, slot_cast]

private theorem cast_dist (a b : QPoint) : ((qdist a b : ℚ) : ℝ) = sqDist (pointR a) (pointR b) := by
  simp [qdist,qnorm,qsub,sqDist,pointR]

private theorem cast_det (a b : QPoint) : ((qdet a b : ℚ) : ℝ) = cross (pointR a) (pointR b) := by
  simp [qdet,cross,pointR]

private theorem sub_cast (a b : QPoint) : pointR (qsub a b) = vsub (pointR a) (pointR b) := by
  simp [pointR,qsub,vsub]

private theorem cast_norm (a : QPoint) : ((qnorm a : ℚ) : ℝ) = sqNorm (pointR a) := by
  simp [qnorm,pointR,sqNorm]

def triangleQ (a b d : QPoint) : ℚ :=
  qdist a b * qdist a d * qdist b d / (4*qdet (qsub b a) (qsub d a)^2)

private theorem triangle_cast (a b d : QPoint) :
    (triangleQ a b d : ℝ) = triangle (pointR a) (pointR b) (pointR d) := by
  simp [triangleQ,triangle,cast_dist,cast_det,sub_cast]

def rootBox (r : ℚ) : Bounds :=
  let scale : Nat := 2^384
  let z := Nat.sqrt ((r.num.toNat * scale^2) / r.den)
  ⟨(z : ℚ)/scale, ((z+1 : Nat) : ℚ)/scale⟩

def radicand (a b : QPoint) : ℚ :=
  qdist a b - ((qnorm b - qnorm a)/2)^2

def seamBox (a b : QPoint) : Bounds :=
  let d := qdist a b
  let h := (qnorm b-qnorm a)/2
  subBounds (pointBounds (1+(qnorm a+qnorm b)/2-2*h*h/d))
    (scaleBounds (rootBox (radicand a b)) (2*qdet a b/d))

private theorem seam_contains (a b : QPoint)
    (hc : CheckSqrt (pointBounds (radicand a b)) (rootBox (radicand a b))) :
    Contains (seamBox a b) (seam (pointR a) (pointR b)) := by
  have hroot := Exact.Interval.sqrt hc (pointBounds_contains (radicand a b))
  have h := subBounds_contains
    (pointBounds_contains (1+(qnorm a+qnorm b)/2 -
      2*((qnorm b-qnorm a)/2)*((qnorm b-qnorm a)/2)/qdist a b))
    (scaleBounds_contains hroot (2*qdet a b/qdist a b))
  change Contains (seamBox a b) _ at h
  convert h using 1
  simp [seam,radicand,cast_norm,cast_dist,cast_det,pow_two,div_eq_mul_inv]
  ring

def valueBox : Contact → Bounds
  | .triangle a b d => pointBounds (triangleQ (centerQ a) (centerQ b) (centerQ d))
  | .seam a b => seamBox (centerQ a) (centerQ b)

def valid : Contact → Bool
  | .triangle _ _ _ => true
  | .seam a b =>
      let r := radicand (centerQ a) (centerQ b)
      decide (CheckSqrt (pointBounds r) (rootBox r))

private theorem value_contains (t : Contact) (ht : valid t = true) :
    Contains (valueBox t) (t.value c) := by
  cases t with
  | triangle a b d =>
    simpa only [valueBox, Contact.value, triangle_cast, center_cast] using
      pointBounds_contains (triangleQ (centerQ a) (centerQ b) (centerQ d))
  | seam a b =>
    simpa only [valueBox, Contact.value, center_cast] using
      seam_contains (centerQ a) (centerQ b) (of_decide_eq_true ht)

def contactResidual (k : Fin 22) : Bounds :=
  subBounds (valueBox (contact (representative k))) (pointBounds ((midpoint 29)^2))

def ContactChecks : Prop :=
  (∀ k, valid (contact (representative k)) = true ∧ absUpper (contactResidual k) ≤ centerError) ∧
    |(∑ k, midpoint (weightIndex k))-1| ≤ centerError

instance : Decidable ContactChecks := by unfold ContactChecks; infer_instance

theorem actual_contact_rows : decide ContactChecks = true := by native_decide

theorem contact_center (k : Fin 22) : |value k c-(c 29)^2| ≤ (centerError : ℝ) := by
  have checks : ContactChecks := of_decide_eq_true actual_contact_rows
  unfold ContactChecks at checks
  have h := checks.1 k
  have hv := value_contains (contact (representative k)) h.1
  have hr : Contains (pointBounds ((midpoint 29)^2)) ((c 29)^2) := by
    have hq := pointBounds_contains ((midpoint 29) ^ (2 : ℕ))
    rw [Rat.cast_pow] at hq
    exact hq
  exact (absUpper_sound (subBounds_contains hv hr)).trans (Rat.cast_le.mpr h.2)

theorem normalization_center : |(∑ k, c (weightIndex k))-1| ≤ (centerError : ℝ) := by
  have checks : ContactChecks := of_decide_eq_true actual_contact_rows
  unfold ContactChecks at checks
  have h := checks.2
  unfold c
  exact_mod_cast h

/-- Only the 29 stationarity components of the midpoint enclosure remain. -/
def StationarityCenterGoal : Prop := ∀ j : Fin 29,
  |∑ k, c (weightIndex k)*partialValue k c j| ≤ (centerError : ℝ)

theorem center_of_stationarity (hp : StationarityCenterGoal) : CenterGoal := by
  intro i
  unfold equations
  split
  · exact contact_center _
  · split
    · exact hp _
    · exact normalization_center

theorem isolated_of_stationarity_and_jacobian (hp : StationarityCenterGoal) (hd : JacobianGoal) :
    ∃! z : State, InBox z ∧ IsKKT z :=
  isolated_of_enclosures (center_of_stationarity hp) hd

end DiskCovering.N29.Root.Contraction
