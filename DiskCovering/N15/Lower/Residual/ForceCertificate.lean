module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

/-! Integer force certificates for N15. The finite fields are imported from
the actual force rows after an exact common scaling; no real or proof fields
occur in the certificate. The analytic arc enclosure is supplied separately.
Source uses parameter-free Euclidean and cap-bound vector algebra. -/

namespace DiskCovering.N15.Lower.Residual.Forest
open Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le sqNorm)

structure IntPoint where
  x : ℤ
  y : ℤ
  deriving Repr, DecidableEq

def IntPoint.sq (p : IntPoint) : ℤ := p.x^2 + p.y^2
def IntPoint.real (p : IntPoint) : Point := (p.x, p.y)

structure RodForce where
  source : ℕ
  target : ℕ
  force : IntPoint
  normBound : ℕ
  deriving Repr, DecidableEq

structure Cap where
  lam : ℕ
  normal : IntPoint
  offset : ℤ
  residualBound : ℕ
  deriving Repr, DecidableEq

/-- Integer data for the exact 43-node N15 auxiliary model. The normals and offsets
still require a proof that they enclose the indicated circular arcs. -/
structure ForceCertificate where
  boundary : ℕ
  rods : List RodForce
  caps : List Cap
  deriving Repr, DecidableEq

def ForceCertificate.div (c : ForceCertificate) (v : ℕ) : IntPoint :=
  ⟨(c.rods.map (fun e => (if e.source = v then e.force.x else 0) -
      (if e.target = v then e.force.x else 0))).sum,
   (c.rods.map (fun e => (if e.source = v then e.force.y else 0) -
      (if e.target = v then e.force.y else 0))).sum⟩

def ForceCertificate.residual (c : ForceCertificate) (i : ℕ) (a : Cap) : IntPoint :=
  ⟨(a.lam : ℤ) * a.normal.x - (c.div (i+1)).x * 10^15,
    (a.lam : ℤ) * a.normal.y - (c.div (i+1)).y * 10^15⟩

def ForceCertificate.totalNorm (c : ForceCertificate) : ℕ :=
  (c.rods.map (·.normBound)).sum

def ForceCertificate.lowerNumerator (c : ForceCertificate) : ℤ :=
  (c.div 0).x * 10^18 +
    ((c.caps.zipIdx).map (fun (a, _) =>
      (a.lam : ℤ) * a.offset - (a.residualBound : ℤ) * 1000)).sum

def ForceCertificate.margin (c : ForceCertificate) : ℤ :=
  c.lowerNumerator - 318142930859264 * (c.totalNorm : ℤ) * 1000

def ForceCertificate.Valid (c : ForceCertificate) : Prop :=
  10 ≤ c.boundary ∧ c.boundary ≤ 11 ∧
  c.rods.length = 84 - c.boundary ∧ c.caps.length + 1 = c.boundary ∧
  (∀ e ∈ c.rods, e.source < 43 ∧ e.target < 43 ∧
      e.force.sq ≤ (e.normBound : ℤ)^2) ∧
  (∀ i ∈ List.range 43, c.boundary ≤ i → c.div i = ⟨0, 0⟩) ∧
  (∀ i : Fin c.caps.length,
      (c.residual i.val (c.caps.get i)).sq ≤
        ((c.caps.get i).residualBound : ℤ)^2) ∧
  0 < c.totalNorm ∧ 0 < c.margin

instance (c : ForceCertificate) : Decidable c.Valid := by
  unfold ForceCertificate.Valid
  infer_instance

def ForceCertificate.check (c : ForceCertificate) : Bool :=
  decide (10 ≤ c.boundary) && decide (c.boundary ≤ 11) &&
  decide (c.rods.length = 84-c.boundary) && decide (c.caps.length+1 = c.boundary) &&
  c.rods.all (fun e => decide (e.source < 43 ∧ e.target < 43 ∧
    e.force.sq ≤ (e.normBound : ℤ)^2)) &&
  (List.range 43).all (fun i => decide (c.boundary ≤ i → c.div i = ⟨0,0⟩)) &&
  (List.finRange c.caps.length).all (fun i =>
    decide ((c.residual i.val (c.caps.get i)).sq ≤
      ((c.caps.get i).residualBound : ℤ)^2)) &&
  decide (0 < c.totalNorm) && decide (0 < c.margin)

theorem ForceCertificate.valid_of_check (c : ForceCertificate) (h : c.check = true) :
    c.Valid := by
  simpa only [ForceCertificate.check, Bool.and_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_true_left, and_assoc,
    ForceCertificate.Valid] using h

theorem intPoint_length_le (p : IntPoint) (b : ℕ) (h : p.sq ≤ (b : ℤ)^2) :
    length p.real ≤ (b : ℝ) := by
  apply length_le_of_sq_le (Nat.cast_nonneg b)
  dsimp [sqNorm, IntPoint.real]
  dsimp [IntPoint.sq] at h
  exact_mod_cast h

/-- Conversion of the original integer cap test to a real force lower bound.
The circular-arc enclosure is an explicit hypothesis, never an axiom. -/
theorem cap_integer_lower (c : ForceCertificate) (i : ℕ) (a : Cap) (q : Point)
    (hunit : length q = 1)
    (harc : (a.offset : ℝ) ≤ 1000 * dot a.normal.real q)
    (hres : (c.residual i a).sq ≤ (a.residualBound : ℤ)^2) :
    ((a.lam : ℝ) * a.offset - (a.residualBound : ℝ) * 1000) ≤
      (10^18 : ℝ) * dot (c.div (i+1)).real q := by
  have hr := intPoint_length_le (c.residual i a) a.residualBound hres
  have hd := dot_le_length_mul (c.residual i a).real q
  rw [hunit, mul_one] at hd
  have hc := mul_le_mul_of_nonneg_left harc (Nat.cast_nonneg a.lam : (0 : ℝ) ≤ a.lam)
  have hid : dot (c.residual i a).real q =
      (a.lam : ℝ) * dot a.normal.real q -
      (10^15 : ℝ) * dot (c.div (i+1)).real q := by
    dsimp [ForceCertificate.residual, IntPoint.real, dot]
    push_cast
    ring
  rw [hid] at hd
  norm_num at hd ⊢
  nlinarith

end DiskCovering.N15.Lower.Residual.Forest
