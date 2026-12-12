module

public import DiskCovering.N19.Lower.Residual.HalfInput

@[expose] public section

/-! The fan (roles 0+1) and zigzag (roles 0+2) capacity addition.
The inputs retain their common original box and their precise source roles. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.TwoEarPair

open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.Hexagon.GramDual
open scoped BigOperators

structure Certificate where
  left : Input
  right : Input
  upper : ℚ

def Facts (c : Certificate) : Prop :=
  c.left.kind = .bound ∧ c.right.kind = .bound ∧
  c.left.leaf = c.right.leaf ∧ c.left.role = 0 ∧
  (c.right.role = 1 ∨ c.right.role = 2) ∧
  c.left.certificate.upper + c.right.certificate.upper < c.upper

instance (c : Certificate) : Decidable (Facts c) := by
  unfold Facts
  infer_instance

def checkFacts (c : Certificate) : Bool := decide (Facts c)

def check (c : Certificate) : Bool :=
  c.left.check && c.right.check && checkFacts c

theorem check_of (c : Certificate) (hl : c.left.check = true)
    (hr : c.right.check = true) (hf : checkFacts c = true) : check c = true := by
  simp [check, hl, hr, hf]

def Goal (c : Certificate) : Prop :=
  ∀ (vl vr : Fin 9 → Point) (zl zr : Fin 3 → ℝ),
    Feasible c.left.problem vl zl → Feasible c.right.problem vr zr →
    (∑ j, zl j) + (∑ j, zr j) < (c.upper : ℝ)

theorem sound (c : Certificate) (hc : check c = true) : Goal c := by
  have h : c.left.check = true ∧ c.right.check = true ∧ checkFacts c = true := by
    simpa only [check, Bool.and_eq_true, and_assoc] using hc
  obtain ⟨hl, hr, hfinite⟩ := h
  have hf : Facts c := of_decide_eq_true hfinite
  rcases hf with ⟨hlkind, hrkind, hleaf, hlrole, hrrole, hsum⟩
  intro vl vr zl zr hfl hfr
  have hleft := c.left.bound hl hlkind vl zl hfl
  have hright := c.right.bound hr hrkind vr zr hfr
  have hsumR : (c.left.certificate.upper : ℝ) +
      (c.right.certificate.upper : ℝ) < (c.upper : ℝ) := by exact_mod_cast hsum
  linarith

theorem strict_budget_gap : (3731 / 10000 : ℝ) < 1 - 7 * (4473 / 50000) := by
  norm_num

/-- The contradiction uses the actual sum of six responsibilities. -/
theorem excludes (c : Certificate) (hc : check c = true)
    (hupper : c.upper ≤ 3731 / 10000)
    (vl vr : Fin 9 → Point) (zl zr : Fin 3 → ℝ)
    (hfl : Feasible c.left.problem vl zl) (hfr : Feasible c.right.problem vr zr)
    (hresource : 1 - 7 * (4473 / 50000 : ℝ) ≤ (∑ j, zl j) + (∑ j, zr j)) : False := by
  have h := sound c hc vl vr zl zr hfl hfr
  have hu : (c.upper : ℝ) ≤ 3731 / 10000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (show (c.upper : ℝ) ≤ ((3731 / 10000 : ℚ) : ℝ) from Rat.cast_le.mpr hupper)
  have hg := strict_budget_gap
  linarith

end DiskCovering.N19.Lower.Residual.Hexagon.TwoEarPair
