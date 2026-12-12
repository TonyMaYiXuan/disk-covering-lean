module

public import DiskCovering.N29.Root.Input
public import DiskCovering.Geometry.Basic.Planar
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

namespace DiskCovering.N29.Root
open Geometry.Basic (cross sqNorm vsub)

abbrev State := Fin 52 → ℝ

def paramIndex (j : Fin 29) : Fin 52 := ⟨j.val, by omega⟩

def weightIndex (k : Fin 22) : Fin 52 := ⟨30 + k.val, by omega⟩

noncomputable section

def Slot.eval (z : State) : Slot → ℝ
  | .zero => 0
  | .pos j => z (paramIndex j)
  | .neg j => -z (paramIndex j)

def center (z : State) (i : Fin 29) : Point := ((slots i).1.eval z, (slots i).2.eval z)

def triangle (a b c : Point) : ℝ :=
  sqDist a b * sqDist a c * sqDist b c / (4 * cross (vsub b a) (vsub c a) ^ 2)

def seam (a b : Point) : ℝ :=
  let D := sqDist a b
  let h := (sqNorm b - sqNorm a) / 2
  1 + (sqNorm a + sqNorm b) / 2 - 2*h*h/D - 2*cross a b*Real.sqrt (D-h*h)/D

def Contact.value (z : State) : Contact → ℝ
  | .triangle a b c => Root.triangle (center z a) (center z b) (center z c)
  | .seam a b => Root.seam (center z a) (center z b)

def value (k : Fin 22) (z : State) : ℝ := (contact (representative k)).value z

/-- Differentiate in the signed symmetric slice, varying only the original j-th
position and holding the radius and all orbit multipliers fixed. -/
def partialValue (k : Fin 22) (z : State) (j : Fin 29) : ℝ :=
  fderiv ℝ (value k) z (Pi.single (paramIndex j) (1 : ℝ))

def IsKKT (z : State) : Prop :=
  (∀ k, value k z = (z 29)^2) ∧
  (∀ j, (∑ k, z (weightIndex k) * partialValue k z j) = 0) ∧
  (∑ k, z (weightIndex k)) = 1

end

def coordBox (i : Fin 52) : Exact.Interval.Bounds :=
  ⟨midpoint i - halfWidth, midpoint i + halfWidth⟩

def InBox (z : State) : Prop := ∀ i, Exact.Interval.Contains (coordBox i) (z i)

def radiusWindowCheck : Bool :=
  decide (0 < (coordBox 29).lo ∧ (coordBox 29).hi < cap)

theorem radiusWindow_checked : radiusWindowCheck = true := by decide +kernel

theorem radius_window {z : State} (h : InBox z) : 0 < z 29 ∧ z 29 < (cap : ℝ) := by
  have hq : 0 < (coordBox 29).lo ∧ (coordBox 29).hi < cap :=
    of_decide_eq_true radiusWindow_checked
  obtain ⟨hl, hu⟩ := h 29
  exact ⟨lt_of_lt_of_le (by exact_mod_cast hq.1) hl,
         lt_of_le_of_lt hu (by exact_mod_cast hq.2)⟩

end DiskCovering.N29.Root
