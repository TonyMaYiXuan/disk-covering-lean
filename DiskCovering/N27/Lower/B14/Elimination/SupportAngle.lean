module

public import DiskCovering.N27.Lower.B14.Elimination.Bundle00
meta import DiskCovering.N27.Lower.B14.Elimination.Bundle00

@[expose] public section


/-!
The same owner-cycle relabeling used for all physical rods also transports
one closed gap vector and one common angular phase. The finite certificate
depends only on a cycle offset and a direction, rather than on a table for
each support pattern.
-/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph
open DiskCovering.N27.Lower.Residual (Placement)
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

def angleAnchor (offset : Fin 14) (reverse : Bool) (i : Fin 14) : Fin 14 :=
  if reverse then offset - i else offset + i

def angleGap (offset : Fin 14) (reverse : Bool) (i : Fin 14) : Fin 14 :=
  if reverse then angleAnchor offset reverse i - 1 else angleAnchor offset reverse i

def angleInverseGap (offset : Fin 14) (reverse : Bool) (i : Fin 14) : Fin 14 :=
  if reverse then offset - i - 1 else i - offset

def angleData (offset : Fin 14) (reverse : Bool) : Energy.Graph.Exact.CyclicAngleTransport.Data 14 where
  reverse := reverse
  anchor := angleAnchor offset reverse
  gap := angleGap offset reverse
  inverseGap := angleInverseGap offset reverse
  base := offset
  period := fun i =>
    (if (angleInverseGap offset reverse 0).val < i.val then 1 else 0) -
      (if reverse then (-1 : ℤ) else 1) *
        ((if 0 < (angleAnchor offset reverse i).val then 1 else 0) -
          (if 0 < offset.val then 1 else 0))

theorem angle_checks : ∀ (offset : Fin 14) (reverse : Bool),
    (angleData offset reverse).check = true := by
  native_decide

theorem anchor_matches (source base : Fin 14) (shift : Fin 9)
    (reverse : Bool) (i : Fin 14) :
    angleAnchor (targetAnchor source base shift reverse 0) reverse i =
      targetAnchor source base shift reverse i := by
  cases reverse <;>
    simp [angleAnchor, targetAnchor, targetOwner, sub_eq_add_neg, 
      add_assoc, add_left_comm, add_comm]

theorem transport_anchor (source base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) (i : Fin 14) :
    (transport source base shift reverseShell reverseOwner).anchor i.val =
      ((angleData (targetAnchor source base shift reverseOwner 0) reverseOwner).anchor i).val := by
  simp only [transport, Nat.mod_eq_of_lt i.isLt, angleData]
  exact congrArg Fin.val (anchor_matches source base shift reverseOwner i).symm

/-- The physical anchor map and the continuous angle map coincide after
one global reflection, for every angle and every closed gap vector. -/
theorem transport_anchor_circle (source base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) {n : ℕ} (p : Placement n)
    (g : Fin 14 → ℝ) (hperiod : ∑ i, g i = 2*Real.pi) (φ : ℝ)
    (ha : ∀ i : Fin 14, p.anchors i.val = circle (φ + anglePrefix g i))
    (i : Fin 14) :
    let d := angleData (targetAnchor source base shift reverseOwner 0) reverseOwner
    reflect reverseOwner (p.anchors ((transport source base shift reverseShell reverseOwner).anchor i.val)) =
      circle ((d.sign : ℝ)*(φ+anglePrefix g d.base) +
        anglePrefix (fun j => g (d.gap j)) i) := by
  let d := angleData (targetAnchor source base shift reverseOwner 0) reverseOwner
  have hd : d.Valid := Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (angle_checks _ _)
  change reflect d.reverse (p.anchors ((transport source base shift reverseShell reverseOwner).anchor i.val)) = _
  rw [transport_anchor, ha]
  exact circle_transport d hd g hperiod φ i

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph
