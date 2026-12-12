module

public import DiskCovering.N27.Lower.Residual.PhaseFrame
meta import DiskCovering.N27.Lower.Residual.PhaseFrame
public import DiskCovering.N27.Lower.Residual.CellIncidence
meta import DiskCovering.N27.Lower.Residual.CellIncidence

@[expose] public section


/-! All rotations and reflections used by the two owner counts. The
physical owner map and the switch-anchor map differ by ONE step under
reflection. The original CyclicAngleTransport checker verifies the full
closed gap domain; these are not independently selected angular origins. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames

open DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.N27.Lower.Residual.SourcePathDomain
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

variable {B : ℕ} [NeZero B]

def owner (shift : Fin B) (reverse : Bool) (i : Fin B) : Fin B :=
  if reverse then shift-i else shift+i

def anchor (shift : Fin B) (reverse : Bool) (i : Fin B) : Fin B :=
  if reverse then shift-i-1 else shift+i

def gap (shift : Fin B) (reverse : Bool) (i : Fin B) : Fin B :=
  if reverse then anchor shift reverse i-1 else anchor shift reverse i

def inverseGap (shift : Fin B) (reverse : Bool) (i : Fin B) : Fin B :=
  if reverse then anchor shift reverse 0-i-1 else i-anchor shift reverse 0

def frame (shift : Fin B) (reverse : Bool) : Energy.Graph.Exact.CyclicAngleTransport.Data B where
  reverse := reverse
  anchor := anchor shift reverse
  gap := gap shift reverse
  inverseGap := inverseGap shift reverse
  base := anchor shift reverse 0
  period := fun i =>
    (if (inverseGap shift reverse 0).val < i.val then 1 else 0)-
      (if reverse then (-1 : ℤ) else 1)*
        ((if 0 < (anchor shift reverse i).val then 1 else 0)-
          (if 0 < (anchor shift reverse 0).val then 1 else 0))

def check (B : ℕ) [NeZero B] : Bool := decide (∀ (shift : Fin B) (reverse : Bool),
  (frame shift reverse).check = true ∧
    Function.Bijective (owner shift reverse) ∧
    Function.Bijective (anchor shift reverse) ∧
    ∀ i, (if reverse then SourcePathDomain.Cyclic.next (anchor shift reverse i)
      else anchor shift reverse i) = owner shift reverse i)

set_option maxHeartbeats 0 in
theorem sixteen_checked : check 16 = true := by native_decide

set_option maxHeartbeats 0 in
theorem seventeen_checked : check 17 = true := by native_decide

theorem checked (hB : B = 16 ∨ B = 17) : check B = true := by
  rcases hB with rfl|rfl
  · exact sixteen_checked
  · exact seventeen_checked

theorem frame_checked (hB : B = 16 ∨ B = 17) (shift : Fin B) (reverse : Bool) :
    (frame shift reverse).check = true :=
  ((of_decide_eq_true (checked hB)) shift reverse).1

/-- This is the exact physical owner carried by a normalized switch.
It includes the predecessor/successor change at the reflection seam. -/
theorem owner_identity (hB : B = 16 ∨ B = 17)
    (shift : Fin B) (reverse : Bool) (i : Fin B) :
    (if reverse then SourcePathDomain.Cyclic.next ((frame shift reverse).anchor i)
      else (frame shift reverse).anchor i) = owner shift reverse i :=
  ((of_decide_eq_true (checked hB)) shift reverse).2.2.2 i

theorem owners_bijective (hB : B = 16 ∨ B = 17) (shift : Fin B) (reverse : Bool) :
    Function.Bijective (owner shift reverse) :=
  ((of_decide_eq_true (checked hB)) shift reverse).2.1

/-- Compose the actual-to-word frame with one original source-map frame.
The order is physical outer frame after canonical inner frame. -/
def composeShift (outer : Fin B) (outerReverse : Bool) (inner : Fin B) : Fin B :=
  owner outer outerReverse inner

def composeReverse (outerReverse innerReverse : Bool) : Bool :=
  if outerReverse then !innerReverse else innerReverse

def composeCheck (B : ℕ) [NeZero B] : Bool := decide
  (∀ (outer inner : Fin B) (ro ri : Bool) (i : Fin B),
    owner (composeShift outer ro inner) (composeReverse ro ri) i =
      owner outer ro (owner inner ri i) ∧
    anchor (composeShift outer ro inner) (composeReverse ro ri) i =
      anchor outer ro (anchor inner ri i) ∧
    ({owner outer ro (anchor inner ri i),
        owner outer ro (SourcePathDomain.Cyclic.next (anchor inner ri i))} : Finset (Fin B)) =
      {anchor (composeShift outer ro inner) (composeReverse ro ri) i,
        SourcePathDomain.Cyclic.next (anchor (composeShift outer ro inner) (composeReverse ro ri) i)})

set_option maxHeartbeats 0 in
theorem compose_sixteen_checked : composeCheck 16 = true := by native_decide

set_option maxHeartbeats 0 in
theorem compose_seventeen_checked : composeCheck 17 = true := by native_decide

theorem compose_checked (hB : B = 16 ∨ B = 17) : composeCheck B = true := by
  rcases hB with rfl | rfl
  · exact compose_sixteen_checked
  · exact compose_seventeen_checked

theorem owner_composition (hB : B = 16 ∨ B = 17)
    (outer inner : Fin B) (ro ri : Bool) (i : Fin B) :
    owner (composeShift outer ro inner) (composeReverse ro ri) i =
      owner outer ro (owner inner ri i) :=
  ((of_decide_eq_true (compose_checked hB)) outer inner ro ri i).1

theorem anchor_composition (hB : B = 16 ∨ B = 17)
    (outer inner : Fin B) (ro ri : Bool) (i : Fin B) :
    anchor (composeShift outer ro inner) (composeReverse ro ri) i =
      anchor outer ro (anchor inner ri i) :=
  ((of_decide_eq_true (compose_checked hB)) outer inner ro ri i).2.1

/-- Both original owners incident to a switch remain the two owners of
the composed switch. Under an outer reflection their order is reversed. -/
theorem anchor_owner_pair_composition (hB : B = 16 ∨ B = 17)
    (outer inner : Fin B) (ro ri : Bool) (i : Fin B) :
    ({owner outer ro (anchor inner ri i),
        owner outer ro (SourcePathDomain.Cyclic.next (anchor inner ri i))} : Finset (Fin B)) =
      {anchor (composeShift outer ro inner) (composeReverse ro ri) i,
        SourcePathDomain.Cyclic.next (anchor (composeShift outer ro inner) (composeReverse ro ri) i)} :=
  ((of_decide_eq_true (compose_checked hB)) outer inner ro ri i).2.2

noncomputable section

/-- The entire CLOSED original gap domain is transported. Zero gaps and
every common boundary of later angle splits remain in the same domain. -/
theorem closed_domain (hB : B = 16 ∨ B = 17) (shift : Fin B) (reverse : Bool)
    (cap : ℚ) (g : Fin B → ℝ) (hg : Domain cap g) :
    Domain cap (fun i => g ((frame shift reverse).gap i)) :=
  (frame shift reverse).domain
    (Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (frame_checked hB shift reverse)) hg

theorem one_phase (hB : B = 16 ∨ B = 17) (shift : Fin B) (reverse : Bool)
    (g : Fin B → ℝ) (hperiod : ∑ i, g i = 2*Real.pi) (phi : ℝ) (i : Fin B) :
    reflect reverse (circle (phi+anglePrefix g ((frame shift reverse).anchor i))) =
      circle (((frame shift reverse).sign : ℝ)*
        (phi+anglePrefix g (frame shift reverse).base)+
          anglePrefix (fun j => g ((frame shift reverse).gap j)) i) :=
  circle_transport (frame shift reverse)
    (Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (frame_checked hB shift reverse))
    g hperiod phi i









end
end DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames
