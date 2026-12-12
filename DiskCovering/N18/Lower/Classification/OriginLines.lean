module

public import DiskCovering.N18.Lower.Classification.Origin
public import DiskCovering.N18.Lower.Classification.CapacityData

@[expose] public section

/-! The original F/J lines are now actual finite certificates, rather than
additional support-line assumptions of the circle-budget theorem. The
remaining inputs state exactly the physical shadow bounds to be constructed
from the same origin-covering vertex and its two incident face witnesses. -/

namespace DiskCovering.N18.Lower.Classification.Origin
open Root (arcCapA)

open scoped BigOperators
open DiskCovering.N18.Lower.Classification.Capacity

theorem actual_six_cycle_exclusion (arc shadow : Fin 6 → ℝ)
    (incident : Finset (Fin 6)) (hcount : incident.card = 2)
    (hresource : 1 - 5 * (arcCapA : ℝ) ≤ ∑ i, arc i)
    (hcover : 1 ≤ ∑ i, shadow i)
    (hordinary : ∀ i ∉ incident, arc i ∈ domain .F ∧ shadow i ≤ value .F (arc i))
    (horigin : ∀ i ∈ incident, arc i ∈ domain .J ∧ shadow i ≤ value .J (arc i)) :
    False := by
  apply six_cycle_origin_exclusion arc shadow incident hcount hresource hcover
  · intro i hi
    have hb := DiskCovering.N18.Lower.Classification.CapacityData.line2_sound (arc i) (hordinary i hi).1
    have hs := (hordinary i hi).2
    change shadow i + (21 / 5) * arc i < 679 / 1250
    linarith
  · intro i hi
    have hb := DiskCovering.N18.Lower.Classification.CapacityData.line3_sound (arc i) (horigin i hi).1
    have hs := (horigin i hi).2
    change shadow i + (21 / 5) * arc i < 993 / 2000
    linarith

theorem actual_five_cycle_exclusion (arc shadow : Fin 5 → ℝ)
    (incident : Finset (Fin 5)) (hcount : incident.card = 2)
    (hresource : 1 - 7 * (arcCapA : ℝ) ≤ ∑ i, arc i)
    (hcover : 1 ≤ ∑ i, shadow i)
    (hordinary : ∀ i ∉ incident, arc i ∈ domain .F ∧ shadow i ≤ value .F (arc i))
    (horigin : ∀ i ∈ incident, arc i ∈ domain .J ∧ shadow i ≤ value .J (arc i)) :
    False := by
  apply five_cycle_origin_exclusion arc shadow incident hcount hresource hcover
  · intro i hi
    have hb := DiskCovering.N18.Lower.Classification.CapacityData.line0_sound (arc i) (hordinary i hi).1
    have hs := (hordinary i hi).2
    change shadow i + (3 / 2) * arc i < 3053 / 10000
    linarith
  · intro i hi
    have hb := DiskCovering.N18.Lower.Classification.CapacityData.line1_sound (arc i) (horigin i hi).1
    have hs := (horigin i hi).2
    change shadow i + (3 / 2) * arc i < 1477 / 5000
    linarith

end DiskCovering.N18.Lower.Classification.Origin
