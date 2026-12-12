module

public import DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate

@[expose] public section

/-! A separate tangent for the original one-endpoint U/3U allowance.
The existing CapPoint checks the same endpoint's radial data. Its
auxiliary E payload is used only for those exact point enclosures. -/
namespace DiskCovering.N23.Lower.Geometry.CapAllowanceTangent
open Root (U gapCap)

open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.OneCapEnvelope DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate
noncomputable section

def first (a : ℝ) : ℝ := 1/2+DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profileFirst (distance a)*(U*radialFirst U a)

theorem le_tangent {a₀ a : ℝ}
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc U)) (ha : a ∈ physicalDomain U) :
    allowance a ≤ allowance a₀+first a₀*(a-a₀) := by
  have h₀ := distance_mem ⟨ha₀.1,ha₀.2.le⟩
  have hP := profile_le_tangent h₀ (distance_mem ha)
  have hR := distance_le_tangent ha₀ ha
  have hm := mul_le_mul_of_nonpos_left
    (show U*radialFirst U a₀*(a-a₀) ≤ distance a-distance a₀ by linarith only [hR])
    (profileFirst_nonpos h₀)
  unfold allowance first
  nlinarith only [hP,hm]

theorem first_contains {d : CapPoint} (h : capCheck d = true) :
    Contains (subBounds (pointBounds (1/2)) (capNegative d)) (first d.normal.anchor) := by
  have hh := subBounds_contains (pointBounds_contains (1/2 : ℚ)) (capNegative_contains h)
  have he := DiskCovering.N23.Lower.Geometry.OneCapEnvelope.first_eq (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem (cap_parts h).1)
  have hid : first d.normal.anchor = 1/2-
      (Real.sin (Real.pi*(d.normal.anchor : ℝ))*radialT U d.normal.anchor*
        ((distance d.normal.anchor)^2+9*U^2-1)*U)/
      (4*radialRoot U d.normal.anchor*(distance d.normal.anchor)^2*
        DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profileRoot (distance d.normal.anchor)) := by
    unfold DiskCovering.N23.Lower.Geometry.OneCapEnvelope.first at he
    unfold first
    linarith only [he]
  rw [hid]
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hh
  exact hh

theorem affine_bound {d : CapPoint} {price cost : ℚ} (h : capCheck d = true)
    (hgate : d.normal.anchor/2+d.beta+price*d.normal.anchor+
      (mulBounds
        (addBounds (pointBounds price) (subBounds (pointBounds (1/2)) (capNegative d)))
        ⟨-d.normal.anchor,gapCap-d.normal.anchor⟩).hi ≤ cost)
    (hA : maxArc U ≤ (gapCap : ℝ)) {a : ℝ} (ha : a ∈ physicalDomain U) :
    allowance a ≤ (cost : ℝ)-(price : ℝ)*a := by
  have hat := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem (cap_parts h).1
  have ht := le_tangent hat ha
  have hv := cap_profile_upper h
  have hd := first_contains h
  have he := addBounds_contains (pointBounds_contains price) hd
  have hr : Contains ⟨-d.normal.anchor,gapCap-d.normal.anchor⟩
      (a-(d.normal.anchor : ℝ)) := by
    constructor
    · push_cast
      linarith only [ha.1]
    · push_cast
      linarith only [ha.2,hA]
  have hm := (mulBounds_contains he hr).2
  have hg : (d.normal.anchor : ℝ)/2+(d.beta : ℝ)+
      (price : ℝ)*(d.normal.anchor : ℝ)+
      ((mulBounds
        (addBounds (pointBounds price) (subBounds (pointBounds (1/2)) (capNegative d)))
        ⟨-d.normal.anchor,gapCap-d.normal.anchor⟩).hi : ℝ) ≤ (cost : ℝ) := by
    exact_mod_cast hgate
  change ((price : ℝ)+first d.normal.anchor)*(a-(d.normal.anchor : ℝ)) ≤
      ((mulBounds
        (addBounds (pointBounds price) (subBounds (pointBounds (1/2)) (capNegative d)))
        ⟨-d.normal.anchor,gapCap-d.normal.anchor⟩).hi : ℝ) at hm
  unfold allowance at ht ⊢
  nlinarith only [ht,hv,hm,hg]

end
end DiskCovering.N23.Lower.Geometry.CapAllowanceTangent
