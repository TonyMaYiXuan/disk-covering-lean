module

public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope
public import DiskCovering.N23.Lower.Geometry.EarSevenPriceInput
public import DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice

@[expose] public section

/-! An actual short patch has two original rim-E bounds. If one of
its raw supports is the unique selected owner in the original cap,
that rim contributes at most 1/6. The other rim keeps the old zero-price
normal line. Two actual normal faces and the other actual patch then
consume the five remaining original charge arcs. Only the two old
normal3/patch3 certificates are used; no numerical record is added.
This price does not require a three-step fan, a lens radius, or a
patch-adjacency hypothesis.
-/
namespace DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice
open Root (U gapCap)

open Energy.SupportCapacity
noncomputable section

def normalCost : ℝ := (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
def patchCost : ℝ := (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)
def price : ℝ := (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)

theorem price_nonneg : 0≤price := by
  norm_num [price,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3]

theorem normal_envelope_bound {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 a≤normalCost+price*((gapCap : ℝ)-a) := by
  have h:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normal3_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  convert h using 1 <;>
    norm_num [normalCost,price,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normal3,
      DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap]; ring

/-- The raw support remains a genuine original charge. The paired
arc may be larger; only that proved ordering is used here.
-/
theorem half_patch_envelope_bound {a b : ℝ}
    (_ha : a∈physicalDomain U) (hb : b∈physicalDomain U) (hab : a≤b) :
    pricedEnvelope .J U 0 b/2≤patchCost+price*((gapCap : ℝ)-a) := by
  have h:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patch3_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap hb
  have hj : pricedEnvelope .J U 0 b≤2*(patchCost+price*((gapCap : ℝ)-b)) := by
    convert h using 1 <;>
      norm_num [patchCost,price,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patch3,
        DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap]; ring
  have hm:=mul_le_mul_of_nonneg_left hab price_nonneg
  nlinarith only [hj,hm]

theorem normal_bound {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u≤normalCost+price*((gapCap : ℝ)-a) := by
  have he:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) hu
  simp only [zero_mul,sub_zero] at he
  exact he.trans (normal_envelope_bound ha)

theorem half_patch_bound {a b u : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) (hab : a≤b)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    J U b u/2≤patchCost+price*((gapCap : ℝ)-a) := by
  have hj:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J hb
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) hu
  simp only [zero_mul,sub_zero] at hj
  have hc:=half_patch_envelope_bound ha hb hab
  linarith only [hj,hc]

/-- The selected cap endpoint is x. Only its rim is replaced by the
elementary 1/6 bound. The second original rim y keeps its E line;
it is not relabelled as a third actual normal face.
-/
theorem two_rim_one_endpoint_bound {x y u v : ℝ}
    (hx : x∈physicalDomain U) (hy : y∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) (hv : v∈Set.Icc (0 : ℝ) (1/2)) :
    E U x u+E U y v≤1/6+normalCost+price*((gapCap : ℝ)-y) := by
  have hx':=DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.normal_le_sixth hx hu
  have hy':=normal_bound hy hv
  linarith only [hx',hy']

/-- Five remaining original charges use three E lines (two actual
normal faces and the other short-ear rim), and two half-J lines for
the other actual patch. This is a zero-phase-price sum.
-/
theorem five_other_budget_of_sum {s : ℝ}
    (hs : 5/6-7*(gapCap : ℝ)≤s) :
    1/6+3*normalCost+2*patchCost+price*(5*(gapCap : ℝ)-s)≤197/200 := by
  have hmul:=mul_le_mul_of_nonneg_left hs price_nonneg
  have hfixed : (1/6 : ℝ)+3*normalCost+2*patchCost+
      price*(12*(gapCap : ℝ)-5/6)≤197/200 := by
    norm_num [normalCost,patchCost,price,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,
      DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap]
  nlinarith only [hmul,hfixed]

/-- The original cap contains exactly one of the six selected owners.
The other five selected arcs are disjoint from all three cap owners,
and the other seven original owner arcs are bounded by gapCap. The
actual consumer proves this resource identity; no full-charge premise
or local five-window geometry is required by this arithmetic gate.
-/
theorem five_other_budget {s γ : ℝ}
    (hresource : 1-7*(gapCap : ℝ)≤s+γ) (hcap : γ≤1/6) :
    1/6+3*normalCost+2*patchCost+price*(5*(gapCap : ℝ)-s)≤197/200 := by
  exact five_other_budget_of_sum (by linarith only [hresource,hcap])

theorem five_other_strict {s γ : ℝ}
    (hresource : 1-7*(gapCap : ℝ)≤s+γ) (hcap : γ≤1/6) :
    1/6+3*normalCost+2*patchCost+price*(5*(gapCap : ℝ)-s)<1 :=
  (five_other_budget hresource hcap).trans_lt (by norm_num)

/-- An optional wider-margin specialization when a complete five-owner
window has already produced a four-outside-arc resource. The main
non-unit-ear exclusion needs only five_other_budget above.
-/
theorem four_outside_budget {s δ : ℝ}
    (hresource : 1-6*maxArc U-δ≤s) (hδ : δ≤27/100) :
    1/3+2*normalCost+2*patchCost+price*(4*(gapCap : ℝ)-s)≤231/250 := by
  have hs : 1-6*(gapCap : ℝ)-27/100≤s := by
    linarith only [hresource,hδ,DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap]
  have hmul:=mul_le_mul_of_nonneg_left hs price_nonneg
  have hfixed : (1/3 : ℝ)+2*normalCost+2*patchCost+
      price*(10*(gapCap : ℝ)-73/100)≤231/250 := by
    norm_num [normalCost,patchCost,price,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,
      DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap]
  nlinarith only [hmul,hfixed]

end
end DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice
