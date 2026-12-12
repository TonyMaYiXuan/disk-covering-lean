module

public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! One E/J supporting-line pair controls both ends of a normal edge.
This proves the endpoint synchronization price directly.  No joint
concavity of `max`, global derivative comparison, or numerical optimizer
is an input.  The only inequalities on the three physical arcs are
`max c b ≥ c` and `max c b ≥ b`.
-/
namespace DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate
open Root (U gapCap)
open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.EarPriceCertificate

structure Certificate where
  e : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  j : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  price : ℚ
  intercept : ℚ
  deriving DecidableEq, Repr

def value (d : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ :=
  d.value-d.eta*d.phase+(phaseError d).hi
def excess (d : Certificate) : ℚ :=
  max 0 (3*d.price-(negativeSlope d.e).lo-(negativeSlope d.j).lo)

def Facts (d : Certificate) : Prop :=
  d.e.kind = .E ∧ d.j.kind = .J ∧ d.e.eta = d.j.eta ∧ d.e.anchor = d.j.anchor ∧
  0 ≤ d.price ∧ 0 ≤ (negativeSlope d.e).lo ∧ 2*d.price ≤ (negativeSlope d.j).lo ∧
  value d.e+value d.j+((negativeSlope d.e).hi+(negativeSlope d.j).hi)*d.e.anchor+
    excess d*gapCap ≤ d.intercept

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts; infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.e && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.j && decide (Facts d)

theorem check_facts {d : Certificate} (h : check d = true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.e = true ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.j = true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

theorem max_physical {a b : ℝ} (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    max a b ∈ physicalDomain U :=
  ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩

theorem sound {d : Certificate} (h : check d = true)
    (hA : maxArc U ≤ (gapCap : ℝ)) {c b₀ b₁ : ℝ}
    (hc : c ∈ physicalDomain U) (h₀ : b₀ ∈ physicalDomain U) (h₁ : b₁ ∈ physicalDomain U) :
    pricedEnvelope .E U d.e.eta c+
      (pricedEnvelope .J U d.e.eta (max c b₀)+pricedEnvelope .J U d.e.eta (max c b₁))/2 ≤
      (d.intercept : ℝ)-(d.price : ℝ)*(c+b₀+b₁) := by
  obtain ⟨he,hj,hekind,hjkind,hη,ha,hq,hEl,hJl,hfinal⟩ := check_facts h
  have Hc := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope he hc
  have H₀ := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hj (max_physical hc h₀)
  have H₁ := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hj (max_physical hc h₁)
  have hqR : (0 : ℝ) ≤ d.price := by exact_mod_cast hq
  have hJ : 2*(d.price : ℝ) ≤ ((negativeSlope d.j).lo : ℝ) := by exact_mod_cast hJl
  have hsum₀ : b₀+b₁ ≤ max c b₀+max c b₁ := add_le_add (le_max_right _ _) (le_max_right _ _)
  have hsum₁ : 2*c ≤ max c b₀+max c b₁ := by
    linarith only [le_max_left c b₀,le_max_left c b₁]
  have hprice := mul_le_mul_of_nonneg_left hsum₀ hqR
  have hmax := mul_le_mul_of_nonneg_left hsum₁
    (show 0 ≤ ((negativeSlope d.j).lo : ℝ)/2-(d.price : ℝ) by linarith)
  have hexc₀ : (0 : ℝ) ≤ (excess d : ℝ) := by
    exact_mod_cast (le_max_left (0 : ℚ) (3*d.price-(negativeSlope d.e).lo-(negativeSlope d.j).lo))
  have hexc : 3*(d.price : ℝ)-((negativeSlope d.e).lo : ℝ)-((negativeSlope d.j).lo : ℝ) ≤
      (excess d : ℝ) := by
    exact_mod_cast (le_max_right (0 : ℚ) (3*d.price-(negativeSlope d.e).lo-(negativeSlope d.j).lo))
  have hm₀ := mul_le_mul_of_nonneg_right hexc hc.1
  have hm₁ := mul_le_mul_of_nonneg_left (hc.2.trans hA) hexc₀
  have hf : (value d.e : ℝ)+(value d.j : ℝ)+
      (((negativeSlope d.e).hi : ℝ)+((negativeSlope d.j).hi : ℝ))*(d.e.anchor : ℝ)+
      (excess d : ℝ)*(gapCap : ℝ) ≤ (d.intercept : ℝ) := by exact_mod_cast hfinal
  rw [hekind] at Hc
  rw [hjkind, ← hη, ← ha] at H₀ H₁
  simp only [value,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] at hf
  rw [← hη] at hf
  have hcomb :
      ((d.e.value : ℝ) - d.e.eta * d.e.phase + (phaseError d.e).hi +
        (negativeSlope d.e).hi * d.e.anchor - (negativeSlope d.e).lo * c) +
      (((d.j.value : ℝ) - d.e.eta * d.j.phase + (phaseError d.j).hi +
        (negativeSlope d.j).hi * d.e.anchor - (negativeSlope d.j).lo * max c b₀) +
       ((d.j.value : ℝ) - d.e.eta * d.j.phase + (phaseError d.j).hi +
        (negativeSlope d.j).hi * d.e.anchor - (negativeSlope d.j).lo * max c b₁)) / 2 +
      (d.price : ℝ) * (c + b₀ + b₁) +
      ((d.price : ℝ) * (max c b₀ + max c b₁) - (d.price : ℝ) * (b₀ + b₁)) +
      (((negativeSlope d.j).lo / 2 - (d.price : ℝ)) * (max c b₀ + max c b₁) -
        ((negativeSlope d.j).lo / 2 - (d.price : ℝ)) * (2 * c)) +
      ((excess d : ℝ) * c -
        (3 * (d.price : ℝ) - (negativeSlope d.e).lo - (negativeSlope d.j).lo) * c) +
      ((excess d : ℝ) * (gapCap : ℝ) - (excess d : ℝ) * c) =
      ((d.e.value : ℝ) - d.e.eta * d.e.phase + (phaseError d.e).hi +
        ((d.j.value : ℝ) - d.e.eta * d.j.phase + (phaseError d.j).hi) +
        ((negativeSlope d.e).hi + (negativeSlope d.j).hi) * d.e.anchor +
        (excess d : ℝ) * (gapCap : ℝ)) := by ring
  linarith only [Hc,H₀,H₁,hprice,hmax,hm₀,hm₁,hf,hcomb]

end
end DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate
