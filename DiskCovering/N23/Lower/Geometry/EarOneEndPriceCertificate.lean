module

public import DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate

@[expose] public section

/-! A fixed E/J tangent pair for one normal/patch endpoint. Its two-arc
domain is eliminated by the two elementary lower bounds for `max`. -/
namespace DiskCovering.N23.Lower.Geometry.EarOneEndPriceCertificate
open Root (U gapCap)
open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.EarPriceCertificate DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate

structure Certificate where
  e : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  j : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  price : ℚ
  intercept : ℚ
  deriving DecidableEq, Repr

def excess (d : Certificate) : ℚ :=
  max 0 (2*d.price-(negativeSlope d.e).lo-(negativeSlope d.j).lo/2)

def Facts (d : Certificate) : Prop :=
  d.e.kind = .E ∧ d.j.kind = .J ∧ d.e.eta = d.j.eta ∧ d.e.anchor = d.j.anchor ∧
  0 ≤ d.price ∧ 0 ≤ (negativeSlope d.e).lo ∧ 2*d.price ≤ (negativeSlope d.j).lo ∧
  value d.e+value d.j/2+((negativeSlope d.e).hi+(negativeSlope d.j).hi/2)*d.e.anchor+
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

theorem sound {d : Certificate} (h : check d = true)
    (hA : maxArc U ≤ (gapCap : ℝ)) {c b : ℝ}
    (hc : c ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    pricedEnvelope .E U d.e.eta c+pricedEnvelope .J U d.e.eta (max c b)/2 ≤
      (d.intercept : ℝ)-(d.price : ℝ)*(c+b) := by
  obtain ⟨he,hj,hekind,hjkind,hη,ha,hq,hEl,hJl,hfinal⟩ := check_facts h
  have Hc := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope he hc
  have Hb := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hj (max_physical hc hb)
  have hqR : (0 : ℝ) ≤ d.price := by exact_mod_cast hq
  have hJ : 2*(d.price : ℝ) ≤ ((negativeSlope d.j).lo : ℝ) := by exact_mod_cast hJl
  have hp := mul_le_mul_of_nonneg_left (le_max_right c b) hqR
  have hm := mul_le_mul_of_nonneg_left (le_max_left c b)
    (show 0 ≤ ((negativeSlope d.j).lo : ℝ)/2-(d.price : ℝ) by linarith)
  have hexc₀ : (0 : ℝ) ≤ (excess d : ℝ) := by
    exact_mod_cast (le_max_left (0 : ℚ)
      (2*d.price-(negativeSlope d.e).lo-(negativeSlope d.j).lo/2))
  have hexc : 2*(d.price : ℝ)-((negativeSlope d.e).lo : ℝ)-((negativeSlope d.j).lo : ℝ)/2 ≤
      (excess d : ℝ) := by
    exact_mod_cast (le_max_right (0 : ℚ)
      (2*d.price-(negativeSlope d.e).lo-(negativeSlope d.j).lo/2))
  have hm₀ := mul_le_mul_of_nonneg_right hexc hc.1
  have hm₁ := mul_le_mul_of_nonneg_left (hc.2.trans hA) hexc₀
  have hf : (value d.e : ℝ)+(value d.j : ℝ)/2+
      (((negativeSlope d.e).hi : ℝ)+((negativeSlope d.j).hi : ℝ)/2)*(d.e.anchor : ℝ)+
      (excess d : ℝ)*(gapCap : ℝ) ≤ (d.intercept : ℝ) := by exact_mod_cast hfinal
  rw [hekind] at Hc
  rw [hjkind,← hη,← ha] at Hb
  simp only [value,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] at hf
  rw [← hη] at hf
  have hcomb :
      ((excess d : ℝ) * (gapCap : ℝ) - (excess d : ℝ) * c) +
      ((excess d : ℝ) * c - (2 * (d.price : ℝ) - ((negativeSlope d.e).lo : ℝ) -
        ((negativeSlope d.j).lo : ℝ) / 2) * c) +
      ((((negativeSlope d.j).lo : ℝ) / 2 - (d.price : ℝ)) * max c b -
        (((negativeSlope d.j).lo : ℝ) / 2 - (d.price : ℝ)) * c) +
      ((d.price : ℝ) * max c b - (d.price : ℝ) * b) =
      (excess d : ℝ) * (gapCap : ℝ) + ((negativeSlope d.e).lo : ℝ) * c +
        ((negativeSlope d.j).lo : ℝ) * max c b / 2 - (d.price : ℝ) * (c + b) := by ring
  linarith only [Hc,Hb,hp,hm,hm₀,hm₁,hf,hcomb]

end
end DiskCovering.N23.Lower.Geometry.EarOneEndPriceCertificate
