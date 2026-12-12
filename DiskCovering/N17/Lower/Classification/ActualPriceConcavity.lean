module

public import DiskCovering.N17.Lower.Classification.ActualPriceModel
public import DiskCovering.N17.Lower.Classification.ArcBounds
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent
public import DiskCovering.N17.Lower.Energy.RadialArcPriceCertificate

@[expose] public section

/-!
# Real-owner binding for the one-third full-domain price theorem

The actual quadratic anchor condition itself implies that an arc lies in
`[0, asin(U)/pi]`.  The rounded cap `193/2000` is NOT substituted for that
physical domain.  The same condition then selects the lower radial root;
no equality or harmonic condition on the real owner is assumed.

Q uses the original convexly weighted near/far-anchor hypothesis and a
checked concavity bracket on its own domain.
-/
namespace DiskCovering.N17.Lower.Classification.ActualPrice

open DiskCovering.N17.Lower.Classification.DirectCertificate
open DiskCovering.Energy.SupportCapacity

namespace Concavity

abbrev Tangent := DiskCovering.Energy.SupportCapacity.TangentCertificate.Certificate

def basicKind : PriceKind → BasicKind
  | .g => .G
  | .f | .q => .F

theorem basicKind_admissible (k : PriceKind) : DiskCovering.Energy.SupportCapacity.ThirdRadius.Admissible (basicKind k) := by
  cases k <;> simp [basicKind,DiskCovering.Energy.SupportCapacity.ThirdRadius.Admissible]

noncomputable section

theorem radius_pos : (0:ℝ) < U := by norm_num [U]
theorem radius_lt_third : (U:ℝ) < 1/3 := by norm_num [U]

theorem physical_max_le_cap : maxArc (U:ℝ) ≤ (193/2000:ℝ) := by
  have h := arcsin_lt_arc_cap radius_pos.le (show (U:ℝ) ≤ structuralUpper by
    norm_num [U,structuralUpper])
  apply (div_le_iff₀ Real.pi_pos).mpr
  simpa only [arcTurnCap,mul_comm] using h.le

/-- The quadratic controls sine on the positive half-circle; this closes
the domain gap between the exact physical endpoint and the rounded cap. -/
theorem physical_of_quadratic {a t : ℝ}
    (ha : 0 ≤ a ∧ a ≤ (193/2000:ℝ))
    (hquad : 1+t^2-2*Real.cos (Real.pi*a)*t ≤ (U:ℝ)^2) :
    a ∈ physicalDomain (U:ℝ) := by
  have hθ0 : 0 ≤ Real.pi*a := mul_nonneg Real.pi_pos.le ha.1
  have hθh : Real.pi*a ≤ Real.pi/2 := by nlinarith [Real.pi_pos]
  have hs0 : 0 ≤ Real.sin (Real.pi*a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hcircle := Real.cos_sq_add_sin_sq (Real.pi*a)
  have hs2 : (Real.sin (Real.pi*a))^2 ≤ (U:ℝ)^2 := by
    nlinarith [sq_nonneg (t-Real.cos (Real.pi*a))]
  have hsU := nonneg_le_of_sq_le hs0 radius_pos.le hs2
  have h := Real.arcsin_le_arcsin hsU
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hθh] at h
  refine ⟨ha.1,?_⟩
  apply (le_div_iff₀ Real.pi_pos).mpr
  simpa only [mul_comm] using h

theorem physical_of_conditions {kind : PriceKind} (hkind : kind ≠ .q)
    {a t : ℝ} (ha : 0 ≤ a ∧ a ≤ (domainEnd kind:ℝ))
    (howner : RadialConditions kind a t) : a ∈ physicalDomain (U:ℝ) := by
  cases kind with
  | f => exact physical_of_quadratic (by simpa [domainEnd] using ha) howner
  | g => exact physical_of_quadratic (by simpa [domainEnd] using ha) howner
  | q => exact (hkind rfl).elim

/-- Every real owner, not just a minimizing radial owner, obeys the same
capacity bound.  The signs required for division follow from U < 1/3. -/
theorem radialValue_le_capacity {kind : PriceKind} (hkind : kind ≠ .q)
    {a t : ℝ} (ha : a ∈ physicalDomain (U:ℝ))
    (howner : RadialConditions kind a t) :
    radialValue kind t ≤ basicCapacity (basicKind kind) (U:ℝ) a := by
  have hquad : 1+t^2-2*Real.cos (Real.pi*a)*t ≤ (U:ℝ)^2 := by
    cases kind with
    | f => exact howner
    | g => exact howner
    | q => exact (hkind rfl).elim
  have hroot := DiskCovering.Energy.SupportCapacity.ThirdRadius.owner_above_radial radius_pos radius_lt_third ha hquad
  have hT := (DiskCovering.Energy.SupportCapacity.ThirdRadius.radial_bounds radius_pos radius_lt_third ha).2.2.2.2
  have hU0 : (U:ℝ) ≠ 0 := radius_pos.ne'
  have hrootEq : outerRadius (U:ℝ) a = (U:ℝ)*radialT (U:ℝ) a := by
    unfold radialT
    field_simp [hU0]
  have hmin : 2*(U:ℝ) < outerRadius (U:ℝ) a := by
    rw [hrootEq]
    nlinarith [mul_pos radius_pos (sub_pos.mpr hT)]
  have htU : 0 < t-(U:ℝ) := by linarith [radius_pos]
  have hbaseU : 0 < outerRadius (U:ℝ) a-(U:ℝ) := by linarith [radius_pos]
  have hbase0 : 0 < outerRadius (U:ℝ) a := by linarith [radius_pos]
  have hdenF : radialT (U:ℝ) a-1 ≠ 0 := by linarith
  have hdenG : radialT (U:ℝ) a ≠ 0 := by linarith
  cases kind with
  | f =>
    have hrat := div_le_div_of_nonneg_left radius_pos.le hbaseU
      (show outerRadius (U:ℝ) a-(U:ℝ) ≤ t-(U:ℝ) by linarith)
    have heq : (U:ℝ)/(outerRadius (U:ℝ) a-(U:ℝ)) =
        1/(radialT (U:ℝ) a-1) := by
      rw [hrootEq, show (U:ℝ)*radialT (U:ℝ) a-(U:ℝ) =
        (U:ℝ)*(radialT (U:ℝ) a-1) by ring]
      field_simp [hU0,hdenF]
    rw [heq] at hrat
    have h := div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hrat) Real.pi_pos.le
    simpa [radialValue,basicKind,basicCapacity,profile,DiskCovering.Energy.SupportCapacity.BasicKind.shift,DiskCovering.Energy.SupportCapacity.BasicKind.span] using h
  | g =>
    have hrat := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) radius_pos.le) hbase0 hroot
    have heq : 2*(U:ℝ)/outerRadius (U:ℝ) a = 2/radialT (U:ℝ) a := by
      rw [hrootEq]
      field_simp [hU0,hdenG]
    rw [heq] at hrat
    have h := div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hrat) Real.pi_pos.le
    simpa [radialValue,basicKind,basicCapacity,profile,DiskCovering.Energy.SupportCapacity.BasicKind.shift,DiskCovering.Energy.SupportCapacity.BasicKind.span] using h
  | q => exact (hkind rfl).elim

/-- Full continuous soundness for one original F/G price.  All data
identity fields are supplied by the finite actual-input checker below. -/
theorem price_bound (p : Price) (d : Tangent) (hkind : p.kind ≠ .q)
    (hk : d.kind = basicKind p.kind) (hp : d.price = p.price)
    (hu : d.intercept = p.upper)
    (hc : DiskCovering.Energy.SupportCapacity.TangentCertificate.check U (193/2000) d = true)
    {a t : ℝ} (ha : 0 ≤ a ∧ a ≤ (domainEnd p.kind:ℝ))
    (ht : RadialConditions p.kind a t) :
    radialValue p.kind t+(p.price:ℝ)*a ≤ (p.upper:ℝ) := by
  have hphys := physical_of_conditions hkind ha ht
  have howner := radialValue_le_capacity hkind hphys ht
  have hcap : maxArc (U:ℝ) ≤ ((193/2000:ℚ):ℝ) := by
    norm_num
    exact physical_max_le_cap
  have hcapacity := DiskCovering.Energy.SupportCapacity.TangentCertificate.sound_third hc radius_lt_third
    (by rw [hk]; exact basicKind_admissible _) hcap hphys
  rw [hk,hp,hu] at hcapacity
  linarith

end
end Concavity

/-- Checked brackets for Q and checked tangents for F/G. -/
inductive PriceEvidence where
  | bracket (p : Price) (d : DiskCovering.N17.Lower.Energy.RadialArcPrice.Certificate)
  | tangent (p : Price) (d : Concavity.Tangent)
  deriving DecidableEq, Repr

def PriceEvidence.source : PriceEvidence → Price
  | .bracket p _ => p
  | .tangent p _ => p

def PriceEvidence.check : PriceEvidence → Bool
  | .bracket p d =>
    decide (p.kind = .q) && DiskCovering.N17.Lower.Energy.RadialArcPrice.check d U (3*U) (17/20) (domainEnd .q) p.price p.upper
  | .tangent p d =>
    decide (p.kind ≠ .q ∧ d.kind = Concavity.basicKind p.kind ∧
      d.price = p.price ∧ d.intercept = p.upper ∧ p.reference = some d.anchor) &&
      DiskCovering.Energy.SupportCapacity.TangentCertificate.check U (193/2000) d

theorem PriceEvidence.sound (d : PriceEvidence) (hc : d.check = true)
    {a t : ℝ} (ha : 0 ≤ a ∧ a ≤ (domainEnd d.source.kind:ℝ))
    (ht : RadialConditions d.source.kind a t) :
    radialValue d.source.kind t+(d.source.price:ℝ)*a ≤ (d.source.upper:ℝ) := by
  cases d with
  | bracket p d =>
    obtain ⟨hk, hd⟩ := Bool.and_eq_true_iff.mp hc
    have hkind : p.kind = .q := of_decide_eq_true hk
    simp only [PriceEvidence.source] at ha ht ⊢
    rw [hkind] at ha ht ⊢
    have hw : DiskCovering.N17.Lower.Energy.RadialArcPrice.Weighted (U:ℝ) ((3*U:ℚ):ℝ) a t := by
      intro w hw₀ hw₁
      have h := ht w hw₀ hw₁
      simp only [weightedNormSq] at h
      push_cast
      linear_combination h
    exact DiskCovering.N17.Lower.Energy.RadialArcPrice.sound hd ha.2 hw
  | tangent p d =>
    obtain ⟨hb,hd⟩ := Bool.and_eq_true_iff.mp hc
    have hb' : p.kind ≠ .q ∧ d.kind = Concavity.basicKind p.kind ∧
        d.price = p.price ∧ d.intercept = p.upper ∧ p.reference = some d.anchor :=
      of_decide_eq_true hb
    exact Concavity.price_bound p d hb'.1 hb'.2.1 hb'.2.2.1 hb'.2.2.2.1 hd ha ht

end DiskCovering.N17.Lower.Classification.ActualPrice
