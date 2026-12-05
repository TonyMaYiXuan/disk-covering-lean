module

public import DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate
public import DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate

@[expose] public section

/-! Seven actual support arcs for three normal faces followed by two adjacent
patch faces.  The two patches share their middle endpoint and each keeps its
own single chord phase.  Only the seven coefficients of one supporting plane
are rounded; this is not a subdivision of the configuration space. -/
namespace DiskCovering.N23.Geometry.EarAdjacentPriceCertificate
open SupportCapacity DiskCovering.Interval EarJointEnvelope
open scoped BigOperators

structure Certificate where
  normal : EarPriceCertificate.Certificate
  common : EarJointPriceCertificate.Certificate
  theta : ℚ
  price : ℚ
  intercept : ℚ
  deriving DecidableEq, Repr

def valueE (d : EarPriceCertificate.Certificate) : ℚ :=
  d.value-d.eta*d.phase+(EarPriceCertificate.phaseError d).hi

def coefficients (d : Certificate) : Fin 7 → ℚ := ![
  (EarPriceCertificate.negativeSlope d.normal).lo,
  (EarPriceCertificate.negativeSlope d.common.left).lo+d.theta*(EarJointPriceCertificate.negativeLeft d.common).lo,
  (EarPriceCertificate.negativeSlope d.common.left).lo+d.theta*(EarJointPriceCertificate.negativeLeft d.common).lo,
  (1-d.theta)*(EarJointPriceCertificate.negativeLeft d.common).lo,
  (1-d.theta)*(EarJointPriceCertificate.negativeLeft d.common).lo,
  (EarJointPriceCertificate.negativeRight d.common).lo,
  (EarJointPriceCertificate.negativeRight d.common).lo]

def constantTerm (d : Certificate) : ℚ :=
  valueE d.normal+2*valueE d.common.left+2*EarJointPriceCertificate.upperValue d.common+
  (EarPriceCertificate.negativeSlope d.normal).hi*d.normal.anchor+
  2*((EarPriceCertificate.negativeSlope d.common.left).hi+
    (EarJointPriceCertificate.negativeLeft d.common).hi)*d.common.left.anchor+
  2*(EarJointPriceCertificate.negativeRight d.common).hi*d.common.right.anchor

def roundingLoss (d : Certificate) : ℚ :=
  ∑ i : Fin 7, max 0 (d.price-coefficients d i)*gapCap

def Facts (d : Certificate) : Prop :=
  d.normal.kind=.E ∧ d.common.left.kind=.E ∧ d.normal.eta=d.common.left.eta ∧
  0≤d.theta ∧ d.theta≤1 ∧ 0≤d.price ∧
  0≤(EarJointPriceCertificate.negativeLeft d.common).lo ∧
  0≤(EarJointPriceCertificate.negativeRight d.common).lo ∧
  constantTerm d+roundingLoss d≤d.intercept ∧
  d.intercept-d.price*(1-7*gapCap)+2*d.normal.eta<1

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts; infer_instance

def check (d : Certificate) : Bool :=
  EarPriceCertificate.check d.normal && EarJointPriceCertificate.check d.common && decide (Facts d)

theorem check_facts {d : Certificate} (h : check d = true) :
    EarPriceCertificate.check d.normal = true ∧ EarJointPriceCertificate.check d.common = true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

/-- Coordinates are the middle N, the other two N, their two opposite
patch ports, and the two patch ports at the common endpoint. -/
def capacity (η : ℝ) (a : Fin 7 → ℝ) : ℝ :=
  pricedEnvelope .E U η (a 0)+pricedEnvelope .E U η (a 1)+pricedEnvelope .E U η (a 2)+
    joint η (max (a 2) (a 3)) (max (a 5) (a 6))+
    joint η (max (a 1) (a 4)) (max (a 5) (a 6))

private theorem max_combo {θ x y : ℝ} (hθ₀ : 0≤θ) (hθ₁ : θ≤1) :
    θ*x+(1-θ)*y≤max x y := by
  have hx := mul_le_mul_of_nonneg_left (le_max_left x y) hθ₀
  have hy := mul_le_mul_of_nonneg_left (le_max_right x y) (show 0≤1-θ by linarith)
  nlinarith only [hx,hy]

theorem supporting_plane {d : Certificate} (h : check d = true) {a : Fin 7 → ℝ}
    (ha : ∀ i, a i ∈ physicalDomain U) :
    capacity d.normal.eta a ≤ (constantTerm d : ℝ)-∑ i : Fin 7,(coefficients d i : ℝ)*a i := by
  obtain ⟨hn,hc,hkn,hkx,hη,hθ₀,hθ₁,hq,hK,hL,_⟩ := check_facts h
  have hx := (EarJointPriceCertificate.check_facts hc).1
  have ht := EarPriceCertificate.linear_envelope hn (ha 0)
  have h₁ := EarPriceCertificate.linear_envelope hx (ha 1)
  have h₂ := EarPriceCertificate.linear_envelope hx (ha 2)
  have hp := EarJointPriceCertificate.linear_joint hc
    (EarMixedPriceCertificate.max_physical (ha 2) (ha 3))
    (EarMixedPriceCertificate.max_physical (ha 5) (ha 6))
  have hq' := EarJointPriceCertificate.linear_joint hc
    (EarMixedPriceCertificate.max_physical (ha 1) (ha 4))
    (EarMixedPriceCertificate.max_physical (ha 5) (ha 6))
  have hθ₀R : (0 : ℝ)≤d.theta := by exact_mod_cast hθ₀
  have hθ₁R : (d.theta : ℝ)≤1 := by exact_mod_cast hθ₁
  have hKR : (0 : ℝ)≤(EarJointPriceCertificate.negativeLeft d.common).lo := by exact_mod_cast hK
  have hLR : (0 : ℝ)≤(EarJointPriceCertificate.negativeRight d.common).lo := by exact_mod_cast hL
  have hm₁ := mul_le_mul_of_nonneg_left (max_combo (x := a 2) (y := a 3) hθ₀R hθ₁R) hKR
  have hm₂ := mul_le_mul_of_nonneg_left (max_combo (x := a 1) (y := a 4) hθ₀R hθ₁R) hKR
  have hm₃ := mul_le_mul_of_nonneg_left (le_max_left (a 5) (a 6)) hLR
  have hm₄ := mul_le_mul_of_nonneg_left (le_max_right (a 5) (a 6)) hLR
  rw [hkn] at ht
  rw [hkx,←hη] at h₁ h₂
  rw [←hη] at hp hq'
  simp only [capacity,constantTerm,valueE,coefficients,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one] at *
  simp only [Fin.reduceSucc,add_zero] at *
  rw [← hη]
  have hid₁ :
      2*(↑(EarPriceCertificate.negativeSlope d.common.left).hi+
          ↑(EarJointPriceCertificate.negativeLeft d.common).hi)*(d.common.left.anchor : ℝ) =
      2*(↑(EarPriceCertificate.negativeSlope d.common.left).hi*(d.common.left.anchor : ℝ))+
        2*(↑(EarJointPriceCertificate.negativeLeft d.common).hi*(d.common.left.anchor : ℝ)) := by ring
  have hid₂ :
      (↑(EarPriceCertificate.negativeSlope d.common.left).lo+
          ↑d.theta*↑(EarJointPriceCertificate.negativeLeft d.common).lo)*a 1+
      ((↑(EarPriceCertificate.negativeSlope d.common.left).lo+
          ↑d.theta*↑(EarJointPriceCertificate.negativeLeft d.common).lo)*a 2+
        ((1-↑d.theta)*↑(EarJointPriceCertificate.negativeLeft d.common).lo*a 3+
          (1-↑d.theta)*↑(EarJointPriceCertificate.negativeLeft d.common).lo*a 4)) =
      ↑(EarPriceCertificate.negativeSlope d.common.left).lo*a 1+
      ↑(EarPriceCertificate.negativeSlope d.common.left).lo*a 2+
      ↑(EarJointPriceCertificate.negativeLeft d.common).lo*(↑d.theta*a 2+(1-↑d.theta)*a 3)+
      ↑(EarJointPriceCertificate.negativeLeft d.common).lo*(↑d.theta*a 1+(1-↑d.theta)*a 4) := by ring
  linarith only [ht,h₁,h₂,hp,hq',hm₁,hm₂,hm₃,hm₄,hid₁,hid₂]

theorem sound {d : Certificate} (h : check d = true)
    (hA : maxArc U ≤ (gapCap : ℝ)) {a : Fin 7 → ℝ}
    (ha : ∀ i, a i ∈ physicalDomain U) :
    capacity d.normal.eta a ≤ (d.intercept : ℝ)-(d.price : ℝ)*∑ i : Fin 7,a i := by
  have hp := supporting_plane h ha
  have hround (i : Fin 7) :
      ((d.price : ℝ)-(coefficients d i : ℝ))*a i≤
      ((max 0 (d.price-coefficients d i) : ℚ) : ℝ)*(gapCap : ℝ) := by
    have hm : (d.price : ℝ)-(coefficients d i : ℝ)≤((max 0 (d.price-coefficients d i) : ℚ) : ℝ) := by
      exact_mod_cast le_max_right (0 : ℚ) (d.price-coefficients d i)
    have hpos : (0 : ℝ)≤((max 0 (d.price-coefficients d i) : ℚ) : ℝ) := by
      exact_mod_cast le_max_left (0 : ℚ) (d.price-coefficients d i)
    exact (mul_le_mul_of_nonneg_right hm (ha i).1).trans
      (mul_le_mul_of_nonneg_left ((ha i).2.trans hA) hpos)
  have hs := Finset.sum_le_sum (fun (i : Fin 7) (_ : i∈Finset.univ) => hround i)
  have hfinal : (constantTerm d : ℝ)+(roundingLoss d : ℝ)≤(d.intercept : ℝ) := by
    exact_mod_cast (check_facts h).2.2.2.2.2.2.2.2.2.2.1
  have he : (∑ i : Fin 7,((d.price : ℝ)-(coefficients d i : ℝ))*a i) =
      (d.price : ℝ)*(∑ i : Fin 7,a i)-∑ i : Fin 7,(coefficients d i : ℝ)*a i := by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  have hr : (∑ i : Fin 7,((max 0 (d.price-coefficients d i) : ℚ) : ℝ)*(gapCap : ℝ)) =
      (roundingLoss d : ℝ) := by simp only [roundingLoss,Rat.cast_sum,Rat.cast_mul]
  rw [he,hr] at hs
  linarith only [hp,hs,hfinal]

theorem budget_strict {d : Certificate} (h : check d = true)
    (hA : maxArc U ≤ (gapCap : ℝ)) {a : Fin 7 → ℝ} {lengthBudget : ℝ}
    (ha : ∀ i, a i ∈ physicalDomain U)
    (harcs : 1-7*(gapCap : ℝ)≤∑ i : Fin 7,a i) (hlen : lengthBudget≤2) :
    capacity d.normal.eta a+(d.normal.eta : ℝ)*lengthBudget<1 := by
  obtain ⟨hn,hc,hkn,hkx,hη,hθ₀,hθ₁,hq,hK,hL,hfinal,hstrict⟩ := check_facts h
  have hp := sound h hA ha
  have hqR : (0 : ℝ)≤d.price := by exact_mod_cast hq
  have hηR := (EarPriceCertificate.eta_mem hn).1
  have hs := mul_le_mul_of_nonneg_left harcs hqR
  have hl := mul_le_mul_of_nonneg_left hlen hηR
  have hstrictR : (d.intercept : ℝ)-(d.price : ℝ)*(1-7*(gapCap : ℝ))+2*(d.normal.eta : ℝ)<1 := by
    exact_mod_cast hstrict
  linarith only [hp,hs,hl,hstrictR]

end
end DiskCovering.N23.Geometry.EarAdjacentPriceCertificate
