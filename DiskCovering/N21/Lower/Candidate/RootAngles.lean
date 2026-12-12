module

public import DiskCovering.N21.Lower.Candidate.HessianDomain
meta import DiskCovering.N21.Lower.Candidate.HessianDomain
public import DiskCovering.N21.Upper.RationalExpr
meta import DiskCovering.N21.Upper.RationalExpr
public import DiskCovering.Geometry.Radial.BoundaryPhase
meta import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

/-! The actual same-root anchors lie in the entire 13-gap cap domain.
The real angle lift is constructed from arccos and the certified sign of y.
Rational cosine bounds prove its order and gap caps, including the closing
gap, without a winding-number assumption or a sampled-angle inference. -/

namespace DiskCovering.N21.Lower.Candidate.RootAngles
open Geometry.Basic (sqNorm)
open scoped BigOperators
open Upper Root.Upper

def alphaLo : Fin 13 → ℚ :=
  ![0, 7755364/10^8, 15822657/10^8, 23221148/10^8, 31463488/10^8,
    38236678/10^8, 46591694/10^8, 46591694/10^8, 38236678/10^8,
    31463488/10^8, 23221148/10^8, 15822657/10^8, 7755364/10^8]

def alphaHi (j : Fin 13) : ℚ := if j = 0 then 0 else alphaLo j + 3/10^8
def turnLo (j : Fin 13) : ℚ := if j.val ≤ 6 then alphaLo j else 1-alphaHi j
def turnHi (j : Fin 13) : ℚ := if j.val ≤ 6 then alphaHi j else 1-alphaLo j

def xBox (j : Fin 13) : Exact.Interval.Bounds := (anchorExpr j).1.enclose.getD ⟨0,0⟩
def yBox (j : Fin 13) : Exact.Interval.Bounds := (anchorExpr j).2.enclose.getD ⟨0,0⟩

def Conditions : Prop :=
  (∀ j : Fin 13, (anchorExpr j).1.enclose = some (xBox j) ∧
    (anchorExpr j).2.enclose = some (yBox j)) ∧
  (∀ j : Fin 13, 0 ≤ alphaLo j ∧ alphaLo j ≤ alphaHi j ∧ alphaHi j ≤ 1/2) ∧
  (∀ j : Fin 13, j ≠ 0 →
    (DiskCovering.N21.Lower.Candidate.Hessian.cosBox (alphaHi j)).hi ≤ (xBox j).lo ∧
    (xBox j).hi ≤ (DiskCovering.N21.Lower.Candidate.Hessian.cosBox (alphaLo j)).lo) ∧
  (∀ j : Fin 13, j ≠ 0 → j.val ≤ 6 → 0 < (yBox j).lo) ∧
  (∀ j : Fin 13, 6 < j.val → (yBox j).hi < 0) ∧
  (∀ j : Fin 13, ∀ h : j.val+1 < 13,
    0 ≤ turnLo ⟨j.val+1,h⟩ - turnHi j ∧
    turnHi ⟨j.val+1,h⟩ - turnLo j ≤ DiskCovering.N21.Lower.Candidate.AngleDomain.capQ) ∧
  0 ≤ 1-turnHi 12 ∧ 1-turnLo 12 ≤ DiskCovering.N21.Lower.Candidate.AngleDomain.capQ

instance : Decidable Conditions := by unfold Conditions; infer_instance
def check : Bool := decide Conditions
theorem actual_check : check = true := by native_decide
theorem conditions : Conditions := of_decide_eq_true actual_check

theorem xBox_contains (j : Fin 13) : Exact.Interval.Contains (xBox j) (anchor j).1 := by
  have h := RExpr.enclose_sound (anchorExpr j).1 (conditions.1 j).1
  have he := congrArg Prod.fst (anchorExpr_value j)
  simpa only [pointValue] using (he ▸ h)

theorem yBox_contains (j : Fin 13) : Exact.Interval.Contains (yBox j) (anchor j).2 := by
  have h := RExpr.enclose_sound (anchorExpr j).2 (conditions.1 j).2
  have he := congrArg Prod.snd (anchorExpr_value j)
  simpa only [pointValue] using (he ▸ h)

noncomputable def alpha (j : Fin 13) : ℝ := Real.arccos (anchor j).1 / (2*Real.pi)
noncomputable def turn (j : Fin 13) : ℝ := if j.val ≤ 6 then alpha j else 1-alpha j
noncomputable def gaps (j : Fin 13) : ℝ :=
  if h : j.val+1 < 13 then turn ⟨j.val+1,h⟩ - turn j else 1-turn j

theorem turn_zero : turn 0 = 0 := by
  simp [turn, alpha, Root.Upper.anchor, Real.arccos_one]

theorem alpha_bounds (j : Fin 13) : (alphaLo j : ℝ) ≤ alpha j ∧ alpha j ≤ (alphaHi j : ℝ) := by
  by_cases hj : j = 0
  · subst j
    simp [alpha, alphaLo, alphaHi, Root.Upper.anchor, Real.arccos_one]
  · have hrat := conditions.2.1 j
    have hlow : (0 : ℝ) ≤ (alphaLo j : ℝ) := by exact_mod_cast hrat.1
    have hhigh : (alphaHi j : ℝ) ≤ 1/2 := by
      have h : (alphaHi j : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hrat.2.2
      norm_num at h ⊢
      exact h
    have horder : (alphaLo j : ℝ) ≤ (alphaHi j : ℝ) := by exact_mod_cast hrat.2.1
    have hhigh0 : (0 : ℝ) ≤ (alphaHi j : ℝ) := hlow.trans horder
    have hLoAngle : 2*Real.pi*(alphaLo j : ℝ) ≤ Real.pi := by
      have hm := mul_le_mul_of_nonneg_left (horder.trans hhigh) (by positivity : 0 ≤ 2*Real.pi)
      nlinarith only [hm]
    have hHiAngle : 2*Real.pi*(alphaHi j : ℝ) ≤ Real.pi := by
      have hm := mul_le_mul_of_nonneg_left hhigh (by positivity : 0 ≤ 2*Real.pi)
      nlinarith only [hm]
    have hcosLo := DiskCovering.N21.Lower.Candidate.Hessian.cosBox_contains (alphaLo j) ⟨hrat.1, by linarith [hrat.2.1, hrat.2.2]⟩
    have hcosHi := DiskCovering.N21.Lower.Candidate.Hessian.cosBox_contains (alphaHi j) ⟨hrat.1.trans hrat.2.1, by linarith [hrat.2.2]⟩
    have hgate := conditions.2.2.1 j hj
    have hgateLo : (xBox j).hi ≤ (DiskCovering.N21.Lower.Candidate.Hessian.cosBox (alphaLo j)).lo := hgate.2
    have hgateHi : (DiskCovering.N21.Lower.Candidate.Hessian.cosBox (alphaHi j)).hi ≤ (xBox j).lo := hgate.1
    have hgateLoR : ((xBox j).hi : ℝ) ≤ ((DiskCovering.N21.Lower.Candidate.Hessian.cosBox (alphaLo j)).lo : ℝ) := by
      exact_mod_cast hgateLo
    have hgateHiR : ((DiskCovering.N21.Lower.Candidate.Hessian.cosBox (alphaHi j)).hi : ℝ) ≤ ((xBox j).lo : ℝ) := by
      exact_mod_cast hgateHi
    have hcl : (anchor j).1 ≤ Real.cos (2*Real.pi*(alphaLo j : ℝ)) :=
      (xBox_contains j).2.trans (hgateLoR.trans hcosLo.1)
    have hch : Real.cos (2*Real.pi*(alphaHi j : ℝ)) ≤ (anchor j).1 :=
      hcosHi.2.trans (hgateHiR.trans (xBox_contains j).1)
    have hαlo := Real.arccos_le_arccos hcl
    have hαhi := Real.arccos_le_arccos hch
    rw [Real.arccos_cos (by positivity : 0 ≤ 2*Real.pi*(alphaLo j : ℝ))
      hLoAngle] at hαlo
    rw [Real.arccos_cos (by positivity : 0 ≤ 2*Real.pi*(alphaHi j : ℝ))
      hHiAngle] at hαhi
    have hp : 0 < 2*Real.pi := by positivity
    constructor
    · exact (le_div_iff₀ hp).mpr (by nlinarith only [hαlo])
    · exact (div_le_iff₀ hp).mpr (by nlinarith only [hαhi])

theorem turn_bounds (j : Fin 13) : (turnLo j : ℝ) ≤ turn j ∧ turn j ≤ (turnHi j : ℝ) := by
  have h := alpha_bounds j
  by_cases hj : j.val ≤ 6
  · simpa only [turn, turnLo, turnHi, ite_eq_left hj] using h
  · simp only [turn, turnLo, turnHi, ite_eq_right hj, Rat.cast_sub, Rat.cast_one]
    constructor <;> linarith [h.1, h.2]

theorem gaps_bounds (j : Fin 13) : 0 ≤ gaps j ∧ gaps j ≤ DiskCovering.N21.Lower.Candidate.AngleDomain.cap := by
  have hj := turn_bounds j
  by_cases hn : j.val+1 < 13
  · have hk := turn_bounds ⟨j.val+1,hn⟩
    have hq := conditions.2.2.2.2.2.1 j hn
    have hlo : (0 : ℝ) ≤ (turnLo ⟨j.val+1,hn⟩ : ℝ) - (turnHi j : ℝ) := by exact_mod_cast hq.1
    have hhi : (turnHi ⟨j.val+1,hn⟩ : ℝ) - (turnLo j : ℝ) ≤ DiskCovering.N21.Lower.Candidate.AngleDomain.cap := by exact_mod_cast hq.2
    simp only [gaps, dite_eq_left hn]
    constructor <;> linarith [hj.1,hj.2,hk.1,hk.2]
  · have he : j = 12 := by apply Fin.ext; omega
    subst j
    have hlo : (0 : ℝ) ≤ 1-(turnHi 12 : ℝ) := by exact_mod_cast conditions.2.2.2.2.2.2.1
    have hhi : 1-(turnLo 12 : ℝ) ≤ DiskCovering.N21.Lower.Candidate.AngleDomain.cap := by exact_mod_cast conditions.2.2.2.2.2.2.2
    simp only [gaps, dite_eq_right hn]
    constructor <;> linarith [hj.1,hj.2,hlo,hhi]

private noncomputable def turnLift (k : ℕ) : ℝ :=
  if h : k < 13 then turn ⟨k, h⟩ else 1

private theorem gaps_eq_gap (j : Fin 13) :
    gaps j = Geometry.Radial.BoundaryPhase.gap 13 turnLift j := by
  simp only [gaps, Geometry.Radial.BoundaryPhase.gap, turnLift, dite_eq_left j.isLt]
  split_ifs <;> rfl

theorem gaps_sum : ∑ j : Fin 13, gaps j = 1 := by
  simp_rw [gaps_eq_gap]
  apply Geometry.Radial.BoundaryPhase.sum_gap_of_period
  simp [turnLift, turn_zero]

theorem gaps_domain : DiskCovering.N21.Lower.Candidate.Hessian.Domain gaps := ⟨gaps_bounds, gaps_sum⟩

theorem prefix_sum (j : Fin 13) :
    (∑ i : Fin 13, if i.val < j.val then gaps i else 0) = turn j := by
  simpa [← gaps_eq_gap, turnLift, turn_zero] using
    Geometry.Radial.BoundaryPhase.prefix_gap 13 turnLift j.val (Nat.le_of_lt j.isLt)

theorem coordinate_bounds (j : Fin 13) : -1 ≤ (anchor j).1 ∧ (anchor j).1 ≤ 1 := by
  have h := (root_boundary_contact j).1
  dsimp [sqNorm] at h
  constructor <;> nlinarith [sq_nonneg (anchor j).2,
    sq_nonneg ((anchor j).1+1), sq_nonneg ((anchor j).1-1)]

theorem upper_y_nonneg (j : Fin 13) (hj : j.val ≤ 6) : 0 ≤ (anchor j).2 := by
  by_cases hz : j = 0
  · subst j; simp [Root.Upper.anchor]
  · have hy := conditions.2.2.2.1 j hz hj
    exact ((by exact_mod_cast hy : (0 : ℝ) < ((yBox j).lo : ℝ)).trans_le (yBox_contains j).1).le

theorem lower_y_negative (j : Fin 13) (hj : 6 < j.val) : (anchor j).2 < 0 := by
  have hy := conditions.2.2.2.2.1 j hj
  exact (yBox_contains j).2.trans_lt (by exact_mod_cast hy)

theorem anchor_of_turn (j : Fin 13) :
    anchor j = (Real.cos (2*Real.pi*turn j), Real.sin (2*Real.pi*turn j)) := by
  have hx := coordinate_bounds j
  have hc := Real.cos_arccos hx.1 hx.2
  have hu := (root_boundary_contact j).1
  have hy : 1-(anchor j).1^2 = (anchor j).2^2 := by dsimp [sqNorm] at hu; linarith
  have hp : 2*Real.pi ≠ 0 := by positivity
  by_cases hj : j.val ≤ 6
  · have he : 2*Real.pi*turn j = Real.arccos (anchor j).1 := by
      simp only [turn, ite_eq_left hj, alpha]
      field_simp [hp]
    rw [he]
    apply Prod.ext
    · exact hc.symm
    · rw [Real.sin_arccos, hy, Real.sqrt_sq_eq_abs, abs_of_nonneg (upper_y_nonneg j hj)]
  · have he : 2*Real.pi*turn j = 2*Real.pi-Real.arccos (anchor j).1 := by
      simp only [turn, ite_eq_right hj, alpha]
      field_simp [hp]
    rw [he]
    apply Prod.ext
    · simp [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, hc]
    · rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi,
        Real.sin_arccos, hy, Real.sqrt_sq_eq_abs,
        abs_of_neg (lower_y_negative j (by omega))]
      ring

theorem anchor_representation (j : Fin 13) :
    anchor j =
      (Real.cos (2*Real.pi*(∑ i : Fin 13, if i.val < j.val then gaps i else 0)),
       Real.sin (2*Real.pi*(∑ i : Fin 13, if i.val < j.val then gaps i else 0))) := by
  rw [prefix_sum]
  exact anchor_of_turn j

theorem exists_root_angles : ∃ g : Fin 13 → ℝ, DiskCovering.N21.Lower.Candidate.Hessian.Domain g ∧
    ∀ j : Fin 13, anchor j =
      (Real.cos (2*Real.pi*(∑ i : Fin 13, if i.val < j.val then g i else 0)),
       Real.sin (2*Real.pi*(∑ i : Fin 13, if i.val < j.val then g i else 0))) :=
  ⟨gaps, gaps_domain, anchor_representation⟩

end DiskCovering.N21.Lower.Candidate.RootAngles
