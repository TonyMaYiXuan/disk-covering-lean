module

public import DiskCovering.N29.Lower.Candidate.FlowRootAngles
meta import DiskCovering.N29.Lower.Candidate.FlowRootAngles

@[expose] public section

/-! The original two-axis projection of each physical test rod, including the
opposite directions and an explicit outward allowance for the true response. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Geometry.Basic (length_nonneg length_sq sqNorm vsub)
open DiskCovering.N29.Lower.Candidate.FlowVariance Exact.Interval
open scoped BigOperators

def roundedRowQ (e : Edge) (j : Anchor) : ℚ := (edgeNumerator e j:ℚ)/2^64
def axisUpper (e : Edge) (q : Fin 4) : ℚ :=
  (∑ j, (mulBounds (pointBounds (roundedRowQ e j))
    (cosineBox (gapCount (reference e) j) (frameIndex e q))).hi)+2*respError
def axisX (e : Edge) := max 0 (max (axisUpper e 0) (axisUpper e 2))
def axisY (e : Edge) := max 0 (max (axisUpper e 1) (axisUpper e 3))
def varianceQ (e : Edge) : ℚ := (rodField e 3:ℚ)/10000

def BudgetChecks : Prop := ∀ e : Edge, 0 ≤ lengthCap e ∧
    (axisX e)^2+(axisY e)^2 ≤ (lengthCap e)^2 ∧
    varianceQ e*(lengthCap e+(Root.coordBox 29).hi)^2 ≤ (Root.coordBox 29).lo^2
instance : Decidable BudgetChecks := by unfold BudgetChecks; infer_instance
theorem actual_budgets : decide BudgetChecks=true := by native_decide

noncomputable section

def proj (d θ : Anchor → ℝ) (u : ℝ) := ∑ j, d j*Real.cos (θ j-u)
def refAngle (θ : Anchor → ℝ) (e : Edge) (q : Fin 4) :=
  θ (reference e)+2*Real.pi*(offTurn (frameIndex e q):ℝ)

private theorem proj_upper (base : ℝ) (g : Anchor → ℝ) (hs : ∑ j,g j=1)
    (hg : ∀ j,0 ≤ g j ∧ g j ≤ (capQ:ℝ)) (e : Edge) (q : Fin 4) :
    proj (trueDiff e) (lifted base g) (refAngle (lifted base g) e q) ≤ (axisUpper e q:ℝ) := by
  let θ := lifted base g
  let u := refAngle θ e q
  have hx (j : Anchor) : Contains (cosineBox (gapCount (reference e) j) (frameIndex e q))
      (Real.cos (θ j-u)) := by
    simpa only [θ,u,refAngle,sub_add_eq_sub_sub] using projection_angle g hs hg base e q j
  have hv (j : Anchor) := mulBounds_contains (pointBounds_contains (roundedRowQ e j)) (hx j)
  have hq (j : Anchor) : (roundedRowQ e j:ℝ) = roundedDiff e j := by
    rw [rounded_diff_numerator]
    simp [roundedRowQ]
  have one (j : Anchor) : trueDiff e j*Real.cos (θ j-u) ≤
      (((mulBounds (pointBounds (roundedRowQ e j))
        (cosineBox (gapCount (reference e) j) (frameIndex e q))).hi:ℚ):ℝ) +
      |trueDiff e j-roundedDiff e j| := by
    have ha : (trueDiff e j - roundedDiff e j) * Real.cos (θ j - u) ≤
        |trueDiff e j - roundedDiff e j| := calc
      _ ≤ |(trueDiff e j - roundedDiff e j) * Real.cos (θ j - u)| := le_abs_self _
      _ = |trueDiff e j - roundedDiff e j| * |Real.cos (θ j - u)| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hb := (hv j).2
    rw [hq j] at hb
    nlinarith only [ha,hb]
  have sum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => one j)
  rw [Finset.sum_add_distrib] at sum
  dsimp [proj,axisUpper]
  push_cast
  exact sum.trans (add_le_add_right (rod_response_error e) _)

private theorem frame_formula (θ : Anchor → ℝ) (e : Edge) (q : Fin 4) :
    refAngle θ e q = refAngle θ e 0+(q.val:ℝ)*(Real.pi/2) := by
  simp only [refAngle,offTurn,frameIndex,Fin.val_zero]
  push_cast
  ring

private theorem proj_opposite (d θ : Anchor → ℝ) (u : ℝ) : proj d θ (u+Real.pi) = -proj d θ u := by
  simp only [proj,sub_add_eq_sub_sub,Real.cos_sub_pi,mul_neg,Finset.sum_neg_distrib]

private theorem proj_length (d θ : Anchor → ℝ) (u : ℝ) :
    (proj d θ u)^2+(proj d θ (u+Real.pi/2))^2 = sqNorm (Energy.Harmonic.HarmonicFourier.point d θ) := by
  let x := ∑ j, d j*Real.cos (θ j)
  let y := ∑ j, d j*Real.sin (θ j)
  have px : proj d θ u = x*Real.cos u+y*Real.sin u := by
    simp only [proj,Real.cos_sub,mul_add,Finset.sum_add_distrib,x,y,Finset.sum_mul,mul_assoc]
  have py : proj d θ (u+Real.pi/2) = y*Real.cos u-x*Real.sin u := by
    simp only [proj,sub_add_eq_sub_sub,Real.cos_sub_pi_div_two,Real.sin_sub,mul_sub,
      Finset.sum_sub_distrib,x,y,Finset.sum_mul,mul_assoc]
  rw [px,py]
  change _ = x^2+y^2
  calc
    _ = (x^2+y^2)*(Real.sin u^2+Real.cos u^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem physical_length_bound (base : ℝ) (g : Anchor → ℝ) (hs : ∑ j,g j=1)
    (hg : ∀ j,0 ≤ g j ∧ g j ≤ (capQ:ℝ)) (e : Edge) :
    rodLength (physicalHarmonic (lifted base g)) e ≤ (lengthCap e:ℝ) := by
  let θ := lifted base g
  let u := refAngle θ e 0
  let z := physicalHarmonic θ
  let px := proj (trueDiff e) θ u
  let py := proj (trueDiff e) θ (u+Real.pi/2)
  have raw (k : Fin 4) := proj_upper base g hs hg e k
  have a : px ≤ (axisUpper e 0:ℝ) := raw 0
  have b : -px ≤ (axisUpper e 2:ℝ) := by
    have hh := raw 2
    rw [frame_formula θ e 2] at hh
    norm_num at hh
    rw [show (2:ℝ)*(Real.pi/2) = Real.pi by ring, proj_opposite] at hh
    simpa only [px,u] using hh
  have c' : py ≤ (axisUpper e 1:ℝ) := by
    have hh := raw 1
    rw [frame_formula θ e 1] at hh
    simpa [py,u] using hh
  have d' : -py ≤ (axisUpper e 3:ℝ) := by
    have hh := raw 3
    rw [frame_formula θ e 3] at hh
    change proj (trueDiff e) θ (u+(3:ℝ)*(Real.pi/2)) ≤ _ at hh
    rw [show u+3*(Real.pi/2)=(u+Real.pi/2)+Real.pi by ring,proj_opposite] at hh
    exact hh
  have ax : |px| ≤ (axisX e:ℝ) := by
    simp only [axisX,Rat.cast_max,Rat.cast_zero]
    exact (abs_le.mpr ⟨by linarith [le_max_right (axisUpper e 0:ℝ) (axisUpper e 2:ℝ)],
      a.trans (le_max_left _ _)⟩).trans (le_max_right _ _)
  have ay : |py| ≤ (axisY e:ℝ) := by
    simp only [axisY,Rat.cast_max,Rat.cast_zero]
    exact (abs_le.mpr ⟨by linarith [le_max_right (axisUpper e 1:ℝ) (axisUpper e 3:ℝ)],
      c'.trans (le_max_left _ _)⟩).trans (le_max_right _ _)
  have div := Energy.Harmonic.HarmonicFourier.realization_difference edge trueFull θ e
  change vsub (z (edge e).1) (z (edge e).2) = Energy.Harmonic.HarmonicFourier.point (trueDiff e) θ at div
  have hd : rodLength z e^2=px^2+py^2 := by
    rw [rodLength,length_sq,div]
    exact (proj_length _ _ _).symm
  obtain ⟨hpos,hsq,_⟩ := (of_decide_eq_true actual_budgets : BudgetChecks) e
  have hlen : (0:ℝ) ≤ lengthCap e := by exact_mod_cast hpos
  have hcmp : (axisX e:ℝ)^2+(axisY e:ℝ)^2 ≤ (lengthCap e:ℝ)^2 := by exact_mod_cast hsq
  have qx := pow_le_pow_left₀ (abs_nonneg px) ax 2
  have qy := pow_le_pow_left₀ (abs_nonneg py) ay 2
  rw [sq_abs] at qx qy
  nlinarith only [hd,qx,qy,hcmp,hlen]

theorem physical_variance_budget (base : ℝ) (g : Anchor → ℝ) (hs : ∑ j,g j=1)
    (hg : ∀ j,0 ≤ g j ∧ g j ≤ (capQ:ℝ)) (e : Edge) :
    c e*(rodLength (physicalHarmonic (lifted base g)) e+radius)^2 ≤ radius^2 := by
  obtain ⟨_,_,checked⟩ := (of_decide_eq_true actual_budgets : BudgetChecks) e
  have hr : Contains (Root.coordBox 29) radius := exactRoot_spec.1 29
  have hb := add_le_add (physical_length_bound base g hs hg e) hr.2
  have h0 : 0 ≤ rodLength (physicalHarmonic (lifted base g)) e+radius :=
    add_nonneg (length_nonneg _) radius_pos_lt_cap.1.le
  have hcap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hb 2)
    (show 0 ≤ c e from (by norm_num : (0:ℝ) ≤ 1430/10000).trans (coefficient_bounds e).1)
  have hpay : c e*((lengthCap e:ℝ)+((Root.coordBox 29).hi:ℝ))^2 ≤ ((Root.coordBox 29).lo:ℝ)^2 := by
    unfold c
    unfold varianceQ at checked
    exact_mod_cast checked
  have pos : 0 ≤ ((Root.coordBox 29).lo:ℝ) := by
    have val := of_decide_eq_true Root.radiusWindow_checked
    exact (Rat.cast_pos.mpr val.1).le
  exact hcap.trans (hpay.trans (pow_le_pow_left₀ pos hr.1 2))

/-- Remaining geometric inequality for a competitor on these actual anchors:
a nonnegative angular potential alone supplies the candidate radius comparison. -/
theorem radius_le_of_angular_potential {base : ℝ} {g : Anchor → ℝ} {z : Node → Point} {ρ : ℝ}
    (hs : ∑ j,g j=1) (hg : ∀ j,0 ≤ g j ∧ g j ≤ (capQ:ℝ))
    (handover : ∀ i : Anchor, z ⟨53+i.val,by omega⟩ =
      (Real.cos (lifted base g i),Real.sin (lifted base g i)))
    (rods : ∀ e, rodLength z e ≤ ρ)
    (nonneg : 0 ≤ potential mass (physicalHarmonic (lifted base g)) radius) : radius ≤ ρ := by
  refine radius_le_of_potential mass (physicalHarmonic (lifted base g)) z
    radius_pos_lt_cap.1 (fun e => (mass_positive_close e).1) mass_sum ?_ ?_ ?_ nonneg rods
  · intro v hv
    have hb : 53 ≤ v.val := by simpa [anchors] using hv
    let i : Anchor := ⟨v.val-53,by omega⟩
    have he : (⟨53+i.val,by dsimp [i]; omega⟩:Node) = v := by apply Fin.ext; dsimp [i]; omega
    rw [← he]
    exact (physical_anchor _ i).trans (handover i).symm
  · exact free_balance _
  · exact physical_variance_budget base g hs hg

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
