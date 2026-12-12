module

public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryNetwork
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual
public import DiskCovering.N27.Lower.Residual.SourcePathDomain

@[expose] public section

/-! A path-moment source retains its original rational harmonic network,
a checked required-arm augmentation, and literal paths in that same
physical placement. Each extra normalized inequality is derived from
its actual short anchor path. The moment residual is checked on the
whole resulting closed domain, including all boundary points. -/
namespace DiskCovering.N27.Lower.Residual.PathMomentPhysical
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.CompetitorGeometry DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical DiskCovering.N27.Lower.Residual.OrdinaryEnergy
open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Exact.Interval DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate
open scoped BigOperators

structure Certificate (B free rods pairs paths : ℕ) where
  network : DiskCovering.N27.Lower.Residual.GeneralOrdinaryNetwork.Certificate B free rods pairs
  augmentation : Data
  originalArm : network.data.Rod → augmentation.Rod
  moment : MomentCertificate B 2
  rules : Fin paths → PairRule augmentation B
  radianCap : Fin paths → ℚ
  terms : List (DiskCovering.N27.Lower.Exact.CappedSimplexLinear.Term B paths)

namespace Certificate

def constraint {B f e k m : ℕ} (c : Certificate B f e k m) (i : Fin m) :
    DiskCovering.N27.Lower.Exact.CappedSimplexLinear.Constraint B where
  coefficients := SourcePathDomain.Cyclic.select (c.rules i).left (c.rules i).right
  lower := ((SourcePathDomain.Cyclic.steps (c.rules i).left (c.rules i).right : ℚ)*DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.cap-
    c.radianCap i)/c.moment.mass.hi

def dual {B f e k m : ℕ} (c : Certificate B f e k m) : DiskCovering.N27.Lower.Exact.CappedSimplexLinear.Certificate B m where
  ordinary := c.moment.dual
  constraints := c.constraint
  terms := c.terms

def check {B f e k m : ℕ} (c : Certificate B f e k m) (target : ℚ) : Bool :=
  c.network.check && c.moment.boundsCheck c.network.model target &&
    c.dual.check c.moment.matrix c.moment.normalizedCap && decide (
      c.augmentation.check=true ∧ SourcePathDomain.Cyclic.check B=true ∧
      c.network.model.system.A=(system B).A ∧
      c.network.model.system.rhs=(system B).rhs ∧
      c.network.model.system.box=(system B).box ∧
      (∀ rod,c.network.data.Required rod →
        c.augmentation.Required (c.originalArm rod) ∧
        c.augmentation.geometry.endpoints (c.originalArm rod)=c.network.data.geometry.endpoints rod) ∧
      ∀ i,(c.rules i).check=true ∧
        2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi*pairCap (c.rules i).cap≤c.radianCap i ∧
        0≤(c.constraint i).lower ∧
        (c.constraint i).lower*c.moment.mass.hi≤
          (SourcePathDomain.Cyclic.steps (c.rules i).left (c.rules i).right : ℚ)*DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.cap-c.radianCap i)

end Certificate

noncomputable section

/-- The normalized path placement and the radian energy have exactly the
same cyclic gaps after their one shared reflection and rotation. -/
theorem framed_gap_turn {R : ℝ} {n : ℕ} (C : ActualCompetitor R)
    (hc : C.ownerCycle.count=n+1) (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1))
    (hf : frame.Valid) (i : Fin (n+1)) :
    DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc (frame.gap i)=2*Real.pi*
      DiskCovering.N27.Lower.Residual.PhaseFrame.gaps (DiskCovering.N27.Lower.Residual.SourcePhysical.turns (CompetitorGeometry.FramedIncidence.coordinates C hc frame)) i := by
  rw [DiskCovering.N27.Lower.Residual.PhaseSupportGap.gap_turn]
  have hsum : (∑ j,DiskCovering.N27.Lower.Residual.PhaseFrame.gaps (CompetitorGeometry.FramedIncidence.actualTurn C hc) (frame.gap j))=1 := by
    rw [frame.sum_gap hf]
    exact DiskCovering.N27.Lower.Residual.PhaseFrame.gaps_sum (CompetitorGeometry.FramedIncidence.dimension_pos C hc) _
  have he := DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_forwardSpan (CompetitorGeometry.FramedIncidence.dimension_pos C hc)
    (fun j => DiskCovering.N27.Lower.Residual.PhaseFrame.gaps (CompetitorGeometry.FramedIncidence.actualTurn C hc) (frame.gap j)) hsum i
  have hturn : DiskCovering.N27.Lower.Residual.SourcePhysical.turns (CompetitorGeometry.FramedIncidence.coordinates C hc frame) =
      fun j => DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt
        (fun j => DiskCovering.N27.Lower.Residual.PhaseFrame.gaps (CompetitorGeometry.FramedIncidence.actualTurn C hc) (frame.gap j)) j.val := by
    funext j
    simp only [CompetitorGeometry.FramedIncidence.coordinates,DiskCovering.N27.Lower.Residual.PhaseFrame.turns_coordinates,
      DiskCovering.N27.Lower.Residual.PhaseFrame.turn,DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt]
  rw [hturn]
  exact (congrArg (fun x : ℝ => 2*Real.pi*x) he).symm

theorem selected_deficits {B : ℕ} (hcyclic : SourcePathDomain.Cyclic.check B=true)
    (g turn : Fin B → ℝ) (hgap : ∀ j,g j=2*Real.pi*DiskCovering.N27.Lower.Residual.PhaseFrame.gaps turn j)
    (a b : Fin B) :
    (∑ j,(SourcePathDomain.Cyclic.select a b j : ℝ)*DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.deficits g j)=
      (SourcePathDomain.Cyclic.steps a b : ℝ)*(DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.cap : ℝ)-2*Real.pi*forwardSpan turn a b := by
  have hs : (∑ j,(SourcePathDomain.Cyclic.select a b j : ℝ))=(SourcePathDomain.Cyclic.steps a b : ℝ) := by
    exact_mod_cast (of_decide_eq_true hcyclic a b).1
  have hg : (∑ j,(SourcePathDomain.Cyclic.select a b j : ℝ)*g j)=2*Real.pi*forwardSpan turn a b := by
    rw [SourcePathDomain.Cyclic.span_decomposition hcyclic turn a b,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hgap j]
    dsimp only [DiskCovering.N27.Lower.Residual.PhaseFrame.gaps]
    ring
  simp only [DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.deficits,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [hs,hg]

namespace Certificate
variable {R : ℝ} {n f e k m : ℕ}

theorem excluded (c : Certificate (n+1) f e k m) (checked : c.check (upperRadiusQ^2)=true)
    (C : ActualCompetitor R) (hc : C.ownerCycle.count=n+1)
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (hf : frame.Valid)
    (I : FramedIncidence C hc c.augmentation frame) : False := by
  have hh : c.network.check=true ∧ c.moment.boundsCheck c.network.model (upperRadiusQ^2)=true ∧
      c.dual.check c.moment.matrix c.moment.normalizedCap=true ∧ (
      c.augmentation.check=true ∧ SourcePathDomain.Cyclic.check (n+1)=true ∧
      c.network.model.system.A=(system (n+1)).A ∧
      c.network.model.system.rhs=(system (n+1)).rhs ∧
      c.network.model.system.box=(system (n+1)).box ∧
      (∀ rod,c.network.data.Required rod →
        c.augmentation.Required (c.originalArm rod) ∧
        c.augmentation.geometry.endpoints (c.originalArm rod)=c.network.data.geometry.endpoints rod) ∧
      ∀ i,(c.rules i).check=true ∧
        2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi*pairCap (c.rules i).cap≤c.radianCap i ∧
        0≤(c.constraint i).lower ∧
        (c.constraint i).lower*c.moment.mass.hi≤
          (SourcePathDomain.Cyclic.steps (c.rules i).left (c.rules i).right : ℚ)*DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.cap-c.radianCap i) := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked
  obtain ⟨hnetwork,hmodel,hdual,haug,hcyclic,hA,hrhs,hbox,harms,hrules⟩ := hh
  let g := fun j => DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc (frame.gap j)
  let x := DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.deficits g
  let turn := DiskCovering.N27.Lower.Residual.SourcePhysical.turns (CompetitorGeometry.FramedIncidence.coordinates C hc frame)
  have hframe : frame.check=true := by
    simpa only [DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data.check,decide_eq_true_eq] using hf
  have hg : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Domain DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.cap g :=
    frame.domain hf (DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.actual_domain C hc)
  have hx : Deficits x := DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.deficits_domain hg
  have hxsys : c.network.model.system.Holds x := by
    have h := deficits_holds hx
    constructor
    · simpa only [hbox] using h.1
    · intro i
      simpa only [hA,hrhs] using h.2 i
  have hn := c.moment.normalization c.network.model (upperRadiusQ^2) hmodel x hxsys
  let D : ℝ := ∑ j,x j
  let y : Fin (n+1) → ℝ := fun i => x i/D
  have hconstraints : ∀ i,0≤(c.constraint i).value y := by
    intro i
    let rule := c.rules i
    have hrow := rule.check_sound (hrules i).1 hcyclic I.normalizedPlacement
      (CompetitorGeometry.FramedIncidence.centers C hc frame) C.coveringRadius C.radius_nonneg C.below_upper.le
      I.normalizedPremises turn (CompetitorGeometry.FramedIncidence.normalizedDomain hframe) (I.normalizedAnchor hframe)
    have hspan : forwardSpan turn rule.left rule.right≤(pairCap rule.cap : ℝ) := by
      dsimp [SourcePathDomain.PairRule.row,pairRow,DiskCovering.N27.Lower.Exact.PhaseDifference.Difference.Holds] at hrow
      dsimp [forwardSpan]
      push_cast at hrow
      linarith
    have hcap0 : (0 : ℝ)≤pairCap rule.cap := by
      exact_mod_cast (DiskCovering.N27.Lower.Residual.PathDomain.actual_scalar_check.1 rule.cap).1.le
    have hrad : 2*Real.pi*forwardSpan turn rule.left rule.right≤(c.radianCap i : ℝ) := by
      calc
        _ ≤ 2*Real.pi*(pairCap rule.cap : ℝ) :=
          mul_le_mul_of_nonneg_left hspan (by positivity)
        _ ≤ 2*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi : ℝ)*(pairCap rule.cap : ℝ) := by
          nlinarith only [mul_le_mul_of_nonneg_right DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.2 hcap0]
        _ ≤ (c.radianCap i : ℝ) := by exact_mod_cast (hrules i).2.1
    have hselected := selected_deficits hcyclic g turn (fun j => framed_gap_turn C hc frame hf j)
      rule.left rule.right
    have hraw : (SourcePathDomain.Cyclic.steps rule.left rule.right : ℝ)*(DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.cap : ℝ)-
        (c.radianCap i : ℝ)≤∑ j,(SourcePathDomain.Cyclic.select rule.left rule.right j : ℝ)*x j := by
      change _≤∑ j,(SourcePathDomain.Cyclic.select rule.left rule.right j : ℝ)*DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.deficits g j
      rw [hselected]
      linarith
    have hq0 : (0 : ℝ)≤(c.constraint i).lower := by exact_mod_cast (hrules i).2.2.1
    have hq : ((c.constraint i).lower : ℝ)*(c.moment.mass.hi : ℝ)≤
        (SourcePathDomain.Cyclic.steps rule.left rule.right : ℝ)*(DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.cap : ℝ)-
          (c.radianCap i : ℝ) := by exact_mod_cast (hrules i).2.2.2
    change 0≤(∑ j,(SourcePathDomain.Cyclic.select rule.left rule.right j : ℝ)*(x j/D))-
      ((c.constraint i).lower : ℝ)
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hn.2.1).2
    exact (mul_le_mul_of_nonneg_left hn.1.2 hq0).trans (hq.trans hraw)
  have hpositive := c.dual.sound c.moment.matrix c.moment.normalizedCap hdual y
    hn.2.2.1 hn.2.2.2 hconstraints
  have hlower := c.moment.sound_of_normalized c.network.model (upperRadiusQ^2)
    hmodel x hxsys hpositive
  have hp : I.placement.Premises c.network.data C.centers C.coveringRadius := by
    intro rod hrod
    have h := I.toCellIncidence.premises (c.originalArm rod) (harms rod hrod).1
    simpa only [(harms rod hrod).2] using h
  have hupper := c.network.energy_upper hnetwork C.centers I.placement C.coveringRadius x
    (DiskCovering.N27.Lower.Residual.PhaseSupportGap.phase C hc+DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc) frame.base)
    frame.reverse hp (fun j => by
      rw [I.anchors]
      exact DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.actual_anchor_framed C hc frame hf j)
  have hs : C.coveringRadius^2≤((upperRadiusQ^2 : ℚ) : ℝ) := by
    have h := mul_self_le_mul_self C.radius_nonneg C.below_upper.le
    simpa only [upperRadius,Rat.cast_pow,pow_two,Rat.cast_mul] using h
  exact (not_lt_of_ge (hupper.trans hs)) hlower

end Certificate
end

structure Entry (B : ℕ) where
  free : ℕ
  rods : ℕ
  pairs : ℕ
  paths : ℕ
  certificate : Certificate B free rods pairs paths

end DiskCovering.N27.Lower.Residual.PathMomentPhysical
