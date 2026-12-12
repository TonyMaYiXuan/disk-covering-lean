module

public import DiskCovering.N27.Lower.Residual.SeventhPhaseBatch
public import DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch
public import DiskCovering.N27.Lower.Residual.CopositivePhaseBatch
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-! A complete seventh-order deficit source consumer. It binds an original
source, its exact positive harmonic rods, the same physical anchors, one
actual gap vector, full Taylor linear terms, interval homogenization and
a checked copositive endpoint. No continuous lower-bound hypothesis is a
certificate field or a premise of `framed_competitor_excluded`.

This is an additional method; the original SourcePhysical.checkIndexed
contract and every previously accepted source checker remain unchanged.
The Bernstein check supplies the strengthened minorant internally.
The original physical source and auxiliary semantics remain unchanged. -/
namespace DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open Energy.Graph (weightedEnergy)
open scoped BigOperators
open DiskCovering.N27.Lower.Residual.PhaseLeaf DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.CompetitorGeometry DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain

structure Certificate (n free rods pairs rank : ℕ) where
  data : Data
  harmonic : Energy.Harmonic.RationalHarmonicCertificate.Certificate (n+1) free rods pairs
  rawRod : Fin rods → data.Rod
  vertex : Fin ((n+1)+free) → Hub ⊕ ℕ
  elementary : DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate (n+1) pairs
  normalizedCap : ℚ
  matrix : Fin (n+1) → Fin (n+1) → ℚ
  positive : Fin (n+1) → Fin (n+1) → ℚ
  gram : Energy.Graph.GramDomination.Certificate (n+1) rank
  epsilon : ℚ

namespace Certificate
def homogeneous {n f e k r : ℕ} (c : Certificate n f e k r) (target : ℚ) :
    DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate (n+1) :=
  ⟨c.elementary.polynomial, target,
    DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n+1) c.elementary.cap, c.matrix⟩
def copositive {n f e k r : ℕ} (c : Certificate n f e k r) :
    DiskCovering.N27.Lower.Residual.CopositivePhaseBatch.Certificate (n+1) r :=
  ⟨c.matrix, c.positive, c.gram, c.epsilon⟩
def Binding {n f e k r : ℕ} (c : Certificate n f e k r) : Prop :=
  (∀ e, (c.vertex (c.harmonic.edges e).1, c.vertex (c.harmonic.edges e).2) =
      c.data.geometry.endpoints (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
      c.harmonic.weights e = (c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
    (∀ i, c.vertex (Fin.castAdd f i) = .inl (.anchor i.val)) ∧
    (∀ e, ((c.elementary.pair e).base.left, (c.elementary.pair e).base.right) = c.harmonic.pairs e ∧
      (c.elementary.pair e).base.weight = c.harmonic.coefficients e)
instance {n f e k r : ℕ} (c : Certificate n f e k r) : Decidable c.Binding := by
  unfold Binding
  infer_instance
def check {n f e k r : ℕ} (c : Certificate n f e k r) (target : ℚ) : Bool :=
  c.data.check && Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic && c.elementary.check &&
    (c.homogeneous target).check && c.copositive.check &&
    DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n+1) c.elementary.cap c.normalizedCap && decide c.Binding

/-- The analytic and physical gates, shared by Gram and moment endpoints. -/
def analyticCheck {n f e k r : ℕ} (c : Certificate n f e k r) (target : ℚ) : Bool :=
  c.data.check && Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic && c.elementary.check &&
    (c.homogeneous target).check &&
    DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n+1) c.elementary.cap c.normalizedCap && decide c.Binding

private theorem circle_chord (a b : ℝ) :
    sqDist (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) = 2*(1-Real.cos (b-a)) := by
  rw [Real.cos_sub]
  unfold sqDist
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem pair_binding {n f e k r : ℕ} (c : Certificate n f e k r)
    (hc : c.elementary.check=true) (hb : c.Binding) (g : Fin (n+1) → ℝ) :
    weightedEnergy c.harmonic.pairs (fun e => (c.harmonic.coefficients e : ℝ))
      (fun i => (Real.cos (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.angle g i), Real.sin (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.angle g i))) =
        c.elementary.energy g := by
  have hv : (∀ i, (c.elementary.pair i).Valid c.elementary.cap) ∧
      (∀ i, 0 ≤ c.elementary.gapLowerPrice i ∧ 0 ≤ c.elementary.gapUpperPrice i) :=
    of_decide_eq_true hc
  unfold weightedEnergy SeventhPhaseBatch.Certificate.energy
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  have hpair := hb.2.2 i
  rw [← hpair.1, circle_chord, DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.angles_sub g (hv.1 i).1.1, ← hpair.2]
  unfold SeventhPhaseBatch.Pair.energy ElementaryPhaseBatch.Pair.energy
  ring

/-- The shared normalized placement supplies both the harmonic upper bound
and the seventh-order full-domain lower bound. -/
theorem analytic_point_excluded {n f e k r actualCount : ℕ} (hn : 0 < n)
    (c : Certificate n f e k r) (target : ℚ) (h : c.analyticCheck target=true)
    (centers : Fin actualCount → Point) (p : Placement actualCount)
    (radius : ℝ) (x : RVec n) (hp : p.Premises c.data centers radius)
    (hangle : ∀ i : Fin (n+1), p.anchors i.val=
      (Real.cos (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i), Real.sin (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)))
    (hturn : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hradius : radius^2 ≤ (target : ℝ))
    (positive : 0 < Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ))
      (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.normalized c.elementary.cap (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))) : False := by
  have hc : c.data.check=true ∧ Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic=true ∧
      c.elementary.check=true ∧ (c.homogeneous target).check=true ∧
      DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n+1) c.elementary.cap c.normalizedCap=true ∧ c.Binding := by
    simpa only [analyticCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  rcases hc with ⟨_hd, hh, he, hm, hdef, hb⟩
  let turn := DiskCovering.N27.Lower.Residual.SourcePhysical.turns x
  let g := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.gap turn
  let D := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budget (n+1) c.elementary.cap
  let y := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.normalized c.elementary.cap turn
  have hdomain := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check_sound hn c.elementary.cap c.normalizedCap hdef turn hturn
  have hD : 0 < D := hdomain.2.1
  have hy : ∀ i, 0 ≤ y i := fun i => (hdomain.2.2.1 i).1
  have hmass : ∑ i, y i=1 := hdomain.2.2.2
  have hpoly := c.elementary.check_sound he g hdomain.1
  have hhom := (c.homogeneous target).check_sound hm D
    (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budget_contains (n+1) c.elementary.cap) y hy hmass
  have hscaled : (fun i => D*y i) = (fun i => (c.elementary.cap : ℝ)-g i) := by
    funext i
    change D*(((c.elementary.cap : ℝ)-g i)/D) = _
    field_simp [ne_of_gt hD]
  rw [hscaled] at hhom
  have hstrict := mul_pos (sq_pos_of_pos hD) positive
  let z : Fin ((n+1)+f) → Point := fun v => p.position centers (c.vertex v)
  have hrods (i : Fin e) : sqDist (z (c.harmonic.edges i).1) (z (c.harmonic.edges i).2) ≤ radius^2 := by
    have hrow := hb.1 i
    have hl := congrArg Prod.fst hrow.1
    have hr := congrArg Prod.snd hrow.1
    dsimp only at hl hr
    dsimp only [z]
    rw [hl, hr]
    exact hp (c.rawRod i) hrow.2.1
  have hboundary (i : Fin (n+1)) : z (Fin.castAdd f i) =
      (Real.cos (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.angle g i), Real.sin (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.angle g i)) := by
    rw [show DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.angle g i=2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i from
      DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.angle_gap_turns x i]
    simpa only [z, hb.2.1 i, DiskCovering.N27.Lower.Residual.Placement.position_roles] using hangle i
  have hupper := Energy.Harmonic.RationalHarmonicCertificate.sound c.harmonic hh
    (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.angle g) z (radius^2) hboundary hrods
  rw [c.pair_binding he hb g] at hupper
  change D^2*Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y ≤
    c.elementary.polynomial.eval (fun i => (c.elementary.cap : ℝ)-g i)-(target : ℝ) at hhom
  change 0 < D^2*Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y at hstrict
  linarith

/-- A positivity theorem on the entire capped simplex can be used without
any auxiliary paths, as for the ordinary wheel moment endpoint. -/
theorem analytic_check_sound {n f e k r actualCount : ℕ} (hn : 0 < n)
    (c : Certificate n f e k r) (target : ℚ) (h : c.analyticCheck target=true)
    (positive : ∀ y : Fin (n+1) → ℝ,
      (∀ i, 0 ≤ y i ∧ y i ≤ (c.normalizedCap : ℝ)) → (∑ i, y i=1) →
        0 < Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y)
    (centers : Fin actualCount → Point) (p : Placement actualCount)
    (radius : ℝ) (x : RVec n) (hp : p.Premises c.data centers radius)
    (hangle : ∀ i : Fin (n+1), p.anchors i.val=
      (Real.cos (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i), Real.sin (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)))
    (hturn : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hradius : radius^2 ≤ (target : ℝ)) : False := by
  have hc : c.data.check=true ∧ Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic=true ∧
      c.elementary.check=true ∧ (c.homogeneous target).check=true ∧
      DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n+1) c.elementary.cap c.normalizedCap=true ∧ c.Binding := by
    simpa only [analyticCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  have hd := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check_sound hn c.elementary.cap c.normalizedCap hc.2.2.2.2.1
    (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) hturn
  exact analytic_point_excluded hn c target h centers p radius x hp hangle hturn hradius
    (positive _ hd.2.2.1 hd.2.2.2)

/-- The copositive instance supplies the positive quadratic theorem from
its finite Gram check. No numerical lower bound is assumed. -/
theorem check_sound {n f e k r actualCount : ℕ} (hn : 0 < n)
    (c : Certificate n f e k r) (target : ℚ) (h : c.check target=true)
    (centers : Fin actualCount → Point) (p : Placement actualCount)
    (radius : ℝ) (x : RVec n) (hp : p.Premises c.data centers radius)
    (hangle : ∀ i : Fin (n+1), p.anchors i.val=
      (Real.cos (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i), Real.sin (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)))
    (hturn : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hradius : radius^2 ≤ (target : ℝ)) : False := by
  have hc : c.data.check=true ∧ Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic=true ∧
      c.elementary.check=true ∧ (c.homogeneous target).check=true ∧ c.copositive.check=true ∧
      DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n+1) c.elementary.cap c.normalizedCap=true ∧ c.Binding := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  rcases hc with ⟨hd, hh, he, hm, hcop, hdef, hb⟩
  have ha : c.analyticCheck target=true := by
    simpa only [analyticCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using
      And.intro hd (And.intro hh (And.intro he (And.intro hm (And.intro hdef hb))))
  exact analytic_check_sound hn c target ha
    (fun y hy hm => c.copositive.check_sound hcop y (fun i => (hy i).1) hm)
    centers p radius x hp hangle hturn hradius

/-- The moment instance uses this shared physical consumer after proving
its capped-simplex positivity by `MomentPhaseBatch.Certificate.check_sound`.
This premise is a pure quadratic endpoint, not an angular minorant. -/
theorem analytic_framed_excluded {n f e k r : ℕ} (hn : 0 < n)
    (c : Certificate n f e k r) (hc : c.analyticCheck (upperRadiusQ^2)=true)
    (positive : ∀ y : Fin (n+1) → ℝ,
      (∀ i, 0 ≤ y i ∧ y i ≤ (c.normalizedCap : ℝ)) → (∑ i, y i=1) →
        0 < Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y)
    {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (checkedFrame : frame.check=true)
    (I : FramedIncidence C hcount c.data frame) : False := by
  apply analytic_check_sound hn c (upperRadiusQ^2) hc positive
    (CompetitorGeometry.FramedIncidence.centers C hcount frame) I.normalizedPlacement C.coveringRadius
    (CompetitorGeometry.FramedIncidence.coordinates C hcount frame) I.normalizedPremises
  · intro i
    simpa only [DiskCovering.Geometry.Wheel.RelativeBoundaryAngle.unitPoint, DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint, one_mul] using I.normalizedAnchor checkedFrame i
  · exact CompetitorGeometry.FramedIncidence.normalizedDomain (C:=C) (hcount:=hcount) checkedFrame
  · simpa only [pow_two, upperRadius, Rat.cast_mul] using
      mul_self_le_mul_self C.radius_nonneg C.below_upper.le

theorem framed_competitor_excluded {n f e k r : ℕ} (hn : 0 < n)
    (c : Certificate n f e k r) (hc : c.check (upperRadiusQ^2)=true)
    {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (checkedFrame : frame.check=true)
    (I : FramedIncidence C hcount c.data frame) : False := by
  apply Certificate.check_sound hn c (upperRadiusQ^2) hc (CompetitorGeometry.FramedIncidence.centers C hcount frame)
    I.normalizedPlacement C.coveringRadius (CompetitorGeometry.FramedIncidence.coordinates C hcount frame) I.normalizedPremises
  · intro i
    simpa only [DiskCovering.Geometry.Wheel.RelativeBoundaryAngle.unitPoint, DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint, one_mul] using I.normalizedAnchor checkedFrame i
  · exact CompetitorGeometry.FramedIncidence.normalizedDomain (C:=C) (hcount:=hcount) checkedFrame
  · simpa only [pow_two, upperRadius, Rat.cast_mul] using
      mul_self_le_mul_self C.radius_nonneg C.below_upper.le
end Certificate






end DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch
