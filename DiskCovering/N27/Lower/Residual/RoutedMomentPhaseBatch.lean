module

public import DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch
public import DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch

@[expose] public section

/-! Uniform actual-route moment consumers for the B16 pre-frontiers.
Every original positive-price path has a literal checked rod route. Source
and auxiliary network use one center map, one actual frame and the same
four ORIGINAL radian caps. No continuous bound is a certificate field. -/
namespace DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.N27.Lower.Residual.CompetitorGeometry
open scoped BigOperators
open DiskCovering.N27.Lower.Residual.PhaseLeaf PhaseClosure.B17PrefixTransport DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle

structure Route (B : ℕ) (auxiliary : Data) where
  left : Fin B
  right : Fin B
  arcGapCount : ℕ
  centerEdges : Fin 4
  route : Path auxiliary

namespace Route

def check {B : ℕ} {auxiliary : Data} (p : Route B auxiliary) : Bool := decide
  (p.route.check=true ∧ p.route.start=.inl (.anchor p.left.val) ∧
    p.route.finish=.inl (.anchor p.right.val) ∧ p.route.steps ≤ 2*(p.centerEdges.val+1) ∧
    p.arcGapCount=SourcePathDomain.Cyclic.steps p.left p.right ∧
    (p.arcGapCount : ℚ)*radianGapCap < circumferenceLower-radianPathCap p.centerEdges)

theorem actual_span {B : ℕ} {auxiliary : Data} (p : Route B auxiliary)
    (hc : p.check=true) (cyclicCheck : SourcePathDomain.Cyclic.check B=true)
    {m : ℕ} (place : Placement m) (centers : Fin m → Point) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hrods : place.Premises auxiliary centers radius)
    (turn : Fin B → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin B, place.anchors i.val=unitPoint (2*Real.pi*turn i)) :
    2*Real.pi*forwardSpan turn p.left p.right ≤ (radianPathCap p.centerEdges : ℝ) := by
  rcases of_decide_eq_true hc with ⟨hroute,hstart,hfinish,hsteps,hcount,hbranch⟩
  exact DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch.actual_radian_span_of_route cyclicCheck p.left p.right
    p.centerEdges p.route hroute hstart hfinish hsteps
    (by simpa only [hcount] using hbranch) place centers radius hr hrU hrods turn hturn hanchor

end Route

structure Bound (B : ℕ) (auxiliary : Data) (paths : ℕ) where
  index : Fin paths
  path : Route B auxiliary
  mass : ℚ

structure Certificate (n free rods pairs paths rows active : ℕ) where
  physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n free rods pairs 0
  moment : DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Certificate (n+1) paths rows
  auxiliary : Data
  bound : Fin active → Bound (n+1) auxiliary paths

namespace Certificate
variable {n f e k p r a : ℕ}

def Bindings (c : Certificate n f e k p r a) : Prop :=
  SourcePathDomain.Cyclic.check (n+1)=true ∧ c.moment.cap=c.physical.normalizedCap ∧
  c.physical.elementary.cap=radianGapCap ∧
  (∀ i j, c.moment.matrix i j=c.physical.matrix i j) ∧
  (∀ i, (c.bound i).path.check=true ∧ 0 ≤ (c.bound i).mass ∧
    (c.bound i).mass*(DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n+1) radianGapCap).hi ≤
      ((c.bound i).path.arcGapCount : ℚ)*radianGapCap-radianPathCap (c.bound i).path.centerEdges ∧
    (c.moment.path (c.bound i).index).constant= -(c.bound i).mass ∧
    ∀ j, (c.moment.path (c.bound i).index).linear j=
      SourcePathDomain.Cyclic.select (c.bound i).path.left (c.bound i).path.right j) ∧
  (∀ i, c.moment.ActivePath i → ∃ j, (c.bound j).index=i)

instance (c : Certificate n f e k p r a) : Decidable c.Bindings := by
  unfold Bindings MomentPhaseBatch.Certificate.ActivePath
  infer_instance

def check (c : Certificate n f e k p r a) : Bool :=
  c.physical.analyticCheck (upperRadiusQ^2) && c.moment.check && decide c.Bindings

/-- Every needed original LP path is derived from the common auxiliary
placement, including its exact cyclic orientation and original cap. -/
theorem actual_moment_domain (hn : 0<n) (c : Certificate n f e k p r a) (hc : c.check=true)
    {m : ℕ} (centers : Fin m → Point) (aux : Placement m) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (haux : aux.Premises c.auxiliary centers radius)
    (turn : Fin (n+1) → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin (n+1), aux.anchors i.val=unitPoint (2*Real.pi*turn i)) :
    c.moment.Domain (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.normalized c.physical.elementary.cap turn) := by
  have hv : c.physical.analyticCheck (upperRadiusQ^2)=true ∧ c.moment.check=true ∧ c.Bindings := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  rcases hv.2.2 with ⟨hcyclic,hH,hcap,_hA,hbound,hcover⟩
  have hh : c.physical.data.check=true ∧ Energy.Harmonic.RationalHarmonicCertificate.check c.physical.harmonic=true ∧
      c.physical.elementary.check=true ∧ (c.physical.homogeneous (upperRadiusQ^2)).check=true ∧
      DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n+1) c.physical.elementary.cap c.physical.normalizedCap=true ∧
      c.physical.Binding := by
    simpa only [EnergyPhysicalPhaseBatch.Certificate.analyticCheck,Bool.and_eq_true,
      decide_eq_true_eq,and_assoc] using hv.1
  have hd := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check_sound hn c.physical.elementary.cap
    c.physical.normalizedCap hh.2.2.2.2.1 turn hturn
  have hD : 0 < DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budget (n+1) radianGapCap := by
    simpa only [hcap] using hd.2.1
  refine ⟨?_,hd.2.2.2,?_⟩
  · simpa only [hH] using hd.2.2.1
  · intro path hpath
    obtain ⟨i,hi⟩ := hcover path hpath
    rw [← hi]
    rcases hbound i with ⟨hcheck,hm0,hm,hconst,hlin⟩
    have hcount : (c.bound i).path.arcGapCount=
        SourcePathDomain.Cyclic.steps (c.bound i).path.left (c.bound i).path.right :=
      (of_decide_eq_true hcheck).2.2.2.2.1
    have hspan := (c.bound i).path.actual_span hcheck hcyclic aux centers radius hr hrU haux
      turn hturn hanchor
    have hp := DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch.normalized_row_of_span hcyclic
      (c.bound i).path.left (c.bound i).path.right (c.bound i).path.centerEdges
      (c.bound i).mass hm0 (by simpa only [hcount] using hm) hD turn hspan
    have heq (y : Fin (n+1) → ℝ) : (c.moment.path (c.bound i).index).eval y=
        (MomentPhaseBatch.Affine.mk (-(c.bound i).mass)
          (SourcePathDomain.Cyclic.select (c.bound i).path.left (c.bound i).path.right)).eval y := by
      simp only [MomentPhaseBatch.Affine.eval,hconst]
      simp_rw [hlin]
    rw [heq,hcap]
    exact hp

/-- Source and auxiliary physical networks are supplied together with
one literal global center map. All analytic bounds are derived internally. -/
theorem same_placement_excluded (hn : 0<n) (c : Certificate n f e k p r a) (hc : c.check=true)
    {m : ℕ} (centers : Fin m → Point) (place aux : Placement m) (radius : ℝ)
    (_sameCenters : place.centerMap=aux.centerMap)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hplace : place.Premises c.physical.data centers radius)
    (haux : aux.Premises c.auxiliary centers radius)
    (x : RVec n) (hturn : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hplaceAnchor : ∀ i : Fin (n+1), place.anchors i.val=unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (hauxAnchor : ∀ i : Fin (n+1), aux.anchors i.val=unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)) : False := by
  have hv : c.physical.analyticCheck (upperRadiusQ^2)=true ∧ c.moment.check=true ∧ c.Bindings := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  have hdomain := actual_moment_domain hn c hc centers aux radius hr hrU haux
    (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) hturn hauxAnchor
  have hpositive := c.moment.check_sound hv.2.1 _ hdomain
  have hmatrix := hv.2.2.2.2.2.1
  simp_rw [hmatrix] at hpositive
  apply EnergyPhysicalPhaseBatch.Certificate.analytic_point_excluded
    hn c.physical (upperRadiusQ^2) hv.1 centers place radius x hplace
  · intro i
    simpa only [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,one_mul] using hplaceAnchor i
  · exact hturn
  · simpa only [pow_two,upperRadius,Rat.cast_mul] using mul_self_le_mul_self hr hrU
  · exact hpositive

/-- The same actual competitor, frame and global center map realize both
networks. Normalization preserves that center map definitionally. -/
theorem framed_competitor_excluded (hn : 0<n) (c : Certificate n f e k p r a) (hc : c.check=true)
    {R : ℝ} (C : DiskCovering.N27.Lower.Classification.ActualCompetitor R)
    (hcount : C.ownerCycle.count=n+1) (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1))
    (hframe : frame.check=true)
    (source : FramedIncidence C hcount c.physical.data frame)
    (paths : FramedIncidence C hcount c.auxiliary frame)
    (same : source.placement.centerMap=paths.placement.centerMap) : False := by
  exact same_placement_excluded hn c hc (CompetitorGeometry.FramedIncidence.centers C hcount frame)
    source.normalizedPlacement paths.normalizedPlacement C.coveringRadius same
    C.radius_nonneg C.below_upper.le source.normalizedPremises paths.normalizedPremises
    (CompetitorGeometry.FramedIncidence.coordinates C hcount frame)
    (CompetitorGeometry.FramedIncidence.normalizedDomain (C:=C) (hcount:=hcount) hframe)
    (source.normalizedAnchor hframe) (paths.normalizedAnchor hframe)



end Certificate

end DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch
