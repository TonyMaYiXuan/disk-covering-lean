module

public import DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch
public import DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch

@[expose] public section

/-! Complete prefix moment consumption with the original positive-price
path obligations. The source energy and auxiliary routes use one physical
center map and one actual frame. Original unpriced LP rows remain in the
moment certificate, but do not create new geometric obligations. -/
namespace DiskCovering.N27.Lower.Residual.PathMomentPhaseBatch
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open scoped BigOperators
open DiskCovering.N27.Lower.Residual.PhaseLeaf PhaseClosure.B17PrefixTransport DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle

structure Bound (auxiliary : Data) (paths : ℕ) where
  index : Fin paths
  path : PricedPath auxiliary
  mass : ℚ

structure Certificate (free rods pairs paths rows active : ℕ) where
  physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate 16 free rods pairs 0
  moment : DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Certificate 17 paths rows
  auxiliary : Data
  bound : Fin active → Bound auxiliary paths

namespace Certificate
variable {f e k p r a : ℕ}

def Bindings (c : Certificate f e k p r a) : Prop :=
  c.physical.data.geometry.B=17 ∧ c.physical.data.positiveScope=true ∧
  c.moment.cap=c.physical.normalizedCap ∧ c.physical.elementary.cap=radianGapCap ∧
  (∀ i j, c.moment.matrix i j=c.physical.matrix i j) ∧
  (∀ i, (c.bound i).path.check=true ∧ 0 ≤ (c.bound i).mass ∧
    (c.bound i).mass*(DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds 17 radianGapCap).hi ≤
      ((c.bound i).path.arcGapCount : ℚ)*radianGapCap-radianPathCap (c.bound i).path.centerEdges ∧
    (c.moment.path (c.bound i).index).constant= -(c.bound i).mass ∧
    ∀ j, (c.moment.path (c.bound i).index).linear j=
      SourcePathDomain.Cyclic.select (c.bound i).path.left (c.bound i).path.right j) ∧
  (∀ i, c.moment.ActivePath i → ∃ j, (c.bound j).index=i)

instance (c : Certificate f e k p r a) : Decidable c.Bindings := by
  unfold Bindings MomentPhaseBatch.Certificate.ActivePath
  infer_instance

def check (c : Certificate f e k p r a) : Bool :=
  c.physical.analyticCheck (upperRadiusQ^2) && c.moment.check && decide c.Bindings

def source (c : Certificate f e k p r a) : PhaseClosure.B17PrefixTransport.Source where
  method := .deficitPathMoment
  data := c.physical.data
  auxiliary := c.auxiliary
  pricedPaths := (List.finRange a).map (fun i => (c.bound i).path)

theorem source_checked (c : Certificate f e k p r a) (hc : c.check=true) : c.source.check=true := by
  have hv : c.physical.analyticCheck (upperRadiusQ^2)=true ∧ c.moment.check=true ∧ c.Bindings := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  rcases hv.2.2 with ⟨hB,hscope,_hH,_hcap,_hA,hbound,_hcover⟩
  have hdata : c.physical.data.check=true := by
    have hh : c.physical.data.check=true ∧
        Energy.Harmonic.RationalHarmonicCertificate.check c.physical.harmonic=true ∧
        c.physical.elementary.check=true ∧ (c.physical.homogeneous (upperRadiusQ^2)).check=true ∧
        DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check 17 c.physical.elementary.cap c.physical.normalizedCap=true ∧
        c.physical.Binding := by
      simpa only [EnergyPhysicalPhaseBatch.Certificate.analyticCheck,Bool.and_eq_true,
        decide_eq_true_eq,and_assoc] using hv.1
    exact hh.1
  apply decide_eq_true
  refine ⟨hdata,hB,hscope,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro path hpath
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hpath
    exact (hbound i).1
  · intro h
    cases h

/-- All active LP path inequalities are now derived from actual rods. -/
theorem actual_moment_domain (c : Certificate f e k p r a) (hc : c.check=true)
    {m : ℕ} (centers : Fin m → Point) (aux : Placement m) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (haux : aux.Premises c.auxiliary centers radius)
    (turn : Fin 17 → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin 17, aux.anchors i.val=unitPoint (2*Real.pi*turn i)) :
    c.moment.Domain (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.normalized c.physical.elementary.cap turn) := by
  have hv : c.physical.analyticCheck (upperRadiusQ^2)=true ∧ c.moment.check=true ∧ c.Bindings := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  rcases hv.2.2 with ⟨_hB,_hscope,hH,hcap,_hA,hbound,hcover⟩
  have hh : c.physical.data.check=true ∧ Energy.Harmonic.RationalHarmonicCertificate.check c.physical.harmonic=true ∧
      c.physical.elementary.check=true ∧ (c.physical.homogeneous (upperRadiusQ^2)).check=true ∧
      DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check 17 c.physical.elementary.cap c.physical.normalizedCap=true ∧
      c.physical.Binding := by
    simpa only [EnergyPhysicalPhaseBatch.Certificate.analyticCheck,Bool.and_eq_true,
      decide_eq_true_eq,and_assoc] using hv.1
  have hd := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check_sound (by omega : 0<16) c.physical.elementary.cap
    c.physical.normalizedCap hh.2.2.2.2.1 turn hturn
  refine ⟨?_,hd.2.2.2,?_⟩
  · simpa only [hH] using hd.2.2.1
  · intro path hpath
    obtain ⟨i,hi⟩ := hcover path hpath
    rw [← hi]
    rcases hbound i with ⟨hcheck,hm0,hm,hconst,hlin⟩
    have hp := DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch.normalized_row (c.bound i).path hcheck (c.bound i).mass hm0 hm
      aux centers radius hr hrU haux turn hturn hanchor
    have heq (y : Fin 17 → ℝ) : (c.moment.path (c.bound i).index).eval y=
        (DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch.row (c.bound i).path (c.bound i).mass).eval y := by
      simp only [MomentPhaseBatch.Affine.eval,DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch.row,hconst]
      simp_rw [hlin]
    rw [heq,hcap]
    exact hp

/-- The complete continuous contradiction for one original prefix source
and its exact auxiliary paths. The equality is the original global-map
contract, not a fresh choice of a center for each path occurrence. -/
theorem same_placement_excluded (c : Certificate f e k p r a) (hc : c.check=true)
    {m : ℕ} (centers : Fin m → Point) (place aux : Placement m) (radius : ℝ)
    (_sameCenters : place.centerMap=aux.centerMap)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hplace : place.Premises c.physical.data centers radius)
    (haux : aux.Premises c.auxiliary centers radius)
    (x : RVec 16) (hturn : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hplaceAnchor : ∀ i : Fin 17, place.anchors i.val=unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (hauxAnchor : ∀ i : Fin 17, aux.anchors i.val=unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)) : False := by
  have hv : c.physical.analyticCheck (upperRadiusQ^2)=true ∧ c.moment.check=true ∧ c.Bindings := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  have hdomain := c.actual_moment_domain hc centers aux radius hr hrU haux
    (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) hturn hauxAnchor
  have hpositive := c.moment.check_sound hv.2.1 _ hdomain
  have hmatrix := hv.2.2.2.2.2.2.1
  simp_rw [hmatrix] at hpositive
  apply EnergyPhysicalPhaseBatch.Certificate.analytic_point_excluded
    (by omega : 0<16) c.physical (upperRadiusQ^2) hv.1 centers place radius x hplace
  · intro i
    simpa only [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,one_mul] using hplaceAnchor i
  · exact hturn
  · simpa only [pow_two,upperRadius,Rat.cast_mul] using mul_self_le_mul_self hr hrU
  · exact hpositive

/-- This is the exact old prefix transport interface. Its numerical and
continuous content has been proved above; no arbitrary lower bound is
inserted as a field of the pure certificate. -/
theorem continuous_lower (c : Certificate f e k p r a) (hc : c.check=true) :
    c.source.ContinuousLower := by
  change c.source.PathMomentLower
  intro m centers place aux radius hsame hr hrU hplace haux _hpaths x hturn hplaceAnchor hauxAnchor
  exact False.elim (c.same_placement_excluded hc centers place aux radius hsame hr hrU
    hplace haux x hturn hplaceAnchor hauxAnchor)




end Certificate
end DiskCovering.N27.Lower.Residual.PathMomentPhaseBatch
