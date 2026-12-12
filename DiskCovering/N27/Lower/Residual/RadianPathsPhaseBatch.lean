module

public import DiskCovering.N27.Lower.Residual.DeficitPhaseBatch
meta import DiskCovering.N27.Lower.Residual.DeficitPhaseBatch
public import DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport
public import DiskCovering.N27.Lower.Residual.PhysicalPositions
meta import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section


/-! The ORIGINAL B17 prefix radian path constants. They are checked
directly, not replaced by the different turn-coordinate caps. Each row
comes from a checked route through one physical auxiliary placement and
the same actual framed angles. The long-arc branch is explicitly removed.
All normalized inequalities and their endpoints are closed. -/
namespace DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)
open scoped BigOperators
open PhaseClosure.B17PrefixTransport DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Interval DiskCovering.Exact.Certificate

theorem scalar_check :
    (∀ ell : Fin 4,
      0 < ((ell.val+1 : ℕ) : ℚ)*upperRadiusQ ∧
      ((ell.val+1 : ℕ) : ℚ)*upperRadiusQ < 1 ∧
      0 < radianPathCap ell ∧ radianPathCap ell < DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo ∧
      DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (radianPathCap ell/2)
        (((ell.val+1 : ℕ) : ℚ)*upperRadiusQ) 1=true) ∧
    2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi*DiskCovering.N27.Lower.Residual.PathDomain.gapCap ≤ radianGapCap ∧
    circumferenceLower ≤ 2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo ∧
    0 < (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds 17 radianGapCap).lo := by native_decide

theorem arcsin_original_cap (ell : Fin 4) :
    2*Real.arcsin (((ell.val+1 : ℕ) : ℝ)*upperRadius) ≤ (radianPathCap ell : ℝ) := by
  have h := scalar_check.1 ell
  have ha0 : (0 : ℝ) < ((ell.val+1 : ℕ) : ℝ)*upperRadius := by
    have hq : (0 : ℝ) < (((ell.val+1 : ℕ) : ℚ)*upperRadiusQ : ℚ) :=
      Rat.cast_pos.mpr h.1
    simpa only [upperRadius, Rat.cast_mul, Rat.cast_natCast] using hq
  have ha1 : ((ell.val+1 : ℕ) : ℝ)*upperRadius < 1 := by
    change ((ell.val+1 : ℕ) : ℝ)*(upperRadiusQ : ℝ) < 1
    exact_mod_cast h.2.1
  have hc0 : (0 : ℝ) < radianPathCap ell := Rat.cast_pos.mpr h.2.2.1
  have hcpi : (radianPathCap ell : ℝ) < Real.pi := by
    have hq : (radianPathCap ell : ℝ) < (DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo : ℝ) := by
      exact_mod_cast h.2.2.2.1
    exact hq.trans_le DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.1
  have hsin := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ h.2.2.2.2).1
  have harc := (Real.arcsin_le_iff_le_sin
    (show ((ell.val+1 : ℕ) : ℝ)*upperRadius ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, ha1.le⟩)
    (show (radianPathCap ell : ℝ)/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos], by linarith⟩)).2
      (by simpa only [upperRadius, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div,
        Rat.cast_ofNat] using hsin)
  linarith

private theorem unitPoint_wrap {B : ℕ} (turn : Fin B → ℝ) (a b : Fin B) :
    unitPoint (2*Real.pi*(turn b+(wrap a b : ℝ)))=unitPoint (2*Real.pi*turn b) := by
  by_cases h : b.val < a.val
  · simp only [wrap, ite_eq_left h, Rat.cast_one]
    rw [show 2*Real.pi*(turn b+1)=2*Real.pi*turn b+2*Real.pi by ring]
    exact unitPoint_add_two_pi _
  · simp [wrap, h]

private noncomputable def middle (a b : Point) : Point := ((a.1+b.1)/2,(a.2+b.2)/2)
private theorem middle_distances (a b : Point) :
    sqDist (middle a b) a=sqDist a b/4 ∧ sqDist (middle a b) b=sqDist a b/4 := by
  constructor <;> unfold middle sqDist <;> ring

/-- A route through one actual placement bounds the original short radian
arc for any owner count. The strict complementary-arc screen is a finite
condition on the ORIGINAL cap and cyclic step count; no different global
frame or center map is introduced. -/
theorem actual_radian_span_of_route {B : ℕ} (cyclicCheck : SourcePathDomain.Cyclic.check B=true)
    {auxiliary : Data} (left right : Fin B) (ell : Fin 4) (route : Path auxiliary)
    (hroute : route.check=true)
    (hstart : route.start=.inl (.anchor left.val))
    (hfinish : route.finish=.inl (.anchor right.val))
    (hsteps : route.steps ≤ 2*(ell.val+1))
    (hbranch : (SourcePathDomain.Cyclic.steps left right : ℚ)*radianGapCap <
      circumferenceLower-radianPathCap ell)
    {m : ℕ} (place : Placement m) (centers : Fin m → Point) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hrods : place.Premises auxiliary centers radius)
    (turn : Fin B → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin B, place.anchors i.val=unitPoint (2*Real.pi*turn i)) :
    2*Real.pi*forwardSpan turn left right ≤ (radianPathCap ell : ℝ) := by
  let a : ℝ := ((ell.val+1 : ℕ) : ℝ)*upperRadius
  have ha0 : 0 < a := by
    dsimp only [a]
    exact mul_pos (by positivity) upperRadius_pos
  have ha1 : a < 1 := by
    have h := (scalar_check.1 ell).2.1
    dsimp only [a,upperRadius]
    exact_mod_cast h
  have hasin := arcsin_original_cap ell
  change 2*Real.arcsin a ≤ (radianPathCap ell : ℝ) at hasin
  have hlen := route.distance_le hroute place centers radius hr hrods
  rw [hstart,hfinish] at hlen
  simp only [DiskCovering.N27.Lower.Residual.Placement.position_roles,hanchor] at hlen
  have hsR : (route.steps : ℝ) ≤ 2*((ell.val+1 : ℕ) : ℝ) := by
    exact_mod_cast hsteps
  have hlenU : (route.steps : ℝ)*radius ≤ 2*a := by
    have hfirst := mul_le_mul_of_nonneg_left hrU (Nat.cast_nonneg route.steps)
    have hsecond := mul_le_mul_of_nonneg_right hsR upperRadius_pos.le
    dsimp only [a]
    nlinarith
  have hsq := length_sq (vsub (unitPoint (2*Real.pi*turn left))
    (unitPoint (2*Real.pi*turn right)))
  change _=sqDist _ _ at hsq
  have hlen0 := length_nonneg (vsub (unitPoint (2*Real.pi*turn left))
    (unitPoint (2*Real.pi*turn right)))
  have hdist : sqDist (unitPoint (2*Real.pi*turn left))
      (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ)))) ≤ (2*a)^2 := by
    rw [unitPoint_wrap]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hlen.trans hlenU)) (show 0 ≤ 2*a+length
      (vsub (unitPoint (2*Real.pi*turn left)) (unitPoint (2*Real.pi*turn right))) by linarith)]
  have hg := SourcePathDomain.Cyclic.span_bounds cyclicCheck turn hturn left right
  have hradcap : 2*Real.pi*(DiskCovering.N27.Lower.Residual.PathDomain.gapCap : ℝ) ≤ (radianGapCap : ℝ) := by
    have hq : (2 : ℝ)*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi : ℝ)*(DiskCovering.N27.Lower.Residual.PathDomain.gapCap : ℝ) ≤ radianGapCap := by
      exact_mod_cast scalar_check.2.1
    have hn : (0 : ℝ) ≤ DiskCovering.N27.Lower.Residual.PathDomain.gapCap := by norm_num [DiskCovering.N27.Lower.Residual.PathDomain.gapCap,DiskCovering.N27.Lower.Residual.PathDomain.scale]
    have hpi := mul_le_mul_of_nonneg_right DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.2 hn
    linarith
  have hspan : 2*Real.pi*forwardSpan turn left right ≤
      (SourcePathDomain.Cyclic.steps left right : ℝ)*(radianGapCap : ℝ) := by
    have hfirst := mul_le_mul_of_nonneg_left hg.2 (show (0 : ℝ) ≤ 2*Real.pi by positivity)
    have hsecond := mul_le_mul_of_nonneg_left hradcap (Nat.cast_nonneg (SourcePathDomain.Cyclic.steps left right))
    nlinarith
  have hcirc : (circumferenceLower : ℝ) ≤ 2*Real.pi := by
    have h : (circumferenceLower : ℝ) ≤ 2*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo : ℝ) := by
      exact_mod_cast scalar_check.2.2.1
    linarith [DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.1]
  have hbranchR : (SourcePathDomain.Cyclic.steps left right : ℝ)*(radianGapCap : ℝ) <
      (circumferenceLower : ℝ)-(radianPathCap ell : ℝ) := by
    exact_mod_cast hbranch
  have hlift : 2*Real.pi*(turn right+(wrap left right : ℝ))-
      2*Real.pi*turn left=2*Real.pi*forwardSpan turn left right := by
    unfold forwardSpan
    ring
  have hm := middle_distances (unitPoint (2*Real.pi*turn left))
    (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ))))
  have hlo : sqDist (middle (unitPoint (2*Real.pi*turn left))
      (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ)))))
      (unitPoint (2*Real.pi*turn left)) ≤ 4*(a/2)^2 := by rw [hm.1]; nlinarith
  have hhi : sqDist (middle (unitPoint (2*Real.pi*turn left))
      (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ)))))
      (unitPoint (2*Real.pi*(turn right+(wrap left right : ℝ)))) ≤ 4*(a/2)^2 := by
    rw [hm.2]
    nlinarith
  have hshort : 2*Real.pi*(turn right+(wrap left right : ℝ))-
      2*Real.pi*turn left < 2*Real.pi-2*Real.arcsin (2*(a/2)) := by
    rw [hlift,show 2*(a/2)=a by ring]
    linarith
  have hord : 2*Real.pi*turn left ≤
      2*Real.pi*(turn right+(wrap left right : ℝ)) := by
    apply sub_nonneg.mp
    rw [hlift]
    exact mul_nonneg (by positivity) hg.1
  have h := DiskCovering.Geometry.Radial.BoundaryArcCapacity.span_le_cap_of_lt_complement
    (show 0 ≤ a/2 by linarith) (show a/2 < 1/2 by linarith) hord hshort hlo hhi
  rw [hlift,show 2*(a/2)=a by ring] at h
  exact h.trans hasin

/-- The original B17 priced-path interface is a specialization of the
same physical route theorem; fixed and priced-free maps use the same rule. -/
theorem actual_radian_span {auxiliary : Data} (path : PricedPath auxiliary)
    (checked : path.check=true) {m : ℕ} (place : Placement m)
    (centers : Fin m → Point) (radius : ℝ) (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hrods : place.Premises auxiliary centers radius)
    (turn : Fin 17 → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin 17, place.anchors i.val=unitPoint (2*Real.pi*turn i)) :
    2*Real.pi*forwardSpan turn path.left path.right ≤ (radianPathCap path.centerEdges : ℝ) := by
  rcases of_decide_eq_true checked with
    ⟨hroute,hstart,hfinish,hsteps,hcount,_hpositive,_height,hbranch⟩
  exact actual_radian_span_of_route DiskCovering.N27.Lower.Residual.PhaseBatch.check_seventeen path.left path.right
    path.centerEdges path.route hroute hstart hfinish hsteps
    (by simpa only [hcount] using hbranch) place centers radius hr hrU hrods turn hturn hanchor

def row {auxiliary : Data} (path : PricedPath auxiliary) (mass : ℚ) : DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine 17 :=
  ⟨-mass,SourcePathDomain.Cyclic.select path.left path.right⟩

/-- The algebraic conversion of an ACTUAL radian span bound to the same
normalized deficit vector, uniform in the owner count. Its span premise
is supplied by `actual_radian_span_of_route`, not stored as source data. -/
theorem normalized_row_of_span {B : ℕ} (cyclicCheck : SourcePathDomain.Cyclic.check B=true)
    (left right : Fin B) (ell : Fin 4) (mass : ℚ) (hmass0 : 0 ≤ mass)
    (hmass : mass*(DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds B radianGapCap).hi ≤
      (SourcePathDomain.Cyclic.steps left right : ℚ)*radianGapCap-radianPathCap ell)
    (hpositive : 0 < DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budget B radianGapCap)
    (turn : Fin B → ℝ)
    (hn : 2*Real.pi*forwardSpan turn left right ≤ (radianPathCap ell : ℝ)) :
    0 ≤ (MomentPhaseBatch.Affine.mk (-mass) (SourcePathDomain.Cyclic.select left right)).eval
      (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.normalized radianGapCap turn) := by
  let D := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budget B radianGapCap
  have hD : 0 < D := hpositive
  have hselect : ∑ i : Fin B, (SourcePathDomain.Cyclic.select left right i : ℝ)=
      (SourcePathDomain.Cyclic.steps left right : ℝ) := by
    exact_mod_cast (of_decide_eq_true cyclicCheck left right).1
  have hspan := SourcePathDomain.Cyclic.span_decomposition cyclicCheck turn left right
  have hid : (∑ i : Fin B, (SourcePathDomain.Cyclic.select left right i : ℝ)*
      DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.deficit radianGapCap turn i) =
        (SourcePathDomain.Cyclic.steps left right : ℝ)*(radianGapCap : ℝ)-2*Real.pi*forwardSpan turn left right := by
    simp only [DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.deficit,DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.gap,DiskCovering.N27.Lower.Residual.PhaseFrame.gaps,mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,hselect,hspan]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hm : (mass : ℝ)*D ≤ (SourcePathDomain.Cyclic.steps left right : ℝ)*(radianGapCap : ℝ)-
      (radianPathCap ell : ℝ) := by
    have hq : (mass : ℝ)*((DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds B radianGapCap).hi : ℝ) ≤
        (SourcePathDomain.Cyclic.steps left right : ℝ)*(radianGapCap : ℝ)-(radianPathCap ell : ℝ) := by
      exact_mod_cast hmass
    exact (mul_le_mul_of_nonneg_left (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budget_contains B radianGapCap).2
      (Rat.cast_nonneg.mpr hmass0)).trans hq
  have hl : (mass : ℝ) ≤ (∑ i : Fin B, (SourcePathDomain.Cyclic.select left right i : ℝ)*
      DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.deficit radianGapCap turn i)/D := by
    apply (le_div_iff₀ hD).2
    rw [hid]
    linarith
  have heval : (MomentPhaseBatch.Affine.mk (-mass) (SourcePathDomain.Cyclic.select left right)).eval (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.normalized radianGapCap turn) =
      -(mass : ℝ)+(∑ i : Fin B, (SourcePathDomain.Cyclic.select left right i : ℝ)*
        DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.deficit radianGapCap turn i)/D := by
    dsimp only [MomentPhaseBatch.Affine.eval,DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.normalized]
    simp only [Rat.cast_neg]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
  rw [heval]
  linarith

/-- The same normalized deficits satisfy the original positive-price
path row. The new mass may be rounded down; it is never silently raised.
The exact coefficient check is `mass*Dhi ≤ h*cap-originalPathCap`. -/
theorem normalized_row {auxiliary : Data} (path : PricedPath auxiliary)
    (checked : path.check=true) (mass : ℚ) (hmass0 : 0 ≤ mass)
    (hmass : mass*(DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds 17 radianGapCap).hi ≤
      (path.arcGapCount : ℚ)*radianGapCap-radianPathCap path.centerEdges)
    {m : ℕ} (place : Placement m) (centers : Fin m → Point)
    (radius : ℝ) (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hrods : place.Premises auxiliary centers radius)
    (turn : Fin 17 → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin 17, place.anchors i.val=unitPoint (2*Real.pi*turn i)) :
    0 ≤ (row path mass).eval (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.normalized radianGapCap turn) := by
  have hD : 0 < DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budget 17 radianGapCap :=
    (Rat.cast_pos.mpr scalar_check.2.2.2).trans_le
      (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budget_contains 17 radianGapCap).1
  have hcount : path.arcGapCount=SourcePathDomain.Cyclic.steps path.left path.right :=
    (of_decide_eq_true checked).2.2.2.2.1
  exact normalized_row_of_span DiskCovering.N27.Lower.Residual.PhaseBatch.check_seventeen path.left path.right path.centerEdges
    mass hmass0 (by simpa only [hcount] using hmass) hD turn
    (actual_radian_span path checked place centers radius hr hrU hrods turn hturn hanchor)






end DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch
