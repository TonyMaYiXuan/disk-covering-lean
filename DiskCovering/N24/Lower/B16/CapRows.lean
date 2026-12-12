module

public import DiskCovering.N24.Lower.B16.CapIntervals
public import DiskCovering.N24.Lower.B16.OwnerSpans
public import DiskCovering.N24.Lower.B16.OriginalBoundaryPrices

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CapRows
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N24.Lower.B16.FanCount DiskCovering.N24.Lower.B16.CapBudget DiskCovering.N24.Lower.B16.CapBoundary DiskCovering.N24.Lower.B16.CentralStarBudget DiskCovering.N24.Lower.B16.OriginalFacePrice Minimality.B13OwnerArea
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D) (hb : D.B=16)

/-- The intercept is the full charge for this sector, including all its original boundary gaps. -/
def intercept (m : ℕ) : ℝ := if m=1 then -239/200 else if m=2 then -203/100 else -21/10

private theorem split_price {m : ℕ} (hm : 1≤m) : intercept m=(-239/200)*(m:ℝ)+gain m := by
  rcases eq_or_lt_of_le hm with e|l
  · subst m;norm_num [intercept,gain]
  · by_cases two : m=2
    · subst m;norm_num [intercept,gain]
    · simp only [intercept,gain,ite_eq_right (show m≠1 by omega),ite_eq_right two,ite_eq_right (show ¬m≤1 by omega)]
      ring

def localCharge (p : Position D C hb) :=
  cross (D.center (D.boundary.owner (owners D C hb p).1)) (D.center (D.boundary.owner (owners D C hb p).2))/2/comparisonRadius^2-charge D C hb p

/-- Summation of the local row bounds uses the actual positive orientation of
every SOO face and the genuine retained polygon, including along a cut ear. -/
theorem assemble (span : Position D C hb→ℕ) (turn : Position D C hb→ℝ)
    (positive : ∀ p,1≤span p) (coverage : ∑ p,span p=16)
    (rotation : ∑ p,turn p=2*Real.pi)
    (rows : ∀ p,intercept (span p)+slope*turn p≤localCharge D C hb p) :
    baseline+total span≤DiskCovering.N24.Lower.B16.CapAngles.net D C := by
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>rows p)
  have L : (∑ p,intercept (span p))=(-239/200:ℝ)*16+total span := by
    have each (p : Position D C hb) := split_price (positive p)
    simp_rw [each]
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    have count : ∑ p,(span p:ℝ)=16 := by exact_mod_cast coverage
    rw [count];rfl
  have actual : ∑ p,localCharge D C hb p=DiskCovering.N24.Lower.B16.CapAngles.net D C := owner_identity D C hb
  rw [Finset.sum_add_distrib,L,←Finset.mul_sum,rotation,actual] at H
  dsimp only [baseline]
  linarith only [H]

def sector (p : Position D C hb) := polar D (owners D C hb p).1 (owners D C hb p).2
def scalar (p : Position D C hb) :=
  let i:=(owners D C hb p).1
  let j:=(owners D C hb p).2
  product D i j*Real.sin (sector D C hb p)/2 -
    max (acute (halfChord D i j) h) (obtuse (halfChord D i j) h)

/-- The inequality is on the two endpoints of the unique, positively directed
owner edge of this actual SOO face. There is no choice of orientation per price. -/
theorem sector_lower (hr : R≤comparisonRadius) (p : Position D C hb) :
    scalar D C hb p≤localCharge D C hb p := by
  let f:=middle D C hb p
  let e:=owners D C hb p
  let q:=C.rim.vertex p.1
  obtain ⟨ne,sh,_⟩:=owners_spec D C hb p
  have fq : q∈f.val := by change q∈(middle D C hb p).val;rw [sh];simp [q]
  have fi : D.boundary.owner e.1∈f.val := by change _∈(middle D C hb p).val;rw [sh];simp [e]
  have fj : D.boundary.owner e.2∈f.val := by change _∈(middle D C hb p).val;rw [sh];simp [e]
  have shell : q∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
    DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem p.1)).1
  have no (i : Fin D.B) : q≠D.boundary.owner i := fun eq=>
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp shell) (eq.symm ▸ D.boundary.owner_boundary i)
  have ang : (0:ℝ)∈Set.Icc 0 ((a D e.1+a D e.2)/2) :=
    ⟨le_rfl,by linarith only [(angle_bounds D hr e.1).1,(angle_bounds D hr e.2).1]⟩
  have dom:=domain D hr e.1 e.2 f fi fj ang
  have X:=reading D hr e.1 e.2 f q fq fi fj (no _) (no _) (D.owner_injective.ne ne) rfl dom
  have H:=X.charged h
  change _≤(cross _ _ /2-DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)/comparisonRadius^2-h*B13.OriginalTriangle.corner f q at H
  rw [sub_div] at H
  change _≤cross _ _/2/comparisonRadius^2 -
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/comparisonRadius^2+h*B13.OriginalTriangle.corner f q)
  dsimp only [scalar,sector]
  linarith only [H]

/-- The minor angle of every retained owner-owner edge is in the range of
the cap-line checker, independently of the orientation or pocket type. -/
theorem sector_abs (hr : R≤comparisonRadius) (p : Position D C hb) :
    |sector D C hb p|≤2/3 := by
  let e:=owners D C hb p
  let f:=middle D C hb p
  obtain ⟨_,sh,_⟩:=owners_spec D C hb p
  have i : D.boundary.owner e.1∈f.val := by rw [show f.val=_ from sh];simp [e]
  have j : D.boundary.owner e.2∈f.val := by rw [show f.val=_ from sh];simp [e]
  have cap:=D.rho_lt.le.trans hr
  have lower (k : Fin D.B) : 1-comparisonRadius≤length (Minimality.B13OwnerArea.p D k) := by
    have H:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary k)
    change 1-D.rho≤length (Minimality.B13OwnerArea.p D k) at H
    linarith only [H,cap]
  have cut:=edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f i) (D.witness_rods f j)
  have upper : length (vsub (Minimality.B13OwnerArea.p D e.1) (Minimality.B13OwnerArea.p D e.2))≤
      2*comparisonRadius := cut.trans (by linarith only [cap])
  have sq:=(sq_le_sq₀ (length_nonneg _) ((length_nonneg _).trans upper)).mpr upper
  rw [length_sq] at sq
  have ang:=B14.M23Ear.chord_angle (lower e.1) (lower e.2) sq
  change |DiskCovering.Geometry.Basic.SignedAngle.value (Minimality.B13OwnerArea.p D e.1) (Minimality.B13OwnerArea.p D e.2)|≤_
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  linarith only [ang,Real.pi_lt_d20]

theorem sector_sum : (∑ p : Position D C hb,sector D C hb p)=2*Real.pi := by
  have h:=owner_turn_one D C hb
  change (∑ p : Position D C hb,sector D C hb p/(2*Real.pi))=1 at h
  rw [←Finset.sum_div] at h
  simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp h

def physicalSpan (p : Position D C hb) : ℕ := (DiskCovering.N24.Lower.B16.OwnerSpans.span D C hb p).toNat

def arcAngle (i : Fin D.B) (k : ℕ) : ℝ :=
  ∑ j∈Finset.range k,gap D (D.boundary.next^[j] i)

/-- The principal signed owner angle of a physical short arc is the sum of
its original gaps, including across the seam. The four-gap ceiling keeps the
entire lift inside one open principal interval. -/
theorem short_arc_angle (hr : R≤comparisonRadius) (i : Fin D.B) {k : ℕ} (hk : k≤4) :
    polar D i (D.boundary.next^[k] i)=arcAngle D i k := by
  let x (j : ℕ):=D.center (DiskCovering.N24.Lower.B16.ShortOwnerPocket.site D i j)
  have norm (j : ℕ) : 0<length (x j) := by
    have lo:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary (D.boundary.next^[j] i))
    change 1-D.rho≤length (x j) at lo
    linarith only [lo,D.rho_half]
  have move (j : ℕ) : DiskCovering.Geometry.Basic.SignedAngle.value (x j) (x (j+1))=gap D (D.boundary.next^[j] i) := by
    simp only [x,DiskCovering.N24.Lower.B16.ShortOwnerPocket.site,Function.iterate_succ_apply',gap,Minimality.B13OwnerArea.p]
  let axis : Point:=(1,0)
  have length_axis : length axis=1 := by norm_num [axis,length,sqNorm]
  let T:=DiskCovering.Geometry.Basic.SignedAngle.value axis (x 0)
  have initial : x 0=DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (x 0)) T := by
    have rep : axis=DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length axis) 0 := by
      rw [length_axis]
      simp [axis,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]
    simpa only [zero_add,T] using DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q:=x 0) (by rw [length_axis];norm_num) rep
  have lift (j : ℕ) : x j=DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (x j)) (T+arcAngle D i j) := by
    induction j with
    | zero => simpa [arcAngle] using initial
    | succ j ih =>
      have H:=DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q:=x (j+1)) (norm j) ih
      rw [move] at H
      simpa only [arcAngle,Finset.sum_range_succ,add_assoc] using H
  have low : 0≤arcAngle D i k :=
    Finset.sum_nonneg (fun j _=>positive_gap D (D.rho_lt.le.trans hr) _)
  have high : arcAngle D i k ≤ 4*(62/125:ℝ) := by
    have H:=Finset.sum_le_sum (s:=Finset.range k)
      (f:=fun j=>gap D (D.boundary.next^[j] i)) (g:=fun _=>(62/125:ℝ)) (by
        intro j _
        let t:=D.boundary.next^[j] i
        change gap D t≤_
        linarith only [gap_bound D t,(angle_bounds D hr t).2,(angle_bounds D hr (D.boundary.next t)).2])
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by norm_num))
  have H:=DiskCovering.Geometry.Basic.SignedAngle.value_of_polar_lifts (norm 0) (norm k) initial (lift k)
    (show T+arcAngle D i k-T∈Set.Ioo (-Real.pi) Real.pi from
      ⟨by linarith only [low,Real.pi_pos],by linarith only [high,Real.pi_gt_three]⟩)
  simpa only [add_sub_cancel_left, polar, x, DiskCovering.N24.Lower.B16.ShortOwnerPocket.site,
    Minimality.B13OwnerArea.p, Function.iterate_zero_apply] using H

theorem sector_arc (hr : R≤comparisonRadius) (p : Position D C hb) :
    sector D C hb p=arcAngle D (owners D C hb p).1 (physicalSpan D C hb p) := by
  let e:=owners D C hb p
  have pos:=DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr p
  have length:=DiskCovering.N24.Lower.B16.OwnerSpans.abs_span D C hb hr p
  have small : physicalSpan D C hb p≤4 := by
    dsimp only [physicalSpan];rw [abs_le] at length;omega
  have ep:=D.owner_injective (DiskCovering.N24.Lower.B16.OwnerSpans.endpoint D C hb p pos)
  change D.boundary.next^[physicalSpan D C hb p] e.1=e.2 at ep
  exact (congrArg (polar D e.1) ep.symm).trans (short_arc_angle D hr e.1 small)

theorem sector_range (hr : R≤comparisonRadius) (p : Position D C hb) :
    sector D C hb p∈Set.Icc (0:ℝ) (2/3) := by
  refine ⟨?_,(le_abs_self _).trans (sector_abs D C hb hr p)⟩
  rw [sector_arc D C hb hr p]
  exact Finset.sum_nonneg (fun j _=>positive_gap D (D.rho_lt.le.trans hr) _)

def halfFootprint (m : ℕ) (δ : ℝ) : ℝ :=
  if m=1 then δ/2 else if m=2 then max 0 (δ/2-31/125) else 0

/-- The one-, two- and long-step cap rows each use the appropriate original
endpoint footprint on the actual SOO triangle selected by the oriented fan. -/
theorem physical_domain (hr : R≤comparisonRadius) (p : Position D C hb) :
    let e:=owners D C hb p
    let δ:=sector D C hb p
    Domain (product D e.1 e.2) (spread D e.1 e.2) (distance D e.1 e.2)
      δ (halfFootprint (physicalSpan D C hb p) δ) := by
  let e:=owners D C hb p
  let f:=middle D C hb p
  let m:=physicalSpan D C hb p
  let δ:=sector D C hb p
  obtain ⟨_,sh,_⟩:=owners_spec D C hb p
  have fi : D.boundary.owner e.1∈f.val := by rw [show f.val=_ from sh];simp [e]
  have fj : D.boundary.owner e.2∈f.val := by rw [show f.val=_ from sh];simp [e]
  apply domain D hr e.1 e.2 f fi fj
  have arc := sector_arc D C hb hr p
  change δ=arcAngle D e.1 m at arc
  have ep:=D.owner_injective (DiskCovering.N24.Lower.B16.OwnerSpans.endpoint D C hb p (DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr p))
  change D.boundary.next^[m] e.1=e.2 at ep
  have nn : 0≤δ := (sector_range D C hb hr p).1
  have hi := angle_bounds D hr e.1
  have hj := angle_bounds D hr e.2
  change halfFootprint m δ∈Set.Icc (0:ℝ) ((a D e.1+a D e.2)/2)
  by_cases one : m=1
  · rw [one] at ep arc
    simp only [arcAngle,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      Function.iterate_zero_apply] at arc
    change D.boundary.next e.1=e.2 at ep
    have g:=gap_bound D e.1
    rw [ep] at g
    rw [halfFootprint,ite_eq_left one]
    exact ⟨by linarith only [nn],by linarith only [arc,g]⟩
  · by_cases two : m=2
    · rw [two] at ep arc
      simp only [arcAngle,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
        Function.iterate_zero_apply,Function.iterate_one] at arc
      change D.boundary.next (D.boundary.next e.1)=e.2 at ep
      have g:=gap_bound D e.1
      have g':=gap_bound D (D.boundary.next e.1)
      rw [ep] at g'
      rw [halfFootprint,ite_eq_right one,ite_eq_left two]
      exact ⟨le_max_left _ _,max_le (by linarith only [hi.1,hj.1])
        (by linarith only [arc,g,g',(angle_bounds D hr (D.boundary.next e.1)).2])⟩
    · rw [halfFootprint,ite_eq_right one,ite_eq_right two]
      exact ⟨le_rfl,by linarith only [hi.1,hj.1]⟩

/-- The three numerical cap cuts have one scalar input domain. The integer
argument records the ordinary, two-step, or longer physical arc. -/
def FullCapLines : Prop :=
  ∀ (m : ℕ) (δ P v z w : ℝ),m∈Set.Icc 1 4 → δ∈Set.Icc (0:ℝ) (2/3) →
    Domain P v z δ (halfFootprint m δ) → w∈Set.Icc (0:ℝ) 1 → 4*w^2=z →
    intercept m+slope*δ≤P*Real.sin δ/2-max (acute w h) (obtuse w h)

/-- Ordinary cap price at the uniform angular tariff. Both ear formulas
are obtained independently from their checked closed interval covers. -/
def OrdinaryCapLine : Prop :=
  ∀ (δ P v z w : ℝ),δ∈Set.Icc (0:ℝ) (2/3) →
    Domain P v z δ (δ/2) → w∈Set.Icc (0:ℝ) 1 → 4*w^2=z →
    -239/200+slope*δ≤P*Real.sin δ/2-max (acute w h) (obtuse w h)

theorem full_of_ordinary (ordinary : OrdinaryCapLine) : FullCapLines := by
  intro m δ P v z w mm range dom hw square
  by_cases one : m=1
  · simpa [intercept,one] using ordinary δ P v z w range (by simpa [halfFootprint,one] using dom) hw square
  by_cases two : m=2
  · have H:=DiskCovering.N24.Lower.B16.CapIntervals.tree_sound DiskCovering.N24.Lower.B16.CapIntervals.refs_valid DiskCovering.N24.Lower.B16.CapIntervals.checked_caps.1 (by simpa using range)
      (show Domain P v z δ (DiskCovering.N24.Lower.B16.CapIntervals.foot .ear δ) by simpa [DiskCovering.N24.Lower.B16.CapIntervals.foot,halfFootprint,two] using dom) hw square
    simpa [intercept,two,DiskCovering.N24.Lower.B16.CapBudget.slope,DiskCovering.N24.Lower.B16.CapBudget.h] using H
  · have H:=DiskCovering.N24.Lower.B16.CapIntervals.tree_sound DiskCovering.N24.Lower.B16.CapIntervals.refs_valid DiskCovering.N24.Lower.B16.CapIntervals.checked_caps.2 (by simpa using range)
      (show Domain P v z δ (DiskCovering.N24.Lower.B16.CapIntervals.foot .long δ) by simpa [DiskCovering.N24.Lower.B16.CapIntervals.foot,halfFootprint,one,two] using dom) hw square
    simpa [intercept,one,two,DiskCovering.N24.Lower.B16.CapBudget.slope,DiskCovering.N24.Lower.B16.CapBudget.h] using H

theorem full_cap_lines : FullCapLines := by
  apply full_of_ordinary
  intro δ P v z w range dom hw square
  have valid : [DiskCovering.N24.Lower.B16.CapIntervals.uniformRef].all CapIntervals.Ref.valid=true := by simp [DiskCovering.N24.Lower.B16.CapIntervals.checked_uniform.1]
  have H:=DiskCovering.N24.Lower.B16.CapIntervals.tree_sound valid DiskCovering.N24.Lower.B16.CapIntervals.checked_uniform.2
    (by simpa using range) (show Domain P v z δ (DiskCovering.N24.Lower.B16.CapIntervals.foot .ordinary δ) from dom) hw square
  simpa [DiskCovering.N24.Lower.B16.CapBudget.slope,DiskCovering.N24.Lower.B16.CapBudget.h] using H

theorem rows_of_full_lines (hr : R≤comparisonRadius) (lines : FullCapLines) (p : Position D C hb) :
    intercept (physicalSpan D C hb p)+slope*sector D C hb p≤scalar D C hb p := by
  let e:=owners D C hb p
  let w:=halfChord D e.1 e.2
  have lo:=DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr p
  have hi:=DiskCovering.N24.Lower.B16.OwnerSpans.abs_span D C hb hr p
  rw [abs_le] at hi
  have range : physicalSpan D C hb p∈Set.Icc 1 4 := by
    change 1≤(DiskCovering.N24.Lower.B16.OwnerSpans.span D C hb p).toNat ∧ (DiskCovering.N24.Lower.B16.OwnerSpans.span D C hb p).toNat≤4
    omega
  have u : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have ws : 4*w^2=distance D e.1 e.2 := by
    dsimp only [w,halfChord,distance]
    have q0 : 0 ≤ sqDist (Minimality.B13OwnerArea.p D e.1) (Minimality.B13OwnerArea.p D e.2) := by
      unfold sqDist
      positivity
    rw [div_pow, Real.sq_sqrt q0]
    field_simp [u.ne']
    ring
  have dom:=physical_domain D C hb hr p
  have w0 : 0≤w := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have w1 : w≤1 := (sq_le_sq₀ w0 zero_le_one).mp (by linarith only [ws,dom.chord_bounds.2])
  exact lines _ _ _ _ _ w range (sector_range D C hb hr p) dom ⟨w0,w1⟩ ws

theorem physicalReading (hr : R≤comparisonRadius) (p : Position D C hb) :
    let e:=owners D C hb p
    let δ:=sector D C hb p
    Reading D e.1 e.2 (middle D C hb p) (C.rim.vertex p.1) δ (halfFootprint (physicalSpan D C hb p) δ) := by
  let e:=owners D C hb p
  let f:=middle D C hb p
  let s:=C.rim.vertex p.1
  obtain ⟨ne,sh,_⟩:=owners_spec D C hb p
  have fq : s∈f.val := by rw [show f.val=_ from sh];simp [s]
  have fi : D.boundary.owner e.1∈f.val := by rw [show f.val=_ from sh];simp [e]
  have fj : D.boundary.owner e.2∈f.val := by rw [show f.val=_ from sh];simp [e]
  have shell : s∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
    DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem p.1)).1
  have no (k : Fin D.B) : s≠D.boundary.owner k := fun eq=>
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp shell) (eq.symm ▸ D.boundary.owner_boundary k)
  exact reading D hr e.1 e.2 f s fq fi fj (no _) (no _) (D.owner_injective.ne ne) rfl (physical_domain D C hb hr p)

/-- Every lookup at a two-step sector pays the actual SOO face and the
actual shell corner in the same retained graph. -/
def EarPrices : Prop := ∀ (p : Position D C hb),physicalSpan D C hb p=2 →
  ∀ (i : Fin 6) (j : Fin 11),
    (DiskCovering.N24.Lower.B16.CapIntervals.earIntercept i j:ℝ)+(DiskCovering.N24.Lower.B16.CapIntervals.rate i:ℝ)*sector D C hb p≤
      (cross (Minimality.B13OwnerArea.p D (owners D C hb p).1) (Minimality.B13OwnerArea.p D (owners D C hb p).2)/2-
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (middle D C hb p))/comparisonRadius^2-
        (DiskCovering.N24.Lower.B16.CapIntervals.price j:ℝ)*B13.OriginalTriangle.corner (middle D C hb p) (C.rim.vertex p.1)

theorem ear_prices (hr : R≤comparisonRadius) : EarPrices D C hb := by
  intro p two i j
  have X:=physicalReading D C hb hr p
  have dom:=X.feasible
  rw [two] at dom
  apply le_trans _ (X.charged _)
  exact DiskCovering.N24.Lower.B16.CapIntervals.ear_line i j (sector_range D C hb hr p) (by simpa [halfFootprint] using dom)
    (DiskCovering.N24.Lower.B16.ChordSupport.halfChord_range X) (by linarith only [X.halfChord_sq])

def OrdinaryPrices : Prop := ∀ (p : Position D C hb),physicalSpan D C hb p=1 →
  ∀ (i : Fin 6) (j : Fin 11),
    let e:=owners D C hb p
    (DiskCovering.N24.Lower.B16.CapIntervals.ordinaryIntercept i j:ℝ)+(DiskCovering.N24.Lower.B16.CapIntervals.rate i:ℝ)*sector D C hb p≤
      (cross (Minimality.B13OwnerArea.p D e.1) (Minimality.B13OwnerArea.p D e.2)/2-
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (middle D C hb p))/comparisonRadius^2-
        (DiskCovering.N24.Lower.B16.CapIntervals.price j:ℝ)*B13.OriginalTriangle.corner (middle D C hb p) (C.rim.vertex p.1)

theorem ordinary_prices (hr : R≤comparisonRadius) : OrdinaryPrices D C hb := by
  intro p one i j
  have X:=physicalReading D C hb hr p
  have dom:=X.feasible
  rw [one] at dom
  apply le_trans _ (X.charged _)
  exact DiskCovering.N24.Lower.B16.CapIntervals.ordinary_line i j (sector_range D C hb hr p) (by simpa [halfFootprint] using dom)
    (DiskCovering.N24.Lower.B16.ChordSupport.halfChord_range X) (by linarith only [X.halfChord_sq])

theorem physicalSpan_sum (hr : R≤comparisonRadius) :
    (∑ p,physicalSpan D C hb p)=16 := by
  have cast (p : Position D C hb) : (physicalSpan D C hb p:ℤ)=DiskCovering.N24.Lower.B16.OwnerSpans.span D C hb p :=
    Int.toNat_of_nonneg (DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr p).le
  have H:=DiskCovering.N24.Lower.B16.OwnerSpans.span_sum D C hb hr
  simp_rw [←cast] at H
  exact_mod_cast H

def Implication :=
    (∀ p,intercept (physicalSpan D C hb p)+slope*sector D C hb p≤scalar D C hb p) →
    (∀ p,physicalSpan D C hb p≤2) ∧ (ears (physicalSpan D C hb)).card≤2 ∧ degree D C≠4 ∧
        (degree D C=5 → (ears (physicalSpan D C hb)).card≤1)

theorem actual (hr : R≤comparisonRadius) : Implication D C hb := by
  intro rows
  have posN (p : Position D C hb) : 1≤physicalSpan D C hb p := by
    have hp:=DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr p
    dsimp only [physicalSpan];omega
  exact DiskCovering.N24.Lower.B16.CapAngles.cap_sizes D C (D.rho_lt.le.trans hr) (physicalSpan D C hb)
    (assemble D C hb (physicalSpan D C hb) (sector D C hb) posN (physicalSpan_sum D C hb hr)
      (sector_sum D C hb) (fun p=>(rows p).trans (sector_lower D C hb hr p)))

end
end DiskCovering.N24.Lower.B16.CapRows
