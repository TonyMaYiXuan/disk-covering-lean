module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget
public import DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch
meta import DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch
public import DiskCovering.N27.Lower.Residual.PhaseCyclicBounds
meta import DiskCovering.N27.Lower.Residual.PhaseCyclicBounds
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section


/-! Joint ORIGINAL radian path obstructions on a canonical B16 OII word.
Every path uses literal arms of one full auxiliary OII network and the
actual owner anchors. All Farkas multipliers are the positive integer 1.
The cycle gate checks exact coefficient cancellation and a strict negative
rational budget; it assumes no independently supplied angle inequalities. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.CompetitorGeometry
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def faces (word : List ℕ) : List (List ℕ) :=
  (List.finRange word.length).map (fun j =>
    [16+j.val,16+(j.val+1)%word.length,DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.support 16 word j])

def geometry (word : List ℕ) : Geometry := ⟨16,27,faces word⟩

/-- This auxiliary network only witnesses paths. It is full-scope and
does not alter the weights or Required predicate of any original source. -/
def auxiliary (word : List ℕ) : Data :=
  ⟨geometry word,List.replicate (geometry word).rods.length 1,
    (geometry word).rods.length,false⟩

theorem auxiliary_rods_pos (word : List ℕ) : 0 < (auxiliary word).geometry.rods.length := by
  have ha : (((List.range 16).flatMap (fun i =>
      [(Hub.anchor i,i),(Hub.anchor i,(i+1)%16)])) : List (Hub × ℕ)).length = 32 := by
    decide +kernel
  change 0 < (((faces word).zipIdx.flatMap fun fi => fi.1.map fun v =>
    (Hub.face fi.2,v)) ++ ((List.range 16).flatMap fun i =>
      [(Hub.anchor i,i),(Hub.anchor i,(i+1)%16)])).length
  rw [List.length_append,ha]
  omega

def recipe (word : List ℕ) (j : ℕ) : Recipe 27 :=
  if hj : j < word.length then
    .face (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (16+j)) (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (16+(j+1)%word.length))
      (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.support 16 word ⟨j,hj⟩))
  else .point 0

def sourceMap (word : List ℕ) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate (auxiliary word) (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.graph 16 word)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame 0 false) where
  center := DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label
  face := recipe word

/-- Centers are codes 0..26, anchors 27..42 and OII witnesses 43+j.
Invalid rod indices are explicitly rejected by RawRoute.Valid. -/
def node (code : ℕ) : DiskCovering.N27.Lower.Residual.PathDomain.Vertex :=
  if code < 27 then .inr code
  else if code < 43 then .inl (.anchor (code-27)) else .inl (.face (code-43))

structure RawRoute where
  nodes : Array ℕ
  /-- Code 2*rod+reverse, with reverse in {0,1}. -/
  arms : Array ℕ
  deriving Repr

def RawRoute.path (p : RawRoute) (word : List ℕ) : Path (auxiliary word) where
  steps := p.arms.size
  node := fun i => node ((p.nodes[i.val]?).getD 0)
  arm := fun i =>
    let raw := ((p.arms[i.val]?).getD 0)/2
    if h : raw < (auxiliary word).geometry.rods.length then ⟨raw,h⟩
    else ⟨0,auxiliary_rods_pos word⟩
  reversed := fun i => ((p.arms[i.val]?).getD 0)%2 == 1

def RawRoute.Valid (p : RawRoute) (word : List ℕ) : Prop :=
  p.nodes.size = p.arms.size+1 ∧
    (∀ i : Fin p.arms.size, p.arms[i.val]/2 < (auxiliary word).geometry.rods.length) ∧
    (p.path word).check = true

instance (p : RawRoute) (word : List ℕ) : Decidable (p.Valid word) := by
  unfold RawRoute.Valid
  infer_instance

inductive Rule where
  | path (left right : Fin 16) (ell : Fin 4) (route : RawRoute)
  | gap (index : Fin 16)
  | nonnegative (index : Fin 16)
  deriving Repr

def Rule.Valid (word : List ℕ) : Rule → Prop
  | .path left right ell route =>
      route.Valid word ∧
      (route.path word).start = .inl (.anchor left.val) ∧
      (route.path word).finish = .inl (.anchor right.val) ∧
      (route.path word).steps ≤ 2*(ell.val+1) ∧
      0 < SourcePathDomain.Cyclic.steps left right ∧ SourcePathDomain.Cyclic.steps left right ≤ 8 ∧
      (SourcePathDomain.Cyclic.steps left right : ℚ)*radianGapCap < circumferenceLower-radianPathCap ell
  | .gap _ => True
  | .nonnegative _ => True

instance (word : List ℕ) (r : Rule) : Decidable (r.Valid word) := by
  cases r <;> unfold Rule.Valid <;> infer_instance

def circumferenceUpper : ℚ := 6283185308/1000000000

structure Edge where
  source : Fin 16
  target : Fin 16
  upper : ℚ
  deriving Repr

def upperEdge (a b : Fin 16) (cap : ℚ) : Edge :=
  ⟨a,b,cap-(if b.val < a.val then circumferenceLower else 0)⟩

def Rule.edge : Rule → Edge
  | .path left right ell _ => upperEdge left right (radianPathCap ell)
  | .gap i => upperEdge i (SourcePathDomain.Cyclic.next i) radianGapCap
  | .nonnegative i =>
      ⟨SourcePathDomain.Cyclic.next i,i,if (SourcePathDomain.Cyclic.next i).val < i.val then circumferenceUpper else 0⟩

def Valid (word : List ℕ) (rules : List Rule) : Prop :=
  (auxiliary word).check = true ∧
  (sourceMap word).check = true ∧
  (∀ i : Fin rules.length, (rules.get i).Valid word) ∧
  (∀ j : Fin 16,
    (∑ i : Fin rules.length, SourcePathDomain.Cyclic.coefficient (rules.get i).edge.source
      (rules.get i).edge.target j) = 0) ∧
  (∑ i : Fin rules.length, (rules.get i).edge.upper) < 0

instance (word : List ℕ) (rules : List Rule) : Decidable (Valid word rules) := by
  unfold Valid
  infer_instance

def check (word : List ℕ) (rules : List Rule) : Bool := decide (Valid word rules)

theorem circumferenceUpper_checked :
    2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi ≤ circumferenceUpper := by native_decide

noncomputable section

theorem circumference_bounds : (circumferenceLower : ℝ) ≤ 2*Real.pi ∧
    2*Real.pi ≤ (circumferenceUpper : ℝ) := by
  have hlo : (circumferenceLower : ℝ) ≤ 2*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo : ℝ) := by
    exact_mod_cast DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch.scalar_check.2.2.1
  have hhi : 2*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi : ℝ) ≤ (circumferenceUpper : ℝ) := by
    exact_mod_cast circumferenceUpper_checked
  constructor <;> linarith [DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.1,
    DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.2]

theorem radian_gap_cap : 2*Real.pi*(DiskCovering.N27.Lower.Residual.PathDomain.gapCap : ℝ) ≤ (radianGapCap : ℝ) := by
  have hq : (2 : ℝ)*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi : ℝ)*
      (DiskCovering.N27.Lower.Residual.PathDomain.gapCap : ℝ) ≤ (radianGapCap : ℝ) := by
    exact_mod_cast DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch.scalar_check.2.1
  have hp := mul_le_mul_of_nonneg_right DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.2
    (show (0 : ℝ) ≤ DiskCovering.N27.Lower.Residual.PathDomain.gapCap by norm_num [DiskCovering.N27.Lower.Residual.PathDomain.gapCap,DiskCovering.N27.Lower.Residual.PathDomain.scale])
  linarith

def Edge.Holds (e : Edge) (turn : Fin 16 → ℝ) : Prop :=
  2*Real.pi*(turn e.target-turn e.source) ≤ (e.upper : ℝ)

theorem upperEdge_holds (turn : Fin 16 → ℝ) (a b : Fin 16) (cap : ℚ)
    (h : 2*Real.pi*forwardSpan turn a b ≤ (cap : ℝ)) :
    (upperEdge a b cap).Holds turn := by
  have hc := circumference_bounds.1
  unfold Edge.Holds upperEdge
  by_cases hab : b.val < a.val
  · simp only [forwardSpan,wrap,hab,ite_true,Rat.cast_one] at h
    simp only [hab,ite_true,Rat.cast_sub]
    linarith
  · simp only [forwardSpan,wrap,hab,ite_false,Rat.cast_zero,add_zero] at h
    simpa only [hab,ite_false,sub_zero] using h

theorem rule_holds (word : List ℕ) (r : Rule) (hrule : r.Valid word)
    {m : ℕ} (place : Placement m) (centers : Fin m → Point) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hrods : place.Premises (auxiliary word) centers radius)
    (turn : Fin 16 → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin 16, place.anchors i.val = unitPoint (2*Real.pi*turn i)) :
    r.edge.Holds turn := by
  cases r with
  | path left right ell route =>
    rcases hrule with ⟨hroute,hstart,hfinish,hsteps,_,_,hbranch⟩
    exact upperEdge_holds turn left right _
      (DiskCovering.N27.Lower.Residual.RadianPathsPhaseBatch.actual_radian_span_of_route SourcePathDomain.Cyclic.check_sixteen
        left right ell (route.path word) hroute.2.2 hstart hfinish hsteps hbranch
        place centers radius hr hrU hrods turn hturn hanchor)
  | gap i =>
    apply upperEdge_holds turn i (SourcePathDomain.Cyclic.next i) radianGapCap
    exact (mul_le_mul_of_nonneg_left (hturn i).2
      (show 0 ≤ 2*Real.pi by positivity)).trans radian_gap_cap
  | nonnegative i =>
    have hgap := mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (hturn i).1
    have hc := circumference_bounds.2
    change 2*Real.pi*(turn i-turn (SourcePathDomain.Cyclic.next i)) ≤
      ((if (SourcePathDomain.Cyclic.next i).val < i.val then circumferenceUpper else 0 : ℚ) : ℝ)
    by_cases hi : (SourcePathDomain.Cyclic.next i).val < i.val
    · simp only [forwardSpan,wrap,hi,ite_true,Rat.cast_one] at hgap
      simp only [hi,ite_true]
      linarith
    · simp only [forwardSpan,wrap,hi,ite_false,Rat.cast_zero,add_zero] at hgap
      simp only [hi,ite_false,Rat.cast_zero]
      linarith

/-- A closed Farkas cycle uses the SAME angle vector in every row.
All coefficients cancel exactly before the strict rational sum is used. -/
theorem excludes (word : List ℕ) (rules : List Rule) (hc : check word rules = true)
    {m : ℕ} (place : Placement m) (centers : Fin m → Point) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hrods : place.Premises (auxiliary word) centers radius)
    (turn : Fin 16 → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin 16, place.anchors i.val = unitPoint (2*Real.pi*turn i)) : False := by
  have hv : Valid word rules := of_decide_eq_true hc
  have hall (i : Fin rules.length) := rule_holds word (rules.get i) (hv.2.2.1 i)
    place centers radius hr hrU hrods turn hturn hanchor
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hall i)
  change (∑ i : Fin rules.length,2*Real.pi*(turn (rules.get i).edge.target-
    turn (rules.get i).edge.source)) ≤ ∑ i : Fin rules.length,((rules.get i).edge.upper : ℝ) at hs
  have hzero : (∑ i : Fin rules.length, (turn (rules.get i).edge.target-
      turn (rules.get i).edge.source)) = 0 := by
    calc
      _ = ∑ i : Fin rules.length,∑ j : Fin 16,
          (SourcePathDomain.Cyclic.coefficient (rules.get i).edge.source (rules.get i).edge.target j : ℝ)*turn j := by
        apply Finset.sum_congr rfl
        intro i _
        exact (SourcePathDomain.Cyclic.coefficient_action turn _ _).symm
      _ = ∑ j : Fin 16,((∑ i : Fin rules.length,
          SourcePathDomain.Cyclic.coefficient (rules.get i).edge.source (rules.get i).edge.target j : ℚ) : ℝ)*turn j := by
        rw [Finset.sum_comm]
        simp only [Rat.cast_sum,Finset.sum_mul]
      _ = 0 := by simp only [hv.2.2.2.1,Rat.cast_zero,zero_mul,Finset.sum_const_zero]
  rw [← Finset.mul_sum,hzero,mul_zero] at hs
  have hnegative : (∑ i : Fin rules.length,((rules.get i).edge.upper : ℝ)) < 0 := by
    exact_mod_cast hv.2.2.2.2
  linarith

/-- Full actual consumer. The original word frame and every route share
one transformed placement, one anchor family, and one actual face map. -/
theorem actual_excluded (word : List ℕ) (rules : List Rule) (hc : check word rules = true)
    (outer : Fin 16) (reverse : Bool) (actual : Target 16 27)
    (r : DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.graph 16 word) actual outer reverse)
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = 16}
    (I : Realization C hcount actual) : False := by
  have hv : Valid word rules := of_decide_eq_true hc
  let t := r.transport (sourceMap word)
  have ht : t.check = true := by
    apply decide_eq_true
    exact r.transport_valid (Or.inl rfl) (sourceMap word) (of_decide_eq_true hv.2.1)
  let A := t.incidence ht I
  have hframe : (FrameGraphTransport.Relabel.composedFrame outer 0 reverse false).check = true :=
    DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame_checked (Or.inl rfl) _ _
  exact excludes word rules hc A.normalizedPlacement
    (CompetitorGeometry.FramedIncidence.centers C hcount (FrameGraphTransport.Relabel.composedFrame outer 0 reverse false))
    C.coveringRadius C.radius_nonneg C.below_upper.le A.normalizedPremises
    (DiskCovering.N27.Lower.Residual.SourcePhysical.turns (CompetitorGeometry.FramedIncidence.coordinates C hcount
      (FrameGraphTransport.Relabel.composedFrame outer 0 reverse false)))
    (CompetitorGeometry.FramedIncidence.normalizedDomain (C:=C) (hcount:=hcount) hframe)
    (A.normalizedAnchor hframe)

end

structure Row where
  shell : ℕ
  wordIndex : ℕ
  rules : List Rule
  deriving Repr

def Row.word (r : Row) : List ℕ :=
  if h : r.wordIndex < (Classification.SupportWordData.table 16 r.shell).size then
    List.ofFn (Classification.SupportWordCensus.sourceWord 16 r.shell ⟨r.wordIndex,h⟩)
  else []

def Row.Valid (r : Row) : Prop :=
  (r.shell = 9 ∨ r.shell = 10) ∧
    r.wordIndex < (Classification.SupportWordData.table 16 r.shell).size ∧ check r.word r.rules = true

instance (r : Row) : Decidable r.Valid := by unfold Row.Valid; infer_instance
def Row.check (r : Row) : Bool := decide r.Valid

theorem Row.actual_excluded (r : Row) (hc : r.check = true)
    (outer : Fin 16) (reverse : Bool) (actual : Target 16 27)
    (mapping : DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.graph 16 r.word) actual outer reverse)
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = 16}
    (I : Realization C hcount actual) : False :=
  B16WordFarkas.actual_excluded r.word r.rules (of_decide_eq_true hc : r.Valid).2.2
    outer reverse actual mapping I






end DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas
