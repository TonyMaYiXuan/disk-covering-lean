module

public import DiskCovering.N23.Lower.Candidate.RootResponse
public import DiskCovering.N23.Lower.Candidate.PenaltyInput
public import DiskCovering.N23.Lower.Candidate.Continuous
public import DiskCovering.Exact.Interval.UnitTurnCosineBounds
meta import DiskCovering.N23.Lower.Candidate.RootResponse
meta import DiskCovering.N23.Lower.Candidate.PenaltyInput
meta import DiskCovering.N23.Lower.Candidate.Continuous
meta import DiskCovering.Exact.Interval.UnitTurnCosineBounds

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Every physical fifteen-gap vector satisfies all 99 penalty conditions.
Each row uses four analytic support directions and whole cosine intervals.
The competitor's free points and angles may be asymmetric.
-/
namespace DiskCovering.N23.Lower.Candidate.PhysicalPenalty
open Root (candidateAngleCap radius_pos)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open scoped BigOperators
open Exact.Interval Energy.Graph.IntervalMatrixPositive DiskCovering.N23.Lower.Candidate.Network Energy.Harmonic.HarmonicFourier
noncomputable section

/-- Signed intervals stay inside one turn in either direction.  Crossing
zero is split analytically, with cosine's exact maximum one. -/
def cosineRange (lo hi : ℚ) : Bounds :=
  if 0 ≤ lo then Exact.Interval.UnitTurnCosine.bounds lo hi
  else if hi ≤ 0 then Exact.Interval.UnitTurnCosine.bounds (-hi) (-lo)
  else ⟨min (Exact.Interval.UnitTurnCosine.bounds 0 (-lo)).lo (Exact.Interval.UnitTurnCosine.bounds 0 hi).lo,1⟩

theorem cosineRange_contains (lo hi : ℚ) (hlo : -1 ≤ lo) (hh : hi ≤ 1)
    (horder : lo ≤ hi) (x : ℝ) (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    Contains (cosineRange lo hi) (Real.cos (2*Real.pi*x)) := by
  unfold cosineRange
  split_ifs with h0 h1
  · exact Exact.Interval.UnitTurnCosine.bounds_sound lo hi h0 horder hh x hx
  · have hn := Exact.Interval.UnitTurnCosine.bounds_sound (-hi) (-lo) (by linarith) (by linarith)
      (by linarith) (-x) (by push_cast; constructor <;> linarith [hx.1,hx.2])
    simpa only [mul_neg,Real.cos_neg] using hn
  · have hlR : (-1 : ℝ) ≤ lo := by exact_mod_cast hlo
    have hhR : (hi : ℝ) ≤ 1 := by exact_mod_cast hh
    constructor
    · by_cases hx0 : x ≤ 0
      · have hn := Exact.Interval.UnitTurnCosine.bounds_sound 0 (-lo) (by norm_num) (by linarith)
          (by linarith) (-x) (by push_cast; constructor <;> linarith [hx.1])
        have hb : ((min (Exact.Interval.UnitTurnCosine.bounds 0 (-lo)).lo
            (Exact.Interval.UnitTurnCosine.bounds 0 hi).lo : ℚ) : ℝ) ≤
            ((Exact.Interval.UnitTurnCosine.bounds 0 (-lo)).lo : ℝ) := by exact_mod_cast min_le_left _ _
        exact hb.trans (by simpa only [mul_neg,Real.cos_neg] using hn.1)
      · have hp := Exact.Interval.UnitTurnCosine.bounds_sound 0 hi (by norm_num) (by linarith)
          hh x (by norm_num; constructor <;> linarith [hx.2])
        have hb : ((min (Exact.Interval.UnitTurnCosine.bounds 0 (-lo)).lo
            (Exact.Interval.UnitTurnCosine.bounds 0 hi).lo : ℚ) : ℝ) ≤
            ((Exact.Interval.UnitTurnCosine.bounds 0 hi).lo : ℝ) := by exact_mod_cast min_le_right _ _
        exact hb.trans hp.1
    · change Real.cos (2*Real.pi*x) ≤ (1 : ℚ)
      norm_num
      exact Real.cos_le_one _

def distance (a b : Anchor) : Fin 15 := ⟨(b.val+15-a.val)%15,Nat.mod_lt _ (by decide)⟩
def lowerTurn (k : Fin 15) : ℚ := max 0 (1-(15-k.val)*candidateAngleCap)
def upperTurn (k : Fin 15) : ℚ := min 1 (k.val*candidateAngleCap)
def offset (rotation : Fin 16) (d : Fin 4) : ℚ := (rotation.val : ℚ)/64+(d.val : ℚ)/4
def cosineBox (k : Fin 15) (rotation : Fin 16) (d : Fin 4) : Bounds :=
  let row := (DiskCovering.N23.Lower.Candidate.PenaltyInput.cosineRows[64*k.val+4*rotation.val+d.val]?).getD (0,0)
  ⟨(row.1 : ℚ)/DiskCovering.N23.Lower.Candidate.PenaltyInput.cosineScale,(row.2 : ℚ)/DiskCovering.N23.Lower.Candidate.PenaltyInput.cosineScale⟩

def cosineCheck : Bool := decide (∀ k : Fin 15, ∀ r : Fin 16, ∀ d : Fin 4,
  -1 ≤ lowerTurn k-offset r d ∧ upperTurn k-offset r d ≤ 1 ∧
  lowerTurn k ≤ upperTurn k ∧
  CheckSubset (cosineRange (lowerTurn k-offset r d) (upperTurn k-offset r d)) (cosineBox k r d))

theorem cosine_checked : cosineCheck = true := by native_decide

theorem cosineBox_contains (k : Fin 15) (r : Fin 16) (d : Fin 4)
    (x : ℝ) (hx : (lowerTurn k : ℝ) ≤ x ∧ x ≤ (upperTurn k : ℝ)) :
    Contains (cosineBox k r d) (Real.cos (2*Real.pi*(x-(offset r d : ℝ)))) := by
  obtain ⟨hlo,hhi,horder,hsub⟩ := of_decide_eq_true cosine_checked k r d
  apply subset hsub
  apply cosineRange_contains _ _ hlo hhi (by linarith)
  push_cast
  constructor <;> linarith [hx.1,hx.2]

def inArc (a b i : Anchor) : Prop :=
  if a ≤ b then a ≤ i ∧ i < b else a ≤ i ∨ i < b
instance (a b i : Anchor) : Decidable (inArc a b i) := by unfold inArc; infer_instance
def arc (g : Anchor → ℝ) (a b : Anchor) : ℝ := ∑ i, if inArc a b i then g i else 0

theorem arc_counts (a b : Anchor) :
    (∑ i : Anchor, if inArc a b i then (1 : ℕ) else 0) = (distance a b).val ∧
    (∑ i : Anchor, if inArc a b i then (0 : ℕ) else 1) = 15-(distance a b).val := by
  have h : ∀ a b : Anchor,
      (∑ i : Anchor, if inArc a b i then (1 : ℕ) else 0) = (distance a b).val ∧
      (∑ i : Anchor, if inArc a b i then (0 : ℕ) else 1) = 15-(distance a b).val := by
    decide +kernel
  exact h a b

theorem arc_bounds (g : Anchor → ℝ) (hg : DiskCovering.N23.Lower.Candidate.Continuous.PhysicalGaps g) (a b : Anchor) :
    (lowerTurn (distance a b) : ℝ) ≤ arc g a b ∧
      arc g a b ≤ (upperTurn (distance a b) : ℝ) := by
  let other := ∑ i : Anchor, if inArc a b i then 0 else g i
  have ha0 : 0 ≤ arc g a b := Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hg.1 i]
  have ho0 : 0 ≤ other := Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hg.1 i]
  have hsum : arc g a b+other = 1 := by
    rw [arc,← Finset.sum_add_distrib]
    convert hg.2.2 using 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  have ha : arc g a b ≤ ((distance a b).val : ℝ)*(candidateAngleCap : ℝ) := by
    calc
      _ ≤ ∑ i : Anchor, if inArc a b i then (candidateAngleCap : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> simp [hg.2.1 i]
      _ = _ := by
        have hc := congrArg (fun n : ℕ => (n : ℝ)) (arc_counts a b).1
        push_cast at hc
        rw [show (∑ i : Anchor, if inArc a b i then (candidateAngleCap : ℝ) else 0) =
          (∑ i : Anchor, if inArc a b i then (1 : ℝ) else 0)*(candidateAngleCap : ℝ) by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring,hc]
  have ho : other ≤ (15-(distance a b).val : ℕ)*(candidateAngleCap : ℝ) := by
    calc
      _ ≤ ∑ i : Anchor, if inArc a b i then 0 else (candidateAngleCap : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> simp [hg.2.1 i]
      _ = _ := by
        have hc := congrArg (fun n : ℕ => (n : ℝ)) (arc_counts a b).2
        push_cast at hc
        rw [show (∑ i : Anchor, if inArc a b i then 0 else (candidateAngleCap : ℝ)) =
          (∑ i : Anchor, if inArc a b i then (0 : ℝ) else 1)*(candidateAngleCap : ℝ) by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring,hc]
  have hdist : (distance a b).val ≤ 15 := (distance a b).isLt.le
  constructor
  · simp only [lowerTurn,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one,Rat.cast_mul]
    apply max_le ha0
    push_cast [Nat.cast_sub hdist] at ho ⊢
    linarith
  · simp only [upperTurn,Rat.cast_min,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast]
    exact le_min (by linarith) ha

theorem arc_prefix (g : Anchor → ℝ) (hg : ∑ i, g i = 1) (a b : Anchor) :
    (∑ i : Anchor, if i < b then g i else 0)-(∑ i : Anchor, if i < a then g i else 0) =
      arc g a b-(if b < a then 1 else 0) := by
  have hi (i : Anchor) : (if i < b then g i else 0)-(if i < a then g i else 0) =
      (if inArc a b i then g i else 0)-(if b < a then g i else 0) := by
    unfold inArc
    split_ifs <;> simp only [Fin.lt_def,Fin.le_def] at *
    all_goals first | (exfalso; omega) | ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib]
  by_cases h : b < a <;> simp [arc,h,hg]

theorem phase_cosine (g : Anchor → ℝ) (hg : DiskCovering.N23.Lower.Candidate.Continuous.PhysicalGaps g)
    (a b : Anchor) (off : ℝ) :
    Real.cos (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g) b-
      (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g) a+2*Real.pi*off)) =
        Real.cos (2*Real.pi*(arc g a b-off)) := by
  rw [DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps_angle,DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps_angle]
  have hp := arc_prefix g hg.2.2 a b
  by_cases h : b < a
  · simp only [h,ite_true] at hp
    rw [show 2*Real.pi*(∑ i : Anchor, if i < b then g i else 0)-
        (2*Real.pi*(∑ i : Anchor, if i < a then g i else 0)+2*Real.pi*off) =
          2*Real.pi*(arc g a b-off)-2*Real.pi by
      calc
        _ = 2*Real.pi*((∑ i : Anchor, if i < b then g i else 0)-
          (∑ i : Anchor, if i < a then g i else 0)-off) := by ring
        _ = _ := by rw [hp]; ring,Real.cos_sub]
    simp
  · simp only [h,ite_false,sub_zero] at hp
    congr 1
    calc
      _ = 2*Real.pi*((∑ i : Anchor, if i < b then g i else 0)-
        (∑ i : Anchor, if i < a then g i else 0)-off) := by ring
      _ = _ := by rw [hp]

def approximateDifferenceQ (e : Rod) (j : Anchor) : ℚ :=
  (DiskCovering.N23.Lower.Candidate.Modal.differenceNumerator e j : ℚ)/DiskCovering.N23.Lower.Candidate.Input.denominator
def differenceBox (e : Rod) (j : Anchor) : Bounds :=
  ⟨approximateDifferenceQ e j-2*DiskCovering.N23.Lower.Candidate.RootResponse.error,
    approximateDifferenceQ e j+2*DiskCovering.N23.Lower.Candidate.RootResponse.error⟩

theorem approximateFull_binding (v : Fin (15+46)) (j : Anchor) :
    DiskCovering.N23.Lower.Candidate.RootResponse.approximateFull v j =
      (DiskCovering.N23.Lower.Candidate.Modal.approximateNodeNumerator (toOriginal v) j : ℝ)/(DiskCovering.N23.Lower.Candidate.Input.denominator : ℝ) := by
  refine Fin.addCases ?_ ?_ v
  · intro i
    by_cases hij : i = j
    · subst j
      simp [DiskCovering.N23.Lower.Candidate.RootResponse.approximateFull,Energy.Harmonic.DirichletResponse.fullResponse,
        toOriginal,DiskCovering.N23.Lower.Candidate.Modal.approximateNodeNumerator,DiskCovering.N23.Lower.Candidate.Input.denominator]
    · have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [DiskCovering.N23.Lower.Candidate.RootResponse.approximateFull,Energy.Harmonic.DirichletResponse.fullResponse,
        toOriginal,DiskCovering.N23.Lower.Candidate.Modal.approximateNodeNumerator,DiskCovering.N23.Lower.Candidate.Input.denominator,hij,hn]
  · intro i
    simp [DiskCovering.N23.Lower.Candidate.RootResponse.approximateFull,Energy.Harmonic.DirichletResponse.fullResponse,
      DiskCovering.N23.Lower.Candidate.RootResponse.Hbar,DiskCovering.N23.Lower.Candidate.RootResponse.approximateResponse,toOriginal,
      DiskCovering.N23.Lower.Candidate.Modal.approximateNodeNumerator,i.isLt]

theorem approximateDifference_binding (e : Rod) (j : Anchor) :
    DiskCovering.N23.Lower.Candidate.RootResponse.approximateDifference e j = (approximateDifferenceQ e j : ℝ) := by
  unfold DiskCovering.N23.Lower.Candidate.RootResponse.approximateDifference Energy.Harmonic.HarmonicFourier.difference
  rw [approximateFull_binding,approximateFull_binding]
  have he := original_edge e
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only at h1 h2
  rw [h1,h2]
  simp [approximateDifferenceQ,DiskCovering.N23.Lower.Candidate.Modal.differenceNumerator,rawEdge,sub_div]

theorem differenceBox_contains (e : Rod) (j : Anchor) :
    Contains (differenceBox e j) (DiskCovering.N23.Lower.Candidate.RootResponse.difference e j) := by
  have h := DiskCovering.N23.Lower.Candidate.RootResponse.difference_entry_error e j
  rw [approximateDifference_binding] at h
  have hh := abs_le.mp h
  constructor <;> simp only [differenceBox,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] <;>
    linarith

def reference (e : Rod) : Anchor := (DiskCovering.N23.Lower.Candidate.Input.supportReferences[e.val]!).1
def rotation (e : Rod) : Fin 16 := (DiskCovering.N23.Lower.Candidate.Input.supportReferences[e.val]!).2
def supportBox (e : Rod) (d : Fin 4) : Bounds :=
  sumBounds fun j => mulBounds (differenceBox e j)
    (cosineBox (distance (reference e) j) (rotation e) d)
def xBound (e : Rod) : ℚ := max 0 (max (supportBox e 0).hi (supportBox e 2).hi)
def yBound (e : Rod) : ℚ := max 0 (max (supportBox e 1).hi (supportBox e 3).hi)

def penaltyCheck : Bool := decide (∀ e : Rod,
  0 ≤ DiskCovering.N23.Lower.Candidate.PenaltyInput.lengthBound e ∧
  xBound e^2+yBound e^2 ≤ DiskCovering.N23.Lower.Candidate.PenaltyInput.lengthBound e^2 ∧
  DiskCovering.N23.Lower.Candidate.Input.penalty e*(DiskCovering.N23.Lower.Candidate.PenaltyInput.lengthBound e+DiskCovering.N23.Lower.Candidate.RootResponse.radiusBox.hi)^2 ≤
    DiskCovering.N23.Lower.Candidate.RootResponse.squaredRadiusBox.lo)

theorem penalty_checked : penaltyCheck = true := by native_decide

def projection (p : Point) (a : ℝ) : ℝ := Real.cos a*p.1+Real.sin a*p.2

theorem projection_point (D θ : Anchor → ℝ) (a : ℝ) :
    projection (point D θ) a = ∑ j, D j*Real.cos (θ j-a) := by
  simp only [projection,point,Real.cos_sub,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem support_bound (g : Anchor → ℝ) (hg : DiskCovering.N23.Lower.Candidate.Continuous.PhysicalGaps g) (e : Rod) (d : Fin 4) :
    projection (point (DiskCovering.N23.Lower.Candidate.RootResponse.difference e) (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g)))
      (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g) (reference e)+
        2*Real.pi*(offset (rotation e) d : ℝ)) ≤ ((supportBox e d).hi : ℝ) := by
  rw [projection_point]
  simp_rw [phase_cosine g hg]
  exact (sumBounds_contains fun j => mulBounds_contains (differenceBox_contains e j)
    (cosineBox_contains _ _ _ (arc g (reference e) j) (arc_bounds g hg _ _))).2

theorem projection_opposite (p : Point) (a : ℝ) : projection p (a+Real.pi) = -projection p a := by
  simp [projection,Real.cos_add,Real.sin_add]
  ring

theorem projection_quarter_norm (p : Point) (a : ℝ) :
    projection p a^2+projection p (a+Real.pi/2)^2 = sqNorm p := by
  have h := Real.cos_sq_add_sin_sq a
  calc
    _ = (Real.cos a^2+Real.sin a^2)*sqNorm p := by
      simp only [projection,Real.cos_add,Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two,
        mul_zero,mul_one,zero_sub,zero_add,sqNorm]
      ring
    _ = _ := by rw [h,one_mul]

theorem four_support_norm (p : Point) (a : ℝ) (B : Fin 4 → ℝ)
    (h : ∀ d : Fin 4, projection p (a+(d.val : ℝ)*Real.pi/2) ≤ B d) :
    sqNorm p ≤ (max 0 (max (B 0) (B 2)))^2+(max 0 (max (B 1) (B 3)))^2 := by
  let X := max 0 (max (B 0) (B 2))
  let Y := max 0 (max (B 1) (B 3))
  have hX0 : 0 ≤ X := le_max_left _ _
  have hY0 : 0 ≤ Y := le_max_left _ _
  have h0 : projection p a ≤ X := by
    have hh : projection p (a+((0 : Fin 4).val : ℝ)*Real.pi/2) ≤ X :=
      (h 0).trans ((le_max_left (B 0) (B 2)).trans (le_max_right 0 _))
    rwa [Fin.val_zero,Nat.cast_zero,zero_mul,zero_div,add_zero] at hh
  have h2 : -projection p a ≤ X := by
    have hh : projection p (a+((2 : Fin 4).val : ℝ)*Real.pi/2) ≤ X :=
      (h 2).trans ((le_max_right (B 0) (B 2)).trans (le_max_right 0 _))
    change projection p (a+2*Real.pi/2) ≤ X at hh
    rwa [show a+2*Real.pi/2=a+Real.pi by ring,projection_opposite] at hh
  have h1 : projection p (a+Real.pi/2) ≤ Y := by
    have hh : projection p (a+((1 : Fin 4).val : ℝ)*Real.pi/2) ≤ Y :=
      (h 1).trans ((le_max_left (B 1) (B 3)).trans (le_max_right 0 _))
    rwa [show (1 : Fin 4).val = 1 from rfl,Nat.cast_one,one_mul] at hh
  have h3 : -projection p (a+Real.pi/2) ≤ Y := by
    have hh : projection p (a+((3 : Fin 4).val : ℝ)*Real.pi/2) ≤ Y :=
      (h 3).trans ((le_max_right (B 1) (B 3)).trans (le_max_right 0 _))
    change projection p (a+3*Real.pi/2) ≤ Y at hh
    rw [show a+(3 : ℝ)*Real.pi/2=(a+Real.pi/2)+Real.pi by ring,projection_opposite] at hh
    exact hh
  have hx := mul_nonneg (sub_nonneg.mpr h0) (show 0 ≤ X+projection p a by linarith)
  have hy := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ Y+projection p (a+Real.pi/2) by linarith)
  rw [← projection_quarter_norm p a]
  change _ ≤ X^2+Y^2
  nlinarith

theorem rod_length_bound (g : Anchor → ℝ) (hg : DiskCovering.N23.Lower.Candidate.Continuous.PhysicalGaps g) (e : Rod) :
    length (point (DiskCovering.N23.Lower.Candidate.RootResponse.difference e) (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g))) ≤
      (DiskCovering.N23.Lower.Candidate.PenaltyInput.lengthBound e : ℝ) := by
  let p := point (DiskCovering.N23.Lower.Candidate.RootResponse.difference e) (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g))
  let a := DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g) (reference e)+
    2*Real.pi*((rotation e).val : ℝ)/64
  have hs := four_support_norm p a (fun d => ((supportBox e d).hi : ℝ)) (fun d => by
    have h := support_bound g hg e d
    have hphase : a+(d.val : ℝ)*Real.pi/2 =
        DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g) (reference e)+
          2*Real.pi*(offset (rotation e) d : ℝ) := by
      simp [a,offset]
      ring
    rw [hphase]
    exact h)
  have hgates := of_decide_eq_true penalty_checked e
  have hb : (xBound e : ℝ)^2+(yBound e : ℝ)^2 ≤ (DiskCovering.N23.Lower.Candidate.PenaltyInput.lengthBound e : ℝ)^2 := by
    exact_mod_cast hgates.2.1
  have hX : (max 0 (max ((supportBox e 0).hi : ℝ) ((supportBox e 2).hi : ℝ))) = (xBound e : ℝ) := by
    simp [xBound]
  have hY : (max 0 (max ((supportBox e 1).hi : ℝ) ((supportBox e 3).hi : ℝ))) = (yBound e : ℝ) := by
    simp [yBound]
  rw [hX,hY] at hs
  have hnonneg : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Candidate.PenaltyInput.lengthBound e : ℝ) := by exact_mod_cast hgates.1
  have hnorm := length_sq p
  nlinarith [length_nonneg p]

theorem penalty_bound (g : Anchor → ℝ) (hg : DiskCovering.N23.Lower.Candidate.Continuous.PhysicalGaps g) (e : Rod) :
    (DiskCovering.N23.Lower.Candidate.Network.penalty e : ℝ)*(length (vsub
      (Energy.Harmonic.HarmonicFourier.realization DiskCovering.N23.Lower.Candidate.RootResponse.full (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g)) (edges e).1)
      (Energy.Harmonic.HarmonicFourier.realization DiskCovering.N23.Lower.Candidate.RootResponse.full (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g)) (edges e).2))+
        radius)^2 ≤ radius^2 := by
  rw [realization_difference edges DiskCovering.N23.Lower.Candidate.RootResponse.full (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g)) e]
  change (DiskCovering.N23.Lower.Candidate.Network.penalty e : ℝ)*(length (point (DiskCovering.N23.Lower.Candidate.RootResponse.difference e)
    (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g)))+radius)^2 ≤ radius^2
  have hl := rod_length_bound g hg e
  have hr := DiskCovering.N23.Lower.Candidate.RootResponse.radiusBox_contains.2
  have hc : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Candidate.Network.penalty e : ℝ) := by exact_mod_cast DiskCovering.N23.Lower.Candidate.Network.penalty_nonneg e
  have hs : length (point (DiskCovering.N23.Lower.Candidate.RootResponse.difference e) (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g)))+radius ≤
      (DiskCovering.N23.Lower.Candidate.PenaltyInput.lengthBound e : ℝ)+(DiskCovering.N23.Lower.Candidate.RootResponse.radiusBox.hi : ℝ) := add_le_add hl hr
  have hn : 0 ≤ length (point (DiskCovering.N23.Lower.Candidate.RootResponse.difference e) (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle (DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps g)))+radius :=
    add_nonneg (length_nonneg _) radius_pos.le
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 2) hc
  have hgates : (DiskCovering.N23.Lower.Candidate.Network.penalty e : ℝ)*
      ((DiskCovering.N23.Lower.Candidate.PenaltyInput.lengthBound e : ℝ)+(DiskCovering.N23.Lower.Candidate.RootResponse.radiusBox.hi : ℝ))^2 ≤
        (DiskCovering.N23.Lower.Candidate.RootResponse.squaredRadiusBox.lo : ℝ) := by
    exact_mod_cast (of_decide_eq_true penalty_checked e).2.2
  exact hm.trans (hgates.trans DiskCovering.N23.Lower.Candidate.RootResponse.squaredRadiusBox_contains.1)

end
end DiskCovering.N23.Lower.Candidate.PhysicalPenalty
