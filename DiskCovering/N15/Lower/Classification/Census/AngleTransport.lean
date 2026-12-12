module

public import DiskCovering.N15.Lower.Classification.Census.Transport
public import DiskCovering.N15.Lower.Classification.Census.Farkas
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-! Transport the *whole* ordered angle domain together with all points.

A finite coefficient identity checks every cyclic gap.  Its interpretation
holds for arbitrary real source angles.  Reflections act on all points and
are followed by one common rotation, fixing target anchor zero at (1,0).
-/
namespace DiskCovering.N15.Lower.Classification.Census
open Geometry.Basic (sqNorm vsub)

open scoped BigOperators
open Geometry.UnitDiskVoronoi

structure TurnExpr where
  constant : Int
  coefficients : Array Int
  deriving Repr, DecidableEq

def TurnExpr.eval (B : Nat) (e : TurnExpr) (u : Nat → ℝ) : ℝ :=
  (e.constant : ℝ) + ∑ i : Fin B, ((e.coefficients.getD i.val 0 : Int) : ℝ)*u i

def TurnExpr.basis (B k : Nat) : TurnExpr :=
  ⟨0,Array.ofFn (fun i : Fin B => if i.val = k then 1 else 0)⟩

def TurnExpr.add (B : Nat) (a b : TurnExpr) : TurnExpr :=
  ⟨a.constant+b.constant,Array.ofFn (fun i : Fin B =>
    a.coefficients.getD i.val 0+b.coefficients.getD i.val 0)⟩

def TurnExpr.neg (a : TurnExpr) : TurnExpr :=
  ⟨-a.constant,a.coefficients.map Neg.neg⟩

def TurnExpr.sub (B : Nat) (a b : TurnExpr) : TurnExpr :=
  ⟨a.constant-b.constant,Array.ofFn (fun i : Fin B =>
    a.coefficients.getD i.val 0-b.coefficients.getD i.val 0)⟩

def TurnExpr.shift (c : Int) (a : TurnExpr) : TurnExpr :=
  {a with constant := a.constant+c}

def TurnExpr.const (B : Nat) (c : Int) : TurnExpr :=
  ⟨c,Array.replicate B 0⟩

def TurnExpr.sum {n : Nat} (B : Nat) (es : Fin n → TurnExpr) : TurnExpr :=
  ⟨∑ j, (es j).constant, Array.ofFn (fun i : Fin B =>
    ∑ j, (es j).coefficients.getD i.val 0)⟩

theorem TurnExpr.eval_const (B : Nat) (c : Int) (u : Nat → ℝ) :
    (const B c).eval B u = (c : ℝ) := by
  simp [const,eval,Array.getD]

theorem TurnExpr.eval_sum {n : Nat} (B : Nat) (es : Fin n → TurnExpr) (u : Nat → ℝ) :
    (sum B es).eval B u = ∑ j, (es j).eval B u := by
  have hc (i : Fin B) :
      (sum B es).coefficients.getD i.val 0 =
        ∑ j, (es j).coefficients.getD i.val 0 := by
    simp [sum,Array.getD,i.isLt]
  change ((∑ j, (es j).constant : Int) : ℝ) +
      (∑ i : Fin B, (((sum B es).coefficients.getD i.val 0 : Int) : ℝ)*u i) =
      ∑ j, (((es j).constant : ℝ) +
        ∑ i : Fin B, ((es j).coefficients.getD i.val 0 : ℝ)*u i)
  simp_rw [hc, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem TurnExpr.eval_basis (B k : Nat) (hk : k < B) (u : Nat → ℝ) :
    (basis B k).eval B u = u k := by
  let j : Fin B := ⟨k,hk⟩
  have hc (i : Fin B) :
      ((Array.ofFn (fun i : Fin B => if i.val = k then (1 : Int) else 0)).getD
        i.val 0 : ℝ) = if i = j then 1 else 0 := by
    simp [Array.getD,i.isLt,j,Fin.ext_iff]
  simp only [eval,basis,Int.cast_zero,zero_add]
  simp_rw [hc]
  simp [j]

theorem TurnExpr.eval_sub (B : Nat) (a b : TurnExpr) (u : Nat → ℝ) :
    (sub B a b).eval B u = a.eval B u-b.eval B u := by
  simp [eval,sub,Array.getD,Finset.sum_sub_distrib,sub_mul]
  ring

theorem TurnExpr.eval_shift (B : Nat) (a : TurnExpr) (c : Int) (u : Nat → ℝ) :
    (shift c a).eval B u = a.eval B u+(c : ℝ) := by
  simp only [eval,shift,Int.cast_add]
  ring

def cyclicGap (B : Nat) (u : Nat → ℝ) (i : Nat) : ℝ :=
  u ((i+1)%B)-u i + if i+1 = B then 1 else 0

def sourceGapExpr (B i : Nat) : TurnExpr :=
  TurnExpr.shift (if i+1 = B then 1 else 0)
    (TurnExpr.sub B (TurnExpr.basis B ((i+1)%B)) (TurnExpr.basis B i))

theorem sourceGapExpr_eval (B i : Nat) (hi : i < B) (u : Nat → ℝ) :
    (sourceGapExpr B i).eval B u = cyclicGap B u i := by
  have hB : 0 < B := by omega
  simp only [sourceGapExpr,TurnExpr.eval_shift,TurnExpr.eval_sub,
    TurnExpr.eval_basis B i hi u,
    TurnExpr.eval_basis B ((i+1)%B) (Nat.mod_lt _ hB) u,cyclicGap]
  split_ifs <;> norm_num

def angleCarry (t : TransportData) (j : Nat) : Int :=
  if t.reflected then
    if t.backward 0 < t.backward j then 1 else 0
  else if t.backward j < t.backward 0 then 1 else 0

def targetTurnExpr (B : Nat) (t : TransportData) (j : Nat) : TurnExpr :=
  TurnExpr.shift (angleCarry t j)
    (if t.reflected then
      TurnExpr.sub B (TurnExpr.basis B (t.backward 0)) (TurnExpr.basis B (t.backward j))
    else TurnExpr.sub B (TurnExpr.basis B (t.backward j)) (TurnExpr.basis B (t.backward 0)))

def reindexedTurns (B : Nat) (t : TransportData) (u : Nat → ℝ) (j : Nat) : ℝ :=
  (targetTurnExpr B t j).eval B u

def gapSourceIndex (B : Nat) (t : TransportData) (j : Nat) : Nat :=
  if t.reflected then t.backward ((j+1)%B) else t.backward j

def targetGapExpr (B : Nat) (t : TransportData) (j : Nat) : TurnExpr :=
  TurnExpr.shift (if j+1 = B then 1 else 0)
    (TurnExpr.sub B (targetTurnExpr B t ((j+1)%B)) (targetTurnExpr B t j))

def angleTransportCheck (B : Nat) (t : TransportData) : Bool :=
  decide (0 < B) && (List.range B).all (fun j => decide
    (gapSourceIndex B t j < B ∧ targetGapExpr B t j = sourceGapExpr B (gapSourceIndex B t j)))

theorem reindexed_gap (B : Nat) (t : TransportData) (u : Nat → ℝ)
    (hcheck : angleTransportCheck B t = true) (j : Nat) (hj : j < B) :
    gapSourceIndex B t j < B ∧
    cyclicGap B (reindexedTurns B t u) j = cyclicGap B u (gapSourceIndex B t j) := by
  simp only [angleTransportCheck,Bool.and_eq_true_iff] at hcheck
  have hrow := of_decide_eq_true
    ((List.all_eq_true.mp hcheck.2) j (List.mem_range.mpr hj))
  refine ⟨hrow.1, ?_⟩
  have hid := congrArg (fun e : TurnExpr => e.eval B u) hrow.2
  rw [sourceGapExpr_eval B _ hrow.1 u] at hid
  simpa [targetGapExpr,TurnExpr.eval_shift,TurnExpr.eval_sub,
    cyclicGap,reindexedTurns] using hid

theorem reindexed_turn_formula (B : Nat) (t : TransportData) (u : Nat → ℝ)
    (j : Nat) (hzero : t.backward 0 < B) (hj : t.backward j < B) :
    reindexedTurns B t u j =
      (if t.reflected then u (t.backward 0)-u (t.backward j)
       else u (t.backward j)-u (t.backward 0)) + (angleCarry t j : ℝ) := by
  unfold reindexedTurns targetTurnExpr
  rw [TurnExpr.eval_shift]
  cases t.reflected <;> simp [TurnExpr.eval_sub,TurnExpr.eval_basis, hzero,hj]

theorem reindexed_zero (B : Nat) (t : TransportData) (u : Nat → ℝ)
    (hzero : t.backward 0 < B) : reindexedTurns B t u 0 = 0 := by
  rw [reindexed_turn_formula B t u 0 hzero hzero]
  cases t.reflected <;> simp [angleCarry]

theorem reindexed_range (B : Nat) (t : TransportData) (u : Nat → ℝ)
    (hzero : t.backward 0 < B) (j : Nat) (hj : t.backward j < B)
    (hrange : ∀ i, i < B → 0 ≤ u i ∧ u i ≤ 1)
    (hmono : ∀ i k, i ≤ k → k < B → u i ≤ u k) :
    0 ≤ reindexedTurns B t u j ∧ reindexedTurns B t u j ≤ 1 := by
  rw [reindexed_turn_formula B t u j hzero hj]
  have ha := hrange (t.backward j) hj
  have hb := hrange (t.backward 0) hzero
  cases href : t.reflected
  · by_cases h : t.backward j < t.backward 0
    · have hle := hmono _ _ h.le hzero
      simp only [href,Bool.false_eq_true,ite_false,angleCarry,ite_eq_left h,Int.cast_one]
      constructor <;> linarith
    · have hle := hmono (t.backward 0) (t.backward j) (by omega) hj
      simp only [href,Bool.false_eq_true,ite_false,angleCarry,ite_eq_right h,Int.cast_zero,add_zero]
      constructor <;> linarith
  · by_cases h : t.backward 0 < t.backward j
    · have hle := hmono _ _ h.le hj
      simp only [href,ite_true,angleCarry,ite_eq_left h,Int.cast_one]
      constructor <;> linarith
    · have hle := hmono (t.backward j) (t.backward 0) (by omega) hzero
      simp only [href,ite_true,angleCarry,ite_eq_right h,Int.cast_zero,add_zero]
      constructor <;> linarith

theorem monotone_of_nonnegative_gaps (B : Nat) (u : Nat → ℝ)
    (hg : ∀ j, j < B → 0 ≤ cyclicGap B u j) :
    ∀ i j, i ≤ j → j < B → u i ≤ u j := by
  have hsteps : ∀ d i, i+d < B → u i ≤ u (i+d) := by
    intro d
    induction d with
    | zero => intro i hi; simp
    | succ d ih =>
      intro i hi
      have hik : i+d < B := by omega
      have hprev := ih i hik
      have hgap := hg (i+d) hik
      have hlast : i+d+1 ≠ B := by omega
      have hmod : (i+d+1)%B = i+d+1 := Nat.mod_eq_of_lt (by omega)
      simp only [cyclicGap,hlast,ite_false,add_zero,hmod] at hgap
      have heq : i+(d+1) = i+d+1 := by omega
      rw [heq]
      linarith
  intro i j hij hj
  have hid : i+(j-i) = j := by omega
  simpa only [hid] using hsteps (j-i) i (by omega)

def reflectPoint (reflected : Bool) (p : Point) : Point :=
  if reflected then (p.1,-p.2) else p

def commonPhase (t : TransportData) (u : Nat → ℝ) : ℝ :=
  if t.reflected then u (t.backward 0) else -u (t.backward 0)

noncomputable def reindexedPoints (t : TransportData) (u : Nat → ℝ)
    (p : Nat → Point) (i : Nat) : Point :=
  rotatePoint (commonPhase t u) (reflectPoint t.reflected (p (t.backward i)))

theorem reflectPoint_sqDist (b : Bool) (p q : Point) :
    sqDist (reflectPoint b p) (reflectPoint b q) = sqDist p q := by
  cases b
  · rfl
  · dsimp [reflectPoint,sqDist]
    ring

theorem rotatePoint_sqDist (a : ℝ) (p q : Point) :
    sqDist (rotatePoint a p) (rotatePoint a q) = sqDist p q := by
  change sqNorm (vsub (rotatePoint a p) (rotatePoint a q)) = sqNorm (vsub p q)
  rw [rotatePoint_vsub,sqNorm_rotatePoint]

theorem reflectPoint_boundaryPoint (b : Bool) (u : ℝ) :
    reflectPoint b (boundaryPoint u) = boundaryPoint (if b then -u else u) := by
  cases b <;> simp [reflectPoint,boundaryPoint,Real.cos_neg,Real.sin_neg]

theorem reindexed_anchor (B : Nat) (t : TransportData) (u : Nat → ℝ)
    (p : Nat → Point) (hzero : t.backward 0 < B) (j : Nat) (hj : t.backward j < B)
    (hp : ∀ i, i < B → p i = boundaryPoint (u i)) :
    reindexedPoints t u p j = boundaryPoint (reindexedTurns B t u j) := by
  rw [reindexed_turn_formula B t u j hzero hj]
  unfold reindexedPoints
  rw [hp _ hj,reflectPoint_boundaryPoint,rotatePoint_boundaryPoint]
  cases href : t.reflected <;> unfold angleCarry commonPhase <;>
    simp only [href,Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> simp only [Int.cast_one,Int.cast_zero,add_zero,boundaryPoint_period_one]
  all_goals congr 1
  all_goals ring

/-- A normalized real auxiliary model, with explicit same-point rod bounds.
The four-rod inequalities and difference closure are consequences, not fields. -/
structure AngularRealization (m : Model) (r : ℝ) where
  points : Nat → Point
  turns : Nat → ℝ
  zero : turns 0 = 0
  range : ∀ i, i < m.B → 0 ≤ turns i ∧ turns i ≤ 1
  monotone : ∀ i j, i ≤ j → j < m.B → turns i ≤ turns j
  gaps : ∀ i, i < m.B → 0 ≤ cyclicGap m.B turns i ∧
    cyclicGap m.B turns i ≤ (arcCap : ℝ)
  anchors : ∀ i, i < m.B → points i = boundaryPoint (turns i)
  rods : RodBounds m points r
  nonnegative : 0 ≤ r

/-- Every check transports the entire real angle domain by one common
reflection/rotation and the same literal point permutation. -/
noncomputable def AngularRealization.transport {source target : Model}
    {t : TransportData} {r : ℝ} (hcheck : t.check source target = true)
    (hangle : angleTransportCheck source.B t = true)
    (A : AngularRealization source r) : AngularRealization target r := by
  have hv := t.valid_of_check hcheck
  rcases hv with ⟨hs,ht,hB,hcl,hal,hil,hperm,hc,hshift,hanchor,hface,hf,hb⟩
  have hB0 : 0 < source.B := by rcases hs.1 with h | h <;> omega
  have hzero : t.backward 0 < source.B := (hanchor ⟨0,hB0⟩).2.2
  have hback : ∀ j, j < target.B → t.backward j < source.B := by
    intro j hj
    exact (hanchor ⟨j,by omega⟩).2.2
  let v := reindexedTurns source.B t A.turns
  have hg : ∀ j, j < target.B → 0 ≤ cyclicGap target.B v j ∧
      cyclicGap target.B v j ≤ (arcCap : ℝ) := by
    intro j hj
    have hgj := reindexed_gap source.B t A.turns hangle j (by omega)
    have hsource := A.gaps _ hgj.1
    simpa only [← hB,v,hgj.2] using hsource
  refine ⟨reindexedPoints t A.turns A.points, v,
    reindexed_zero source.B t A.turns hzero, ?_, ?_, hg, ?_, ?_, A.nonnegative⟩
  · intro j hj
    exact reindexed_range source.B t A.turns hzero j (hback j hj) A.range A.monotone
  · exact monotone_of_nonnegative_gaps target.B v (fun j hj => (hg j hj).1)
  · intro j hj
    exact reindexed_anchor source.B t A.turns A.points hzero j (hback j hj) A.anchors
  · have hr := t.rods_sound hcheck A.rods
    intro e he
    change sqDist (rotatePoint _ (reflectPoint _ _)) (rotatePoint _ (reflectPoint _ _)) ≤ r^2
    rw [rotatePoint_sqDist,reflectPoint_sqDist]
    exact hr e he

end DiskCovering.N15.Lower.Classification.Census
