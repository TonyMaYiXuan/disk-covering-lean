module

public import DiskCovering.N27.Lower.Residual.PathDomain
public import DiskCovering.N27.Lower.Residual.SourcePhysical
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-!
Finite path manifests for actual phase rows.  The cyclic algebra checker
verifies coefficients of identities in one common turn vector.  A row is
proved from consecutive-gap bounds and actual required arms, never from a
copy of the row itself.  Auxiliary path witnesses may be transported from the original physical
source by `WitnessTransport`, whose finite arm check reuses one original
face witness or boundary anchor per auxiliary hub. The complete source
library additionally uses `ActualAugmentation`, which constructs genuinely
new common witnesses from actual nearest-cell three-cliques and the proved
minimum-cover short-cycle theorem. These two transports have distinct
geometric premises and share the same path semantics below.
-/
namespace DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.N27.Root (upperRadius)
open scoped BigOperators
open DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.N27.Lower.Residual.PhaseLeaf

namespace Cyclic

def next {B : ℕ} (i : Fin B) : Fin B :=
  ⟨(i.val+1)%B, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def steps {B : ℕ} (a b : Fin B) : ℕ :=
  if a.val ≤ b.val then b.val-a.val else B-a.val+b.val

def select {B : ℕ} (a b k : Fin B) : ℚ :=
  if a.val ≤ b.val then (if a.val ≤ k.val ∧ k.val < b.val then 1 else 0)
  else (if a.val ≤ k.val ∨ k.val < b.val then 1 else 0)

def coefficient {B : ℕ} (a b j : Fin B) : ℚ :=
  (if b = j then 1 else 0) - (if a = j then 1 else 0)

/-- Exact coefficient comparison of circular telescoping and step counts. -/
def check (B : ℕ) : Bool := decide (∀ a b : Fin B,
  (∑ k, select a b k) = (steps a b : ℚ) ∧
  (∑ k, select a b k*wrap k (next k)) = wrap a b ∧
  ∀ j, (∑ k, select a b k*coefficient k (next k) j) = coefficient a b j)

noncomputable section

def Domain {B : ℕ} (turn : Fin B → ℝ) : Prop :=
  ∀ i, 0 ≤ forwardSpan turn i (next i) ∧
    forwardSpan turn i (next i) ≤ (gapCap : ℝ)

theorem coefficient_action {B : ℕ} (turn : Fin B → ℝ) (a b : Fin B) :
    (∑ j, (coefficient a b j : ℝ)*turn j) = turn b-turn a := by
  have hsingle (x : Fin B) :
      (∑ j, (((if x = j then (1 : ℚ) else 0) : ℚ) : ℝ)*turn j) = turn x := by
    calc
      _ = (((if x = x then (1 : ℚ) else 0) : ℚ) : ℝ)*turn x := by
        apply Finset.sum_eq_single x
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      _ = turn x := by simp
  simp only [coefficient, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsingle b, hsingle a]

theorem select_nonneg {B : ℕ} (a b k : Fin B) : (0 : ℝ) ≤ select a b k := by
  unfold select
  split_ifs <;> norm_num

/-- The selected consecutive gaps are literally the requested circular span. -/
theorem span_decomposition {B : ℕ} (hc : check B = true)
    (turn : Fin B → ℝ) (a b : Fin B) :
    forwardSpan turn a b = ∑ k, (select a b k : ℝ)*forwardSpan turn k (next k) := by
  have hall := of_decide_eq_true hc
  have hh := hall a b
  have hterm (k : Fin B) : (select a b k : ℝ)*forwardSpan turn k (next k) =
      (∑ j, ((select a b k*coefficient k (next k) j : ℚ) : ℝ)*turn j) +
        ((select a b k*wrap k (next k) : ℚ) : ℝ) := by
    simp only [Rat.cast_mul, mul_assoc]
    rw [← Finset.mul_sum, coefficient_action]
    dsimp [forwardSpan]
    ring
  have hsum : (∑ k, ∑ j,
      ((select a b k*coefficient k (next k) j : ℚ) : ℝ)*turn j) =
      ∑ j, ((∑ k, select a b k*coefficient k (next k) j : ℚ) : ℝ)*turn j := by
    rw [Finset.sum_comm]
    simp only [Rat.cast_sum, Finset.sum_mul]
  symm
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hsum, ← Rat.cast_sum]
  simp_rw [hh.2.2]
  rw [hh.2.1, coefficient_action]
  rfl

theorem span_bounds {B : ℕ} (hc : check B = true) (turn : Fin B → ℝ)
    (hturn : Domain turn) (a b : Fin B) :
    0 ≤ forwardSpan turn a b ∧
      forwardSpan turn a b ≤ (steps a b : ℝ)*(gapCap : ℝ) := by
  rw [span_decomposition hc turn a b]
  constructor
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg (select_nonneg a b k) (hturn k).1)
  · calc
      _ ≤ ∑ k, (select a b k : ℝ)*(gapCap : ℝ) :=
        Finset.sum_le_sum (fun k _ =>
          mul_le_mul_of_nonneg_left (hturn k).2 (select_nonneg a b k))
      _ = (steps a b : ℝ)*(gapCap : ℝ) := by
        rw [← Finset.sum_mul]
        have hh : (∑ k, (select a b k : ℝ)) = (steps a b : ℝ) := by
          exact_mod_cast (of_decide_eq_true hc a b).1
        rw [hh]

theorem coordinate_bounds {n : ℕ} (hc : check (n+1) = true)
    (turn : Fin (n+1) → ℝ) (hturn : Domain turn) (hzero : turn 0 = 0)
    (i : Fin (n+1)) : 0 ≤ turn i ∧ turn i ≤ 1 := by
  by_cases hi : i = 0
  · simp [hi, hzero]
  have hv : 0 < i.val := by
    have hn : i.val ≠ 0 := by intro h; apply hi; exact Fin.ext h
    omega
  have hl := (span_bounds hc turn hturn 0 i).1
  have hu := (span_bounds hc turn hturn i 0).1
  simp only [forwardSpan, wrap, Fin.val_zero, Nat.not_lt_zero, ite_false,
    Rat.cast_zero, add_zero, hzero, sub_zero] at hl
  simp only [forwardSpan, wrap, Fin.val_zero, hv, ite_true, Rat.cast_one, hzero,
    zero_sub] at hu
  exact ⟨hl, by linarith⟩

end
end Cyclic

structure PairRule (d : Data) (B : ℕ) where
  left : Fin B
  right : Fin B
  cap : Fin 8
  path : Path d

namespace PairRule

def row {d : Data} {B : ℕ} (c : PairRule d B) : DiskCovering.N27.Lower.Exact.PhaseDifference.Difference B :=
  pairRow c.left c.right c.cap

def check {d : Data} {B : ℕ} (c : PairRule d B) : Bool := decide (
  c.path.check = true ∧ c.path.steps ≤ c.cap.val+1 ∧
  c.path.start = .inl (.anchor c.left.val) ∧
  c.path.finish = .inl (.anchor c.right.val) ∧
  (DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.steps c.left c.right : ℚ)*gapCap < 1-pairCap c.cap)

theorem check_sound {d : Data} {B n : ℕ} (c : PairRule d B)
    (hc : c.check = true) (hcyclic : DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.check B = true)
    (p : Placement n) (C : Fin n → Point) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hp : p.Premises d C s)
    (turn : Fin B → ℝ) (hturn : DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.Domain turn)
    (ha : ∀ i : Fin B, p.anchors i.val = unitPoint (2*Real.pi*turn i)) :
    c.row.Holds turn := by
  rcases of_decide_eq_true hc with ⟨hpath,hsteps,hstart,hfinish,hbranch⟩
  have hb := DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.span_bounds hcyclic turn hturn c.left c.right
  refine pairRow_of_actual_path c.path hpath p C s hs hsU hp turn
    c.left c.right c.cap hsteps ?_ ?_ hb.1 (DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.steps c.left c.right) hb.2 hbranch
  · rw [hstart]
    exact ha c.left
  · rw [hfinish]
    exact ha c.right

end PairRule

structure BallRule (d : Data) (B : ℕ) where
  count : ℕ
  index : Fin count → Fin B
  next : Fin count → Fin count
  selected : Fin count
  cap : Fin 4
  node : DiskCovering.N27.Lower.Residual.PathDomain.Vertex
  paths : Fin count → Path d

namespace BallRule

def row {d : Data} {B : ℕ} (c : BallRule d B) : DiskCovering.N27.Lower.Exact.PhaseDifference.Difference B :=
  ballRow (c.index c.selected) (c.index (c.next c.selected)) c.cap

def check {d : Data} {B : ℕ} (c : BallRule d B) : Bool := decide (
  Function.Bijective c.next ∧
  c.index c.selected ≠ c.index (c.next c.selected) ∧
  (∀ i, (c.paths i).check = true ∧ (c.paths i).start = c.node ∧
    (c.paths i).finish = .inl (.anchor (c.index i).val) ∧
    (c.paths i).steps ≤ c.cap.val+1) ∧
  (∑ i, wrap (c.index i) (c.index (c.next i))) = 1 ∧
  ∀ i, i ≠ c.selected →
    (DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.steps (c.index i) (c.index (c.next i)) : ℚ)*gapCap+ballCap c.cap < 1)

theorem check_sound {d : Data} {B n : ℕ} (c : BallRule d B)
    (hc : c.check = true) (hcyclic : DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.check B = true)
    (p : Placement n) (C : Fin n → Point) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hp : p.Premises d C s)
    (turn : Fin B → ℝ) (hturn : DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.Domain turn)
    (ha : ∀ i : Fin B, p.anchors i.val = unitPoint (2*Real.pi*turn i)) :
    c.row.Holds turn := by
  rcases of_decide_eq_true hc with ⟨hn,hd,hpaths,hwrap,hbranch⟩
  have he := Equiv.sum_comp (Equiv.ofBijective c.next hn) (fun i => turn (c.index i))
  change (∑ i, turn (c.index (c.next i))) = ∑ i, turn (c.index i) at he
  have hw : (∑ i, (wrap (c.index i) (c.index (c.next i)) : ℝ)) = 1 := by
    exact_mod_cast hwrap
  have hsum : (∑ i, forwardSpan turn (c.index i) (c.index (c.next i))) = 1 := by
    simp only [forwardSpan, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [he, hw]
    ring
  refine ballRow_of_actual_paths c.paths (fun i => (hpaths i).1) p C s hs hsU hp
    c.node turn c.index c.next hn c.cap c.selected hd
    (fun i => (hpaths i).2.1) ?_ (fun i => (hpaths i).2.2.2)
    (fun i => (DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.span_bounds hcyclic turn hturn _ _).1) hsum
    (fun i => DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.steps (c.index i) (c.index (c.next i)))
    (fun i => (DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.span_bounds hcyclic turn hturn _ _).2) hbranch
  intro i
  rw [(hpaths i).2.2.1]
  exact ha (c.index i)

end BallRule

inductive Rule (d : Data) (B : ℕ) where
  | adjacent (i : Fin B)
  | order (i : Fin B)
  | pair (c : PairRule d B)
  | ball (c : BallRule d B)

namespace Rule

def row {d : Data} {B : ℕ} : Rule d B → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference B
  | .adjacent i => ⟨i, DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.next i, gapCap-wrap i (DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.next i)⟩
  | .order i => ⟨DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.next i, i, wrap i (DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.next i)⟩
  | .pair c => c.row
  | .ball c => c.row

def check {d : Data} {B : ℕ} : Rule d B → Bool
  | .adjacent _ | .order _ => true
  | .pair c => c.check
  | .ball c => c.check

theorem check_sound {d : Data} {B n : ℕ} (c : Rule d B)
    (hc : c.check = true) (hcyclic : DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.check B = true)
    (p : Placement n) (C : Fin n → Point) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hp : p.Premises d C s)
    (turn : Fin B → ℝ) (hturn : DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic.Domain turn)
    (ha : ∀ i : Fin B, p.anchors i.val = unitPoint (2*Real.pi*turn i)) :
    c.row.Holds turn := by
  cases c with
  | adjacent i =>
    have h := (hturn i).2
    dsimp [row, DiskCovering.N27.Lower.Exact.PhaseDifference.Difference.Holds]
    push_cast
    dsimp [forwardSpan] at h
    linarith
  | order i =>
    have h := (hturn i).1
    dsimp [row, DiskCovering.N27.Lower.Exact.PhaseDifference.Difference.Holds]
    dsimp [forwardSpan] at h
    linarith
  | pair c => exact c.check_sound hc hcyclic p C s hs hsU hp turn hturn ha
  | ball c => exact c.check_sound hc hcyclic p C s hs hsU hp turn hturn ha

end Rule

/-- A proved difference row is exactly a row of the phase affine system.
The coefficients are compared as rational vectors before evaluating x. -/
theorem row_to_affine {n : ℕ} (r : DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n+1))
    (a : QVec n) (b : ℚ) (ha : a = fun i => -DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (r.left,r.right) i)
    (hb : b = -r.upper) (x : RVec n) (hrow : r.Holds (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x)) :
    (b : ℝ) ≤ dotR a x := by
  rw [ha, hb]
  have he : dotR (fun i => -DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (r.left,r.right) i) x =
      -dotR (DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (r.left,r.right)) x := by
    simp only [dotR, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  rw [he, DiskCovering.N27.Lower.Residual.SourcePhysical.frequency_dot, Rat.cast_neg]
  dsimp [DiskCovering.N27.Lower.Exact.PhaseDifference.Difference.Holds] at hrow
  linarith


/-- A reusable face witness or boundary anchor supplies every active arm
of the auxiliary path graph.  No center is relabelled by this transport. -/
structure WitnessTransport (source auxiliary : Data) where
  origin : ℕ → Hub
  rod : auxiliary.Rod → source.Rod

namespace WitnessTransport

def mapHub {source auxiliary : Data} (t : WitnessTransport source auxiliary) : Hub → Hub
  | .anchor i => .anchor i
  | .face f => t.origin f

def mapVertex {source auxiliary : Data} (t : WitnessTransport source auxiliary) :
    DiskCovering.N27.Lower.Residual.PathDomain.Vertex → DiskCovering.N27.Lower.Residual.PathDomain.Vertex
  | .inl h => .inl (t.mapHub h)
  | .inr i => .inr i

def check {source auxiliary : Data} (t : WitnessTransport source auxiliary) : Bool :=
  decide (∀ e, auxiliary.Required e → source.Required (t.rod e) ∧
    (t.mapVertex (auxiliary.geometry.endpoints e).1,
     t.mapVertex (auxiliary.geometry.endpoints e).2) = source.geometry.endpoints (t.rod e))

def placement {source auxiliary : Data} (t : WitnessTransport source auxiliary)
    {n : ℕ} (p : Placement n) : Placement n where
  centerMap := p.centerMap
  anchors := p.anchors
  faceWitness := fun f => match t.origin f with
    | .anchor i => p.anchors i
    | .face k => p.faceWitness k

theorem position_eq {source auxiliary : Data} (t : WitnessTransport source auxiliary)
    {n : ℕ} (p : Placement n) (C : Fin n → Point) (v : DiskCovering.N27.Lower.Residual.PathDomain.Vertex) :
    (t.placement p).position C v = p.position C (t.mapVertex v) := by
  rcases v with (i | f) | i
  · rfl
  · cases h : t.origin f <;> simp [placement, DiskCovering.N27.Lower.Residual.Placement.position_roles, mapVertex, mapHub, h]
  · rfl

theorem check_sound {source auxiliary : Data} (t : WitnessTransport source auxiliary)
    (ht : t.check = true) {n : ℕ} (p : Placement n) (C : Fin n → Point) (s : ℝ)
    (hp : p.Premises source C s) : (t.placement p).Premises auxiliary C s := by
  intro e he
  have hh := of_decide_eq_true ht e he
  have hfst : t.mapVertex (auxiliary.geometry.endpoints e).1 =
      (source.geometry.endpoints (t.rod e)).1 := congrArg Prod.fst hh.2
  have hsnd : t.mapVertex (auxiliary.geometry.endpoints e).2 =
      (source.geometry.endpoints (t.rod e)).2 := congrArg Prod.snd hh.2
  rw [position_eq, position_eq, hfst, hsnd]
  exact hp (t.rod e) hh.1

end WitnessTransport



end DiskCovering.N27.Lower.Residual.SourcePathDomain
