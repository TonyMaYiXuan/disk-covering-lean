module

public import DiskCovering.N27.Lower.Residual.ProjectionCover
public import DiskCovering.N27.Lower.Classification.NativeKernelBridge

@[expose] public section

/-! Complete common-phase source checking, including every projection
leaf and empty leaf. All angular and projection bounds are certified from
one original rational system. Every leaf energy has the same frequency
and conductance arrays, while its tangent point, dual and convexifier
coefficients may vary. -/
namespace DiskCovering.N27.Lower.Residual.SourceChecker
open Geometry.Basic (dot)
open DiskCovering.N27.Lower.Residual.PhaseLeaf
open scoped BigOperators

def projectionIndex {q : ℕ} (i : Fin (q*2)) : Fin q := ⟨i.val/2, by omega⟩

def extend {n q m : ℕ} (S : Exact.Interval.AffineBound.System n m) (V : Fin q → QVec n)
    (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q) : Exact.Interval.AffineBound.System n (m+q*2) where
  A := fun j => Fin.addCases (fun i => S.A i)
    (fun i => if i.val%2=0 then V (projectionIndex i) else fun k => -V (projectionIndex i) k) j
  rhs := fun j => Fin.addCases (fun i => S.rhs i)
    (fun i => if i.val%2=0 then (box (projectionIndex i)).lo else -(box (projectionIndex i)).hi) j
  box := S.box

theorem extend_holds {n q m : ℕ} (S : Exact.Interval.AffineBound.System n m) (V : Fin q → QVec n)
    (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q) (x : RVec n) (hS : S.Holds x)
    (hbox : DiskCovering.N27.Lower.Residual.ProjectionCover.Domain V box x) : (extend S V box).Holds x := by
  refine ⟨hS.1, ?_⟩
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa [extend] using hS.2 i
  · intro i
    have hb := hbox (projectionIndex i)
    by_cases hi : i.val%2=0
    · simpa [extend, hi, Exact.Interval.AffineBound.dot, dotR] using hb.1
    · have hneg := neg_le_neg hb.2
      simpa [extend, hi, Exact.Interval.AffineBound.dot, dotR, Finset.sum_neg_distrib] using hneg

inductive Evidence (n e q r m : ℕ) where
  | tangent (leaf : Leaf n e q r (m+q*2))
  | empty (dual : Exact.Interval.AffineBound.Certificate n (m+q*2))

structure Source (n e q r m : ℕ) where
  model : CosineData n e
  vector : Fin q → QVec n
  rootBox : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q
  system : Exact.Interval.AffineBound.System n m
  projectionLower : Fin q → Exact.Interval.AffineBound.Certificate n m
  projectionUpper : Fin q → Exact.Interval.AffineBound.Certificate n m
  phaseLower : Fin e → Exact.Interval.AffineBound.Certificate n m
  phaseUpper : Fin e → Exact.Interval.AffineBound.Certificate n m
  tree : DiskCovering.N27.Lower.Residual.ProjectionCover.Tree q (Evidence n e q r m)

namespace Source

def Compatible {n e q r m : ℕ} (s : Source n e q r m) (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (c : Leaf n e q r (m+q*2)) : Prop :=
  c.cosine.frequency = s.model.frequency ∧ c.cosine.weight = s.model.weight ∧
  c.cosine.lo = s.model.lo ∧ c.cosine.hi = s.model.hi ∧
  c.correction.vector = s.vector ∧
  c.correction.lo = (fun j => (box j).lo) ∧ c.correction.hi = (fun j => (box j).hi) ∧
  c.system.A = (extend s.system s.vector box).A ∧
  c.system.rhs = (extend s.system s.vector box).rhs ∧
  c.system.box = s.system.box

instance {n e q r m : ℕ} (s : Source n e q r m) (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (c : Leaf n e q r (m+q*2)) : Decidable (s.Compatible box c) := by
  unfold Compatible
  infer_instance

def leafCheck {n e q r m : ℕ} (s : Source n e q r m) (target : ℚ)
    (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q) : Evidence n e q r m → Bool
  | .tangent c => decide (s.Compatible box c) && c.check target
  | .empty c => Exact.Interval.AffineBound.check (extend s.system s.vector box)
      (fun _ => Exact.Interval.pointBounds 0) c &&
    decide (0 < Exact.Interval.AffineBound.value (extend s.system s.vector box) c)

def boundChecks {n e q r m : ℕ} (s : Source n e q r m) : Bool :=
  decide ((∀ j,
    Exact.Interval.AffineBound.check s.system (fun i => Exact.Interval.pointBounds (s.vector j i)) (s.projectionLower j) = true ∧
    Exact.Interval.AffineBound.check s.system (fun i => Exact.Interval.pointBounds (-s.vector j i)) (s.projectionUpper j) = true ∧
    (s.rootBox j).lo ≤ Exact.Interval.AffineBound.value s.system (s.projectionLower j) ∧
    -(s.rootBox j).hi ≤ Exact.Interval.AffineBound.value s.system (s.projectionUpper j)) ∧
    (∀ j,
    Exact.Interval.AffineBound.check s.system (fun i => Exact.Interval.pointBounds (s.model.frequency j i)) (s.phaseLower j) = true ∧
    Exact.Interval.AffineBound.check s.system (fun i => Exact.Interval.pointBounds (-s.model.frequency j i)) (s.phaseUpper j) = true ∧
    s.model.lo j ≤ Exact.Interval.AffineBound.value s.system (s.phaseLower j) ∧
    -s.model.hi j ≤ Exact.Interval.AffineBound.value s.system (s.phaseUpper j)))

def check {n e q r m : ℕ} (s : Source n e q r m) (target : ℚ) : Bool :=
  s.boundChecks && s.tree.check () (fun _ => ()) (s.leafCheck target) s.rootBox

private theorem boundChecks_sound {n e q r m : ℕ} (s : Source n e q r m)
    (h : s.boundChecks = true) (x : RVec n) (hx : s.system.Holds x) :
    DiskCovering.N27.Lower.Residual.ProjectionCover.Domain s.vector s.rootBox x ∧ s.model.Domain x := by
  have hc : (∀ j,
      Exact.Interval.AffineBound.check s.system (fun i => Exact.Interval.pointBounds (s.vector j i)) (s.projectionLower j) = true ∧
      Exact.Interval.AffineBound.check s.system (fun i => Exact.Interval.pointBounds (-s.vector j i)) (s.projectionUpper j) = true ∧
      (s.rootBox j).lo ≤ Exact.Interval.AffineBound.value s.system (s.projectionLower j) ∧
      -(s.rootBox j).hi ≤ Exact.Interval.AffineBound.value s.system (s.projectionUpper j)) ∧
      (∀ j,
      Exact.Interval.AffineBound.check s.system (fun i => Exact.Interval.pointBounds (s.model.frequency j i)) (s.phaseLower j) = true ∧
      Exact.Interval.AffineBound.check s.system (fun i => Exact.Interval.pointBounds (-s.model.frequency j i)) (s.phaseUpper j) = true ∧
      s.model.lo j ≤ Exact.Interval.AffineBound.value s.system (s.phaseLower j) ∧
      -s.model.hi j ≤ Exact.Interval.AffineBound.value s.system (s.phaseUpper j)) := by
    simpa only [boundChecks, decide_eq_true_eq] using h
  constructor
  · intro j
    exact Exact.Interval.AffineBound.projection_bounds s.system (s.vector j) (s.projectionLower j) (s.projectionUpper j)
      (s.rootBox j).lo (s.rootBox j).hi (hc.1 j).1 (hc.1 j).2.1 (hc.1 j).2.2.1 (hc.1 j).2.2.2 hx
  · intro j
    exact Exact.Interval.AffineBound.projection_bounds s.system (s.model.frequency j) (s.phaseLower j) (s.phaseUpper j)
      (s.model.lo j) (s.model.hi j) (hc.2 j).1 (hc.2 j).2.1 (hc.2 j).2.2.1 (hc.2 j).2.2.2 hx

/-- Complete closed-domain source theorem. This covers all leaves of the
actual checked binary tree, including its Farkas-empty leaves. -/
theorem check_sound {n e q r m : ℕ} (s : Source n e q r m) (target : ℚ)
    (h : s.check target = true) (x : RVec n) (hx : s.system.Holds x) :
    (target : ℝ) < s.model.energy x := by
  have hc : s.boundChecks = true ∧
      s.tree.check () (fun _ => ()) (s.leafCheck target) s.rootBox = true := by
    simpa only [check, Bool.and_eq_true] using h
  have hb := boundChecks_sound s hc.1 x hx
  by_contra hnot
  have hle : s.model.energy x ≤ (target : ℝ) := le_of_not_gt hnot
  let P : RVec n → Prop := fun y => s.system.Holds y ∧ s.model.Domain y ∧ s.model.energy y ≤ (target : ℝ)
  have hleaf : ∀ box ev, (fun _ : Evidence n e q r m => ()) ev = () →
      s.leafCheck target box ev = true → ∀ y,
      DiskCovering.N27.Lower.Residual.ProjectionCover.Domain s.vector box y → P y → False := by
    intro box ev _ hev y hbox hy
    cases ev with
    | empty dual =>
      have he : Exact.Interval.AffineBound.check (extend s.system s.vector box)
          (fun _ => Exact.Interval.pointBounds 0) dual = true ∧
          0 < Exact.Interval.AffineBound.value (extend s.system s.vector box) dual := by
        simpa only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] using hev
      exact Exact.Interval.AffineBound.empty_of_check (extend s.system s.vector box) dual he.1 he.2
        ⟨y, extend_holds s.system s.vector box y hy.1 hbox⟩
    | tangent c =>
      have he : s.Compatible box c ∧ c.check target = true := by
        simpa only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] using hev
      rcases he.1 with ⟨hf, hw, hlo, hhi, hv, hblo, hbhi, hA, hrhs, hcoord⟩
      have hsys : c.system.Holds y := by
        have hh := extend_holds s.system s.vector box y hy.1 hbox
        constructor
        · simpa only [hcoord, extend] using hh.1
        · intro j
          simpa only [hA, hrhs] using hh.2 j
      have hphase : c.cosine.Domain y := by
        simpa only [PhaseLeaf.CosineData.Domain, PhaseLeaf.CosineData.phase, hf, hlo, hhi] using hy.2.1
      have henergy : c.cosine.energy y = s.model.energy y := by
        simp only [PhaseLeaf.CosineData.energy, PhaseLeaf.CosineData.phase, hf, hw]
      have hl := c.check_sound target he.2 y hphase hsys
      rw [henergy] at hl
      exact (not_lt_of_ge hy.2.2) hl
  exact ProjectionCover.Tree.check_sound s.vector () (fun _ => ()) (s.leafCheck target) P
    hleaf s.tree s.rootBox x hc.2 hb.1 ⟨hx, hb.2, hle⟩

@[no_expose, noinline] def boundChecksFast {n e q r m : ℕ} (s : Source n e q r m) : Bool :=
  let sysA := Classification.NativeKernelBridge.flatMat s.system.A
  let sysBox := Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (s.system.box i))
  let sysRhs := Array.ofFn s.system.rhs
  decide ((∀ j,
    DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n m sysA sysBox
      (Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (Exact.Interval.pointBounds (s.vector j i))))
      (Array.ofFn (s.projectionLower j).price) (Array.ofFn (s.projectionLower j).payment) = true ∧
    DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n m sysA sysBox
      (Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (Exact.Interval.pointBounds (-s.vector j i))))
      (Array.ofFn (s.projectionUpper j).price) (Array.ofFn (s.projectionUpper j).payment) = true ∧
    (s.rootBox j).lo ≤ DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n m sysRhs
      (Array.ofFn (s.projectionLower j).price) (Array.ofFn (s.projectionLower j).payment) ∧
    -(s.rootBox j).hi ≤ DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n m sysRhs
      (Array.ofFn (s.projectionUpper j).price) (Array.ofFn (s.projectionUpper j).payment)) ∧
    (∀ j,
    DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n m sysA sysBox
      (Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (Exact.Interval.pointBounds (s.model.frequency j i))))
      (Array.ofFn (s.phaseLower j).price) (Array.ofFn (s.phaseLower j).payment) = true ∧
    DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n m sysA sysBox
      (Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (Exact.Interval.pointBounds (-s.model.frequency j i))))
      (Array.ofFn (s.phaseUpper j).price) (Array.ofFn (s.phaseUpper j).payment) = true ∧
    s.model.lo j ≤ DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n m sysRhs
      (Array.ofFn (s.phaseLower j).price) (Array.ofFn (s.phaseLower j).payment) ∧
    -s.model.hi j ≤ DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n m sysRhs
      (Array.ofFn (s.phaseUpper j).price) (Array.ofFn (s.phaseUpper j).payment)))

theorem boundChecksFast_eq {n e q r m : ℕ} (s : Source n e q r m) :
    s.boundChecksFast = s.boundChecks := by
  unfold boundChecksFast boundChecks
  dsimp only
  simp only [Classification.NativeKernelBridge.affineBoundCheckCore_eq,
    Classification.NativeKernelBridge.affineBoundValueCore_eq]

@[csimp] theorem boundChecks_csimp : @boundChecks = @boundChecksFast := by
  funext n e q r m s
  exact (boundChecksFast_eq s).symm

@[no_expose, noinline] def leafCheckFast {n e q r m : ℕ} (s : Source n e q r m) (target : ℚ)
    (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q) : Evidence n e q r m → Bool
  | .tangent c => decide (s.Compatible box c) && c.check target
  | .empty c =>
      let ext := extend s.system s.vector box
      DiskCovering.N27.Lower.NativeKernel.affineBoundCheckCore n (m + q * 2)
        (Classification.NativeKernelBridge.flatMat ext.A)
        (Array.ofFn (fun i => Classification.NativeKernelBridge.toRB (ext.box i)))
        (Array.ofFn (fun _ : Fin n => Classification.NativeKernelBridge.toRB (Exact.Interval.pointBounds 0)))
        (Array.ofFn c.price) (Array.ofFn c.payment) &&
      decide (0 < DiskCovering.N27.Lower.NativeKernel.affineBoundValueCore n (m + q * 2)
        (Array.ofFn ext.rhs) (Array.ofFn c.price) (Array.ofFn c.payment))

theorem leafCheckFast_eq {n e q r m : ℕ} (s : Source n e q r m) (target : ℚ)
    (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q) (ev : Evidence n e q r m) :
    s.leafCheckFast target box ev = s.leafCheck target box ev := by
  cases ev with
  | tangent c => unfold leafCheckFast leafCheck; rfl
  | empty c =>
    unfold leafCheckFast leafCheck
    dsimp only
    simp only [Classification.NativeKernelBridge.affineBoundCheckCore_eq,
      Classification.NativeKernelBridge.affineBoundValueCore_eq]

@[csimp] theorem leafCheck_csimp : @leafCheck = @leafCheckFast := by
  funext n e q r m s target box ev
  exact (leafCheckFast_eq s target box ev).symm

end Source


end DiskCovering.N27.Lower.Residual.SourceChecker
