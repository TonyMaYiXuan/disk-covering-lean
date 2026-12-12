module

public import DiskCovering.N27.Lower.Residual.PathCertificate

@[expose] public section

/-! Original path rows followed by the ancestral CLOSED cuts of one source
piece. A cut is never certified as a physical path. The caller proves its
closed-piece membership; all remaining affine and phase bounds follow from
the same actual augmented placement and the checked integer closure.
This extends the batch consumer without changing PathCertificate.check. -/
namespace DiskCovering.N27.Lower.Residual.PhaseBatchDomain
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.N27.Lower.Residual.PhaseLeaf DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open DiskCovering.Exact.Root.IntegerDifferenceClosure

structure Certificate (n paths cuts pairs : ℕ) where
  data : Data
  rules : Fin paths → Rule data (n+1)
  cut : Fin cuts → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n+1)
  system : DiskCovering.Exact.Interval.AffineBound.System n (paths+cuts)
  model : CosineData n pairs
  pair : Fin pairs → Fin (n+1) × Fin (n+1)
  scale : ℤ

namespace Certificate

def row {n p c e : ℕ} (s : Certificate n p c e) :
    Fin (p+c) → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n+1) :=
  Fin.addCases (fun i => (s.rules i).row) s.cut

def edge {n p c e : ℕ} (s : Certificate n p c e) (i : Fin (p+c)) : Edge :=
  ⟨(s.row i).left.val, (s.row i).right.val, ((s.row i).upper*(s.scale : ℚ)).num⟩

def edges {n p c e : ℕ} (s : Certificate n p c e) : List Edge :=
  (List.finRange (p+c)).map s.edge

def closure {n p c e : ℕ} (s : Certificate n p c e) : Array (Array ℤ) :=
  run (B := n+1) s.scale s.edges

def Valid {n p c e : ℕ} (s : Certificate n p c e) : Prop :=
  0 < s.scale ∧
  (∀ i, (s.rules i).check = true) ∧
  (∀ i, s.system.rhs i = -(s.row i).upper ∧
    s.system.A i = (fun j => -DiskCovering.N27.Lower.Residual.SourcePhysical.frequency ((s.row i).left, (s.row i).right) j) ∧
    ((s.edge i).weight : ℚ) = (s.row i).upper*(s.scale : ℚ)) ∧
  (∀ i, (s.system.box i).lo ≤
      -((matrixGet s.scale s.closure i.succ 0 : ℤ) : ℚ)/(s.scale : ℚ) ∧
    ((matrixGet s.scale s.closure 0 i.succ : ℤ) : ℚ)/(s.scale : ℚ) ≤
      (s.system.box i).hi) ∧
  (∀ i, s.model.frequency i = DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (s.pair i) ∧
    s.model.lo i ≤
      -((matrixGet s.scale s.closure (s.pair i).2 (s.pair i).1 : ℤ) : ℚ)/(s.scale : ℚ) ∧
    ((matrixGet s.scale s.closure (s.pair i).1 (s.pair i).2 : ℤ) : ℚ)/(s.scale : ℚ) ≤
      s.model.hi i)

instance {n p c e : ℕ} (s : Certificate n p c e) : Decidable s.Valid := by
  unfold Valid
  infer_instance

def check {n p c e : ℕ} (s : Certificate n p c e) : Bool := decide s.Valid

noncomputable section

def CutDomain {n p c e : ℕ} (s : Certificate n p c e) (x : RVec n) : Prop :=
  ∀ i, (s.cut i).Holds (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x)

theorem no_cuts {n p e : ℕ} (s : Certificate n p 0 e) (x : RVec n) : s.CutDomain x := by
  intro i
  exact Fin.elim0 i

theorem row_holds {n p c e actualCount : ℕ} (s : Certificate n p c e)
    (hc : s.check = true) (hcyclicCheck : SourcePathDomain.Cyclic.check (n+1) = true)
    (C : Fin actualCount → Point) (a : Placement actualCount) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius) (ha : a.Premises s.data C radius)
    (x : RVec n) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hangle : ∀ i : Fin (n+1), a.anchors i.val = unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (hcut : s.CutDomain x) (i : Fin (p+c)) :
    (s.row i).Holds (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) := by
  have hv : s.Valid := of_decide_eq_true hc
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [row, Fin.addCases_left] using
      (s.rules j).check_sound (hv.2.1 j) hcyclicCheck a C radius hr hrU ha
        (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) hcyclic hangle
  · intro j
    simpa only [row, Fin.addCases_right] using hcut j

theorem closure_bounds_of_rows {n p c e : ℕ} (s : Certificate n p c e)
    (hc : s.check = true) (hcyclicCheck : SourcePathDomain.Cyclic.check (n+1) = true)
    (x : RVec n) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hrows : ∀ i, (s.row i).Holds (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x)) :
    ∀ i j : Fin (n+1), DiskCovering.N27.Lower.Residual.SourcePhysical.turns x j-DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i ≤
      ((matrixGet s.scale s.closure i j : ℤ) : ℝ)/(s.scale : ℝ) := by
  have hv : s.Valid := of_decide_eq_true hc
  let t : Fin (n+1) → ℝ := DiskCovering.N27.Lower.Residual.SourcePhysical.turns x
  have hbounds (i : Fin (n+1)) : 0 ≤ t i ∧ t i ≤ 1 :=
    SourcePathDomain.Cyclic.coordinate_bounds hcyclicCheck t hcyclic (by rfl) i
  let angle : ℕ → ℝ := fun k => if h : k < n+1 then (s.scale : ℝ)*t ⟨k,h⟩ else 0
  have angle_fin (i : Fin (n+1)) : angle i.val = (s.scale : ℝ)*t i := by
    simp only [angle, dite_eq_left i.isLt]
  have hscale : (0 : ℝ) < s.scale := by exact_mod_cast hv.1
  have hbox : ∀ i j : Fin (n+1), angle j.val-angle i.val ≤ (s.scale : ℝ) := by
    intro i j
    rw [angle_fin, angle_fin]
    have hi := hbounds i
    have hj := hbounds j
    nlinarith
  have hedges : ∀ edge ∈ s.edges, angle edge.target-angle edge.source ≤ (edge.weight : ℝ) := by
    intro edge hedge
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hedge
    change angle (s.row i).right.val-angle (s.row i).left.val ≤ ((s.edge i).weight : ℝ)
    rw [angle_fin, angle_fin]
    have hh := hrows i
    change t (s.row i).right-t (s.row i).left ≤ ((s.row i).upper : ℝ) at hh
    have heq : ((s.edge i).weight : ℝ) = ((s.row i).upper : ℝ)*(s.scale : ℝ) := by
      exact_mod_cast (hv.2.2.1 i).2.2
    rw [heq]
    nlinarith
  have hfloyd := sound s.scale s.edges angle hbox hedges
  intro i j
  have hh := hfloyd i j
  change angle j.val-angle i.val ≤ ((matrixGet s.scale s.closure i j : ℤ) : ℝ) at hh
  rw [angle_fin, angle_fin] at hh
  apply (le_div_iff₀ hscale).2
  change (t j-t i)*(s.scale : ℝ) ≤ ((matrixGet s.scale s.closure i j : ℤ) : ℝ)
  nlinarith

theorem closure_bounds {n p c e actualCount : ℕ} (s : Certificate n p c e)
    (hc : s.check = true) (hcyclicCheck : SourcePathDomain.Cyclic.check (n+1) = true)
    (C : Fin actualCount → Point) (a : Placement actualCount) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius) (ha : a.Premises s.data C radius)
    (x : RVec n) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hangle : ∀ i : Fin (n+1), a.anchors i.val = unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (hcut : s.CutDomain x) :
    ∀ i j : Fin (n+1), DiskCovering.N27.Lower.Residual.SourcePhysical.turns x j-DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i ≤
      ((matrixGet s.scale s.closure i j : ℤ) : ℝ)/(s.scale : ℝ) :=
  s.closure_bounds_of_rows hc hcyclicCheck x hcyclic
    (s.row_holds hc hcyclicCheck C a radius hr hrU ha x hcyclic hangle hcut)

/-- All source rows and all phase intervals, with every original cut kept. -/
theorem domains_of_rows {n p c e : ℕ} (s : Certificate n p c e)
    (hc : s.check = true) (hcyclicCheck : SourcePathDomain.Cyclic.check (n+1) = true)
    (x : RVec n) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hrows : ∀ i, (s.row i).Holds (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x)) : s.system.Holds x ∧ s.model.Domain x := by
  have hv : s.Valid := of_decide_eq_true hc
  have hfloyd := s.closure_bounds_of_rows hc hcyclicCheck x hcyclic hrows
  constructor
  · refine ⟨?_, ?_⟩
    · intro i
      have hl := hfloyd i.succ 0
      have hu := hfloyd 0 i.succ
      simp only [DiskCovering.N27.Lower.Residual.SourcePhysical.turns, Fin.cases_zero, Fin.cases_succ,
        zero_sub, sub_zero] at hl hu
      have hlo : ((s.system.box i).lo : ℝ) ≤
          -((matrixGet s.scale s.closure i.succ 0 : ℤ) : ℝ)/(s.scale : ℝ) := by
        exact_mod_cast (hv.2.2.2.1 i).1
      have hhi : ((matrixGet s.scale s.closure 0 i.succ : ℤ) : ℝ)/(s.scale : ℝ) ≤
          ((s.system.box i).hi : ℝ) := by
        exact_mod_cast (hv.2.2.2.1 i).2
      rw [neg_div] at hlo
      constructor <;> linarith
    · intro i
      exact row_to_affine (s.row i) (s.system.A i) (s.system.rhs i)
        (hv.2.2.1 i).2.1 (hv.2.2.1 i).1 x
        (hrows i)
  · intro i
    have hl := hfloyd (s.pair i).2 (s.pair i).1
    have hu := hfloyd (s.pair i).1 (s.pair i).2
    have hlo : (s.model.lo i : ℝ) ≤
        -((matrixGet s.scale s.closure (s.pair i).2 (s.pair i).1 : ℤ) : ℝ)/(s.scale : ℝ) := by
      exact_mod_cast (hv.2.2.2.2 i).2.1
    have hhi : ((matrixGet s.scale s.closure (s.pair i).1 (s.pair i).2 : ℤ) : ℝ)/(s.scale : ℝ) ≤
        (s.model.hi i : ℝ) := by
      exact_mod_cast (hv.2.2.2.2 i).2.2
    rw [neg_div] at hlo
    change (s.model.lo i : ℝ) ≤ dotR (s.model.frequency i) x ∧
      dotR (s.model.frequency i) x ≤ (s.model.hi i : ℝ)
    rw [(hv.2.2.2.2 i).1, DiskCovering.N27.Lower.Residual.SourcePhysical.frequency_dot]
    constructor <;> linarith

theorem domains {n p c e actualCount : ℕ} (s : Certificate n p c e)
    (hc : s.check = true) (hcyclicCheck : SourcePathDomain.Cyclic.check (n+1) = true)
    (C : Fin actualCount → Point) (a : Placement actualCount) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius) (ha : a.Premises s.data C radius)
    (x : RVec n) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hangle : ∀ i : Fin (n+1), a.anchors i.val = unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (hcut : s.CutDomain x) : s.system.Holds x ∧ s.model.Domain x :=
  s.domains_of_rows hc hcyclicCheck x hcyclic
    (s.row_holds hc hcyclicCheck C a radius hr hrU ha x hcyclic hangle hcut)

end
end Certificate
end DiskCovering.N27.Lower.Residual.PhaseBatchDomain
