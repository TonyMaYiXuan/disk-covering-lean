module

public import DiskCovering.N27.Lower.Residual.SourcePathDomain
public import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

/-! One checked path/closure interface for source-specific dimensions and
data. The actual source supplies its paths, affine system and phase pairs;
the same physical placement is used throughout. -/
namespace DiskCovering.N27.Lower.Residual.PathCertificate
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.N27.Lower.Residual.PhaseLeaf DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open DiskCovering.Exact.Root.IntegerDifferenceClosure

structure Certificate (n m e : ℕ) where
  data : Data
  rules : Fin m → Rule data (n+1)
  system : DiskCovering.Exact.Interval.AffineBound.System n m
  model : CosineData n e
  pairs : Fin e → Fin (n+1) × Fin (n+1)
  scale : ℤ

namespace Certificate

def row {n m e : ℕ} (c : Certificate n m e) (i : Fin m) :
    DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n+1) := (c.rules i).row

def edge {n m e : ℕ} (c : Certificate n m e) (i : Fin m) : Edge :=
  ⟨(c.row i).left.val, (c.row i).right.val, ((c.row i).upper*(c.scale : ℚ)).num⟩

def edges {n m e : ℕ} (c : Certificate n m e) : List Edge :=
  (List.finRange m).map c.edge

def closure {n m e : ℕ} (c : Certificate n m e) : Array (Array ℤ) :=
  run (B := n+1) c.scale c.edges

def Valid {n m e : ℕ} (c : Certificate n m e) : Prop :=
  0 < c.scale ∧
  (∀ i, (c.rules i).check = true ∧
    c.system.rhs i = -(c.row i).upper ∧
    c.system.A i = (fun j => -DiskCovering.N27.Lower.Residual.SourcePhysical.frequency ((c.row i).left, (c.row i).right) j) ∧
    ((c.edge i).weight : ℚ) = (c.row i).upper*(c.scale : ℚ)) ∧
  (∀ i, (c.system.box i).lo ≤
      -((matrixGet c.scale c.closure i.succ 0 : ℤ) : ℚ)/(c.scale : ℚ) ∧
    ((matrixGet c.scale c.closure 0 i.succ : ℤ) : ℚ)/(c.scale : ℚ) ≤
      (c.system.box i).hi) ∧
  (∀ i, c.model.frequency i = DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (c.pairs i) ∧
    c.model.lo i ≤
      -((matrixGet c.scale c.closure (c.pairs i).2 (c.pairs i).1 : ℤ) : ℚ)/(c.scale : ℚ) ∧
    ((matrixGet c.scale c.closure (c.pairs i).1 (c.pairs i).2 : ℤ) : ℚ)/(c.scale : ℚ) ≤
      c.model.hi i)

instance {n m e : ℕ} (c : Certificate n m e) : Decidable c.Valid := by
  unfold Valid
  infer_instance

def check {n m e : ℕ} (c : Certificate n m e) : Bool := decide c.Valid

noncomputable section

theorem row_holds {n m e actualCount : ℕ} (c : Certificate n m e)
    (hc : c.check = true) (hcyclicCheck : SourcePathDomain.Cyclic.check (n+1) = true)
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hp : p.Premises c.data C s)
    (x : RVec n) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (ha : ∀ i : Fin (n+1), p.anchors i.val = unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (i : Fin m) : (c.row i).Holds (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) := by
  have hv : c.Valid := of_decide_eq_true hc
  exact (c.rules i).check_sound (hv.2.1 i).1 hcyclicCheck p C s hs hsU hp
    (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) hcyclic ha

theorem closure_bounds {n m e actualCount : ℕ} (c : Certificate n m e)
    (hc : c.check = true) (hcyclicCheck : SourcePathDomain.Cyclic.check (n+1) = true)
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hp : p.Premises c.data C s)
    (x : RVec n) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (ha : ∀ i : Fin (n+1), p.anchors i.val = unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)) :
    ∀ i j : Fin (n+1), DiskCovering.N27.Lower.Residual.SourcePhysical.turns x j-DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i ≤
      ((matrixGet c.scale c.closure i j : ℤ) : ℝ)/(c.scale : ℝ) := by
  have hv : c.Valid := of_decide_eq_true hc
  let t : Fin (n+1) → ℝ := DiskCovering.N27.Lower.Residual.SourcePhysical.turns x
  have hbounds (i : Fin (n+1)) : 0 ≤ t i ∧ t i ≤ 1 :=
    SourcePathDomain.Cyclic.coordinate_bounds hcyclicCheck t hcyclic (by rfl) i
  let angle : ℕ → ℝ := fun k => if h : k < n+1 then (c.scale : ℝ)*t ⟨k,h⟩ else 0
  have angle_fin (i : Fin (n+1)) : angle i.val = (c.scale : ℝ)*t i := by
    simp only [angle, dite_eq_left i.isLt]
  have hscale : (0 : ℝ) < c.scale := by exact_mod_cast hv.1
  have hbox : ∀ i j : Fin (n+1), angle j.val-angle i.val ≤ (c.scale : ℝ) := by
    intro i j
    rw [angle_fin, angle_fin]
    have hi := hbounds i
    have hj := hbounds j
    nlinarith
  have hedges : ∀ edge ∈ c.edges, angle edge.target-angle edge.source ≤ (edge.weight : ℝ) := by
    intro edge hedge
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hedge
    change angle (c.row i).right.val-angle (c.row i).left.val ≤ ((c.edge i).weight : ℝ)
    rw [angle_fin, angle_fin]
    have hr := c.row_holds hc hcyclicCheck C p s hs hsU hp x hcyclic ha i
    change t (c.row i).right-t (c.row i).left ≤ ((c.row i).upper : ℝ) at hr
    have heq : ((c.edge i).weight : ℝ) = ((c.row i).upper : ℝ)*(c.scale : ℝ) := by
      exact_mod_cast (hv.2.1 i).2.2.2
    rw [heq]
    nlinarith
  have hfloyd := sound c.scale c.edges angle hbox hedges
  intro i j
  have h := hfloyd i j
  change angle j.val-angle i.val ≤ ((matrixGet c.scale c.closure i j : ℤ) : ℝ) at h
  rw [angle_fin, angle_fin] at h
  apply (le_div_iff₀ hscale).2
  change (t j-t i)*(c.scale : ℝ) ≤ ((matrixGet c.scale c.closure i j : ℤ) : ℝ)
  nlinarith

/-- Complete affine and phase domains for the same actual source and all
closed paths; no independently supplied interval or model-domain premise. -/
theorem domains {n m e actualCount : ℕ} (c : Certificate n m e)
    (hc : c.check = true) (hcyclicCheck : SourcePathDomain.Cyclic.check (n+1) = true)
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (hs : 0 ≤ s) (hsU : s ≤ upperRadius) (hp : p.Premises c.data C s)
    (x : RVec n) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (ha : ∀ i : Fin (n+1), p.anchors i.val = unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)) :
    c.system.Holds x ∧ c.model.Domain x := by
  have hv : c.Valid := of_decide_eq_true hc
  have hfloyd := c.closure_bounds hc hcyclicCheck C p s hs hsU hp x hcyclic ha
  constructor
  · refine ⟨?_, ?_⟩
    · intro i
      have hl := hfloyd i.succ 0
      have hu := hfloyd 0 i.succ
      simp only [DiskCovering.N27.Lower.Residual.SourcePhysical.turns, Fin.cases_zero, Fin.cases_succ,
        zero_sub, sub_zero] at hl hu
      have hlo : ((c.system.box i).lo : ℝ) ≤
          -((matrixGet c.scale c.closure i.succ 0 : ℤ) : ℝ)/(c.scale : ℝ) := by
        exact_mod_cast (hv.2.2.1 i).1
      have hhi : ((matrixGet c.scale c.closure 0 i.succ : ℤ) : ℝ)/(c.scale : ℝ) ≤
          ((c.system.box i).hi : ℝ) := by
        exact_mod_cast (hv.2.2.1 i).2
      rw [neg_div] at hlo
      constructor <;> linarith
    · intro i
      exact row_to_affine (c.row i) (c.system.A i) (c.system.rhs i)
        (hv.2.1 i).2.2.1 (hv.2.1 i).2.1 x
        (c.row_holds hc hcyclicCheck C p s hs hsU hp x hcyclic ha i)
  · intro i
    have hl := hfloyd (c.pairs i).2 (c.pairs i).1
    have hu := hfloyd (c.pairs i).1 (c.pairs i).2
    have hlo : (c.model.lo i : ℝ) ≤
        -((matrixGet c.scale c.closure (c.pairs i).2 (c.pairs i).1 : ℤ) : ℝ)/(c.scale : ℝ) := by
      exact_mod_cast (hv.2.2.2 i).2.1
    have hhi : ((matrixGet c.scale c.closure (c.pairs i).1 (c.pairs i).2 : ℤ) : ℝ)/(c.scale : ℝ) ≤
        (c.model.hi i : ℝ) := by
      exact_mod_cast (hv.2.2.2 i).2.2
    rw [neg_div] at hlo
    change (c.model.lo i : ℝ) ≤ dotR (c.model.frequency i) x ∧
      dotR (c.model.frequency i) x ≤ (c.model.hi i : ℝ)
    rw [(hv.2.2.2 i).1, DiskCovering.N27.Lower.Residual.SourcePhysical.frequency_dot]
    constructor <;> linarith

end
end Certificate
end DiskCovering.N27.Lower.Residual.PathCertificate
