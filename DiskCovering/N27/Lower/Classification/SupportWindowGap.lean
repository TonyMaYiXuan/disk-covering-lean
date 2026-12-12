module

public import DiskCovering.N27.Lower.Classification.Bundle02
meta import DiskCovering.N27.Lower.Classification.Bundle02
public import DiskCovering.N27.Lower.Residual.SourcePathDomain
meta import DiskCovering.N27.Lower.Residual.SourcePathDomain
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section


/-! The actual common six-anchor cap implies the adjacent-increment
bound. The two finite gates inspect every triple of owner labels for
B=16 and B=17, including repeated owners and repeated endpoint anchors.
The sorting routine is only a proposal: size, permutation, winding and
all six circular gap bounds are checked before the analytic theorem runs.
No default array element is used. -/
namespace DiskCovering.N27.Lower.Classification.SupportWindowGap

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open Residual.PathDomain Residual.SourcePathDomain
open scoped BigOperators

def previous {B : ℕ} (i : Fin B) : Fin B :=
  ⟨(i.val+B-1)%B,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def endpointIndex {B : ℕ} (i : Fin B) (side : Fin 2) : Fin B :=
  if side.val = 0 then previous i else i

def slotOwner (i : Fin 6) : Fin 3 := ⟨i.val/2,by omega⟩
def slotSide (i : Fin 6) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩

def raw {B : ℕ} (owners : Fin 3 → Fin B) (i : Fin 6) : Fin B :=
  endpointIndex (owners (slotOwner i)) (slotSide i)

def sortProposal {B : ℕ} (owners : Fin 3 → Fin B) : Option (Fin 6 → Fin 6) :=
  let a := (List.finRange 6).toArray.qsort (fun i j =>
    decide ((raw owners i).val*6+i.val < (raw owners j).val*6+j.val))
  if h : a.size = 6 then
    some (fun i => a[i.val]'(by rw [h]; exact i.isLt))
  else none

def OrderValid {B : ℕ} (owners : Fin 3 → Fin B) (p : Fin 6 → Fin 6) : Prop :=
  Function.Bijective p ∧
    (∑ i : Fin 6, wrap (raw owners (p i)) (raw owners (p (finRotate 6 i)))) = 1 ∧
    ∀ i : Fin 6, Residual.SourcePathDomain.Cyclic.steps (raw owners (p i)) (raw owners (p (finRotate 6 i))) ≤ 8

instance {B : ℕ} (owners : Fin 3 → Fin B) (p : Fin 6 → Fin 6) :
    Decidable (OrderValid owners p) := by
  unfold OrderValid
  infer_instance

def caseCheck {B : ℕ} (owners : Fin 3 → Fin B) : Bool :=
  match sortProposal owners with
  | none => false
  | some p => decide (OrderValid owners p)

def check (B : ℕ) : Bool := decide (
  (∀ i : Fin B, Residual.SourcePathDomain.Cyclic.next (previous i) = i) ∧
  ∀ owners : Fin 3 → Fin B,
    Residual.SourcePathDomain.Cyclic.steps (owners 0) (owners 1) ≤ B-12 →
    Residual.SourcePathDomain.Cyclic.steps (owners 1) (owners 2) ≤ B-12 →
    B-10 < Residual.SourcePathDomain.Cyclic.steps (owners 0) (owners 1)+Residual.SourcePathDomain.Cyclic.steps (owners 1) (owners 2) →
    caseCheck owners = true)

set_option maxHeartbeats 0 in
theorem sixteen_checked : check 16 = true := by native_decide

set_option maxHeartbeats 0 in
theorem seventeen_checked : check 17 = true := by native_decide

theorem checked {B : ℕ} (hB : B = 16 ∨ B = 17) : check B = true := by
  rcases hB with rfl | rfl
  · exact sixteen_checked
  · exact seventeen_checked

theorem caseCheck_sound {B : ℕ} (owners : Fin 3 → Fin B)
    (h : caseCheck owners = true) : ∃ p : Fin 6 → Fin 6, OrderValid owners p := by
  unfold caseCheck at h
  cases hp : sortProposal owners with
  | none => simp only [hp,Bool.false_eq_true] at h
  | some p => exact ⟨p,of_decide_eq_true (by simpa only [hp] using h)⟩

theorem steps_eq_position {B : ℕ} (a b : Fin B) :
    Residual.SourcePathDomain.Cyclic.steps a b = DiskCovering.N27.Lower.Classification.ShellArcData.position a b := by
  rw [DiskCovering.N27.Lower.Classification.SupportOwnerArc.position_eq]
  unfold Residual.SourcePathDomain.Cyclic.steps
  split_ifs <;> omega

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def turn (i : Fin C.ownerCycle.count) : ℝ := C.ownerCycle.turns i.succ

theorem span_identity (a b : Fin C.ownerCycle.count) :
    2*Real.pi*forwardSpan (turn C) a b =
      DiskCovering.N27.Lower.Classification.SupportOwnerArc.phaseLift C a b-C.ownerPhase a.succ := by
  simp only [forwardSpan,wrap,turn,DiskCovering.N27.Lower.Classification.SupportOwnerArc.phaseLift,DiskCovering.N27.Lower.Classification.ActualCompetitor.ownerPhase]
  split_ifs <;> push_cast <;> ring

theorem actual_span_bounds (a b : Fin C.ownerCycle.count) :
    0 ≤ forwardSpan (turn C) a b ∧
      2*Real.pi*forwardSpan (turn C) a b ≤
        (Residual.SourcePathDomain.Cyclic.steps a b : ℝ)*DiskCovering.N27.Lower.Classification.ShortPaths.gapCap := by
  have h := DiskCovering.N27.Lower.Classification.SupportOwnerArc.phaseLift_bounds C a b
  rw [← span_identity C a b] at h
  refine ⟨?_,?_⟩
  · by_contra hn
    have hp := mul_neg_of_pos_of_neg (by positivity : 0 < 2*Real.pi)
      (lt_of_not_ge hn)
    exact (not_lt_of_ge h.1) hp
  · simpa only [steps_eq_position] using h.2

theorem endpoint_point (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (i : Fin C.ownerCycle.count) (side : Fin 2) :
    unitPoint (2*Real.pi*turn C (endpointIndex i side)) = C.ownerEndpoint i side := by
  have hn := (of_decide_eq_true (checked hB)).1 i
  have hnext : C.ownerCycle.next (previous i) = i := by
    simpa only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Residual.SourcePathDomain.Cyclic.next] using hn
  have he0 : DiskCovering.N27.Lower.Classification.ShortPaths.endpoint i 0 = i.castSucc := Fin.ext rfl
  have he1 : DiskCovering.N27.Lower.Classification.ShortPaths.endpoint i 1 = i.succ := Fin.ext rfl
  fin_cases side
  · have hp := C.ownerCycle.switch_eq_next_start (previous i)
    rw [hnext] at hp
    simpa [endpointIndex,turn,unitPoint,
      DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,one_mul,DiskCovering.N27.Lower.Classification.ActualCompetitor.ownerEndpoint,
      he0,Nat.add_zero,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch,
      boundaryPoint] using hp
  · simp [endpointIndex,turn,unitPoint,
      DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,one_mul,DiskCovering.N27.Lower.Classification.ActualCompetitor.ownerEndpoint,
      he1,boundaryPoint]

/-- Six true unit anchors with a one-turn ordering and no gap above eight
owner steps cannot lie in the actual common 12/5 cap. -/
theorem cap_impossible (index : Fin 6 → Fin C.ownerCycle.count)
    (hwrap : (∑ i : Fin 6, wrap (index i) (index (finRotate 6 i))) = 1)
    (hsteps : ∀ i, Residual.SourcePathDomain.Cyclic.steps (index i) (index (finRotate 6 i)) ≤ 8)
    (phi : ℝ) (lifted : Fin 6 → ℝ)
    (hpoints : ∀ i, unitPoint (lifted i) = unitPoint (2*Real.pi*turn C (index i)))
    (hcap : ∀ i, phi-6/5 ≤ lifted i ∧ lifted i ≤ phi+6/5) : False := by
  let cap : ℝ := 6/(5*Real.pi)
  have hid : Real.pi*cap = 6/5 := by
    dsimp [cap]
    field_simp [Real.pi_ne_zero]
  have hcap0 : 0 ≤ cap := by dsimp [cap]; positivity
  have hcap1 : cap < 1 := by
    dsimp [cap]
    apply (div_lt_iff₀ (by positivity : 0 < 5*Real.pi)).2
    linarith [Real.pi_gt_three]
  let gap : Fin 6 → ℝ := fun i => forwardSpan (turn C) (index i) (index (finRotate 6 i))
  let iw : Fin 6 → ℤ := fun i => if (index (finRotate 6 i)).val < (index i).val then 1 else 0
  have hgap (i : Fin 6) : gap i =
      turn C (index (finRotate 6 i))-turn C (index i)+(iw i : ℝ) := by
    simp only [gap,forwardSpan,wrap,iw]
    split_ifs <;> push_cast <;> rfl
  have hgap0 (i : Fin 6) : 0 ≤ gap i := (actual_span_bounds C _ _).1
  have hsum : ∑ i, gap i = 1 := by
    have he := Equiv.sum_comp (finRotate 6) (fun i => turn C (index i))
    have hw : (∑ i : Fin 6, (wrap (index i) (index (finRotate 6 i)) : ℝ)) = 1 := by
      exact_mod_cast hwrap
    simp only [gap,forwardSpan,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [he,hw]
    ring
  have hshort (i : Fin 6) : gap i < 1-cap := by
    have hbound := (actual_span_bounds C (index i) (index (finRotate 6 i))).2
    have hcount : (Residual.SourcePathDomain.Cyclic.steps (index i) (index (finRotate 6 i)) : ℝ) ≤ 8 := by
      exact_mod_cast hsteps i
    have hmul := mul_le_mul_of_nonneg_right hcount
      (by norm_num [DiskCovering.N27.Lower.Classification.ShortPaths.gapCap] : 0 ≤ DiskCovering.N27.Lower.Classification.ShortPaths.gapCap)
    have hbudget := (DiskCovering.N27.Lower.Classification.ShortPaths.scalar_gates (2 : Fin 3)).2.2.2
    have hfloor : DiskCovering.N27.Lower.Classification.ShortPaths.angleFloorQ (2 : Fin 3) = 12/5 := rfl
    have hside : DiskCovering.N27.Lower.Classification.ShortPaths.maxSide (2 : Fin 3) = 8 := rfl
    rw [DiskCovering.N27.Lower.Classification.ShortPaths.angleFloor,hfloor,hside] at hbudget
    norm_num at hbudget
    change 2*Real.pi*gap i ≤ _ at hbound
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*Real.pi)).mp
    have hc : 2*Real.pi*(1-cap) = 2*Real.pi-12/5 := by nlinarith only [hid]
    rw [hc]
    linarith only [hbound,hmul,hbudget]
  have h := cap_complement_bound (finRotate 6) (finRotate 6).bijective
    (fun i => turn C (index i)) lifted gap iw phi cap hcap0 hcap1 hpoints
    (fun i => by simpa only [hid] using hcap i) hgap hgap0 hsum
    (0 : Fin 6) (fun i _ => hshort i)
  linarith [hshort 0]

/-- The finite pair-step bound consumes an actual common cap. It applies
in either global orientation by reversing the three-owner function. -/
theorem pair_step_bound (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (owners : Fin 3 → Fin C.ownerCycle.count)
    (hcap : ∃ phi : ℝ, ∃ lifted : (Fin 3 × Fin 2) → ℝ, ∀ i,
      unitPoint (lifted i) = C.ownerEndpoint (owners i.1) i.2 ∧
        phi-6/5 ≤ lifted i ∧ lifted i ≤ phi+6/5)
    (hleft : Residual.SourcePathDomain.Cyclic.steps (owners 0) (owners 1) ≤ C.ownerCycle.count-12)
    (hright : Residual.SourcePathDomain.Cyclic.steps (owners 1) (owners 2) ≤ C.ownerCycle.count-12) :
    Residual.SourcePathDomain.Cyclic.steps (owners 0) (owners 1)+Residual.SourcePathDomain.Cyclic.steps (owners 1) (owners 2) ≤
      C.ownerCycle.count-10 := by
  by_contra hbad
  have hc := (of_decide_eq_true (checked hB)).2 owners hleft hright (by omega)
  obtain ⟨p,_,hwrap,hsteps⟩ := caseCheck_sound owners hc
  obtain ⟨phi,lifted,hcap⟩ := hcap
  apply cap_impossible C (fun i => raw owners (p i)) hwrap hsteps phi
    (fun i => lifted (slotOwner (p i),slotSide (p i)))
  · intro i
    exact (hcap (slotOwner (p i),slotSide (p i))).1.trans
      (endpoint_point C hB _ _).symm
  · intro i
    exact (hcap (slotOwner (p i),slotSide (p i))).2

theorem actual_forward_window_bound
    (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (D : Data C.centers C.block) (j : Fin D.size)
    (hleft : Residual.SourcePathDomain.Cyclic.steps
      (C.supportCycleIndex D (C.supportWindowEdge D j 0))
      (C.supportCycleIndex D (C.supportWindowEdge D j 1)) ≤ C.ownerCycle.count-12)
    (hright : Residual.SourcePathDomain.Cyclic.steps
      (C.supportCycleIndex D (C.supportWindowEdge D j 1))
      (C.supportCycleIndex D (C.supportWindowEdge D j 2)) ≤ C.ownerCycle.count-12) :
    Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D (C.supportWindowEdge D j 0))
        (C.supportCycleIndex D (C.supportWindowEdge D j 1))+
      Residual.SourcePathDomain.Cyclic.steps (C.supportCycleIndex D (C.supportWindowEdge D j 1))
        (C.supportCycleIndex D (C.supportWindowEdge D j 2)) ≤ C.ownerCycle.count-10 :=
  pair_step_bound C hB (fun t => C.supportCycleIndex D (C.supportWindowEdge D j t))
    (C.supportWindow_common_cap D j) hleft hright






end
end DiskCovering.N27.Lower.Classification.SupportWindowGap
