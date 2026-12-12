module

public import DiskCovering.N20.Lower.Classification.OrderedRealization
public import DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry

@[expose] public section

/-!
Literal network isomorphisms preserve the actual angular domain after one
physical reflection (when required) and one physical rotation.  The anchor
permutation is the forced handoff permutation `Binding.anchor`, including
its extra successor in the reflected case.  The integer lift keeps the
cyclic cut and every responsibility gap consistent.
-/

namespace DiskCovering.N20.Lower.Classification.LiteralTransport.Binding
open Geometry.Basic (Rotation length)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.AngularGeometry Residual.Forest
open NormalForms.WindowGeometry
noncomputable section

variable {n F : ℕ} {S T : Network 20 (n+1) F} (e : Binding S T)

theorem anchor_cycle_forward (he : e.reflected=false) (i : Fin (n+1)) :
    e.anchor (finRotate (n+1) i)=finRotate (n+1) (e.anchor i) := by
  rw [e.anchor_of_forward he,e.anchor_of_forward he]
  simpa only [he,Bool.false_eq_true,ite_false] using e.cycle_binding i

theorem anchor_cycle_reflected (he : e.reflected=true) (i : Fin (n+1)) :
    e.anchor (finRotate (n+1) i)=(finRotate (n+1)).symm (e.anchor i) := by
  rw [e.anchor_of_reflected he,e.anchor_of_reflected he]
  simpa only [he,ite_true] using e.cycle_binding (finRotate (n+1) i)

theorem inverse_anchor_next_forward (he : e.reflected=false) (i : Fin (n+1)) :
    e.anchor.symm (finRotate (n+1) i)=finRotate (n+1) (e.anchor.symm i) := by
  apply e.anchor.injective
  rw [Equiv.apply_symm_apply,e.anchor_cycle_forward he,Equiv.apply_symm_apply]

theorem inverse_anchor_next_reflected (he : e.reflected=true) (i : Fin (n+1)) :
    e.anchor.symm (finRotate (n+1) i)=(finRotate (n+1)).symm (e.anchor.symm i) := by
  have hprev (j : Fin (n+1)) :
      e.anchor ((finRotate (n+1)).symm j)=finRotate (n+1) (e.anchor j) := by
    have h := e.anchor_cycle_reflected he ((finRotate (n+1)).symm j)
    simp only [Equiv.apply_symm_apply] at h
    have h' := congrArg (finRotate (n+1)) h
    simpa only [Equiv.apply_symm_apply] using h'.symm
  apply e.anchor.injective
  rw [Equiv.apply_symm_apply,hprev,Equiv.apply_symm_apply]

def cut : ℕ := (e.anchor.symm (0 : Fin (n+1))).val

theorem cut_lt : e.cut<n+1 := (e.anchor.symm (0 : Fin (n+1))).isLt

private theorem previous_val (hn : 11 ≤ n ∧ n ≤ 13) (i : Fin (n+1)) :
    ((finRotate (n+1)).symm i).val=(i.val+(n+1)-1)%(n+1) := by
  have h := Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val ((finRotate (n+1)).symm i)
  rw [Equiv.apply_symm_apply] at h
  have hi := i.isLt
  have hp := ((finRotate (n+1)).symm i).isLt
  rcases hn with ⟨hl,hu⟩
  interval_cases n <;> omega

theorem inverse_anchor_val_forward (hn : 11 ≤ n ∧ n ≤ 13)
    (he : e.reflected=false) (j : Fin (n+1)) :
    (e.anchor.symm j).val=(e.cut+j.val)%(n+1) := by
  refine Fin.induction ?_ (fun i ih => ?_) j
  · change e.cut=(e.cut+0)%(n+1)
    simp only [Nat.add_zero,Nat.mod_eq_of_lt e.cut_lt]
  · have hnext : finRotate (n+1) i.castSucc=i.succ := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_castSucc,Fin.val_succ,
        Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
    have hstep : (e.anchor.symm i.succ).val=
        ((e.anchor.symm i.castSucc).val+1)%(n+1) := by
      rw [← hnext,e.inverse_anchor_next_forward he,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    rw [hstep,ih]
    simp only [Fin.val_castSucc,Fin.val_succ]
    rcases hn with ⟨hl,hu⟩
    interval_cases n <;> omega

theorem inverse_anchor_val_reflected (hn : 11 ≤ n ∧ n ≤ 13)
    (he : e.reflected=true) (j : Fin (n+1)) :
    (e.anchor.symm j).val=(e.cut+(n+1)-j.val)%(n+1) := by
  have hcut := e.cut_lt
  refine Fin.induction ?_ (fun i ih => ?_) j
  · change e.cut=(e.cut+(n+1)-0)%(n+1)
    rcases hn with ⟨hl,hu⟩
    interval_cases n <;> omega
  · have hnext : finRotate (n+1) i.castSucc=i.succ := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_castSucc,Fin.val_succ,
        Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
    have hstep : (e.anchor.symm i.succ).val=
        ((e.anchor.symm i.castSucc).val+(n+1)-1)%(n+1) := by
      rw [← hnext,e.inverse_anchor_next_reflected he,previous_val hn]
    rw [hstep,ih]
    simp only [Fin.val_castSucc,Fin.val_succ]
    have hi := i.isLt
    rcases hn with ⟨hl,hu⟩
    interval_cases n <;> omega

def sourceIndex (j : ℤ) : ℤ :=
  if e.reflected then (e.cut : ℤ)-j else (e.cut : ℤ)+j

theorem inverse_anchor_val (hn : 11 ≤ n ∧ n ≤ 13) (j : Fin (n+1)) :
    (e.anchor.symm j).val=((e.sourceIndex j.val)%(n+1 : ℕ)).toNat := by
  have hcut := e.cut_lt
  have hj := j.isLt
  cases he : e.reflected with
  | false =>
      have h := e.inverse_anchor_val_forward hn he j
      simp only [sourceIndex,he,Bool.false_eq_true,ite_false]
      rcases hn with ⟨hl,hu⟩
      interval_cases n <;> omega
  | true =>
      have h := e.inverse_anchor_val_reflected hn he j
      simp only [sourceIndex,he,ite_true]
      rcases hn with ⟨hl,hu⟩
      interval_cases n <;> omega

/-- Exact equality of the original unit-circle point with the signed
integer lift selected by the inverse anchor permutation. -/
theorem inverse_anchor_lift (hn : 11 ≤ n ∧ n ≤ 13)
    (u : Fin n → ℝ) (j : Fin (n+1)) :
    boundaryPoint (lift u (e.sourceIndex j.val))=
      boundaryPoint (fullAngle u (e.anchor.symm j)) := by
  rw [boundary_lift,← e.inverse_anchor_val hn j,phase_fin]

def transportedValue (u : Fin n → ℝ) (j : ℤ) : ℝ :=
  if e.reflected then lift u e.cut-lift u ((e.cut : ℤ)-j)
  else lift u ((e.cut : ℤ)+j)-lift u e.cut

@[simp] theorem transportedValue_zero (u : Fin n → ℝ) : e.transportedValue u 0=0 := by
  cases he : e.reflected <;> simp [transportedValue,he]

theorem transportedValue_mono (hn : 11 ≤ n ∧ n ≤ 13)
    {u : Fin n → ℝ} (hu : OrderedAngles u) : Monotone (e.transportedValue u) := by
  intro a b hab
  cases he : e.reflected with
  | false =>
      have h := lift_mono u hn hu (show (e.cut : ℤ)+a ≤ (e.cut : ℤ)+b by omega)
      simp only [transportedValue,he,Bool.false_eq_true,ite_false]
      linarith
  | true =>
      have h := lift_mono u hn hu (show (e.cut : ℤ)-b ≤ (e.cut : ℤ)-a by omega)
      simp only [transportedValue,he,ite_true]
      linarith

theorem transportedValue_period (hn : 11 ≤ n ∧ n ≤ 13) (u : Fin n → ℝ) :
    e.transportedValue u (n+1 : ℕ)=1 := by
  cases he : e.reflected with
  | false =>
      have h := lift_period u hn (e.cut : ℤ)
      simp only [transportedValue,he,Bool.false_eq_true,ite_false]
      linarith
  | true =>
      have h := lift_period u hn ((e.cut : ℤ)-(n+1 : ℕ))
      have hindex : (e.cut : ℤ)-(n+1 : ℕ)+(n+1 : ℕ)=e.cut := by omega
      rw [hindex] at h
      simp only [transportedValue,he,ite_true]
      linarith

theorem transportedValue_step (hn : 11 ≤ n ∧ n ≤ 13)
    {u : Fin n → ℝ} (hu : OrderedAngles u) (j : ℤ) :
    0 ≤ e.transportedValue u (j+1)-e.transportedValue u j ∧
      e.transportedValue u (j+1)-e.transportedValue u j ≤ arcUpper := by
  cases he : e.reflected with
  | false =>
      have h := lift_step u hn hu ((e.cut : ℤ)+j)
      have hindex : (e.cut : ℤ)+(j+1)=(e.cut : ℤ)+j+1 := by omega
      simp only [transportedValue,he,Bool.false_eq_true,ite_false,hindex]
      constructor <;> linarith [h.1,h.2]
  | true =>
      have h := lift_step u hn hu ((e.cut : ℤ)-(j+1))
      have hindex : (e.cut : ℤ)-(j+1)+1=(e.cut : ℤ)-j := by omega
      rw [hindex] at h
      simp only [transportedValue,he,ite_true]
      constructor <;> linarith [h.1,h.2]

def transportedAngles (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => e.transportedValue u ((i.val : ℤ)+1)

theorem full_transportedAngles (u : Fin n → ℝ) (i : Fin (n+1)) :
    fullAngle (e.transportedAngles u) i=e.transportedValue u i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [fullAngle]
  · simp [fullAngle,transportedAngles]

theorem transportedAngles_ordered (hn : 11 ≤ n ∧ n ≤ 13)
    {u : Fin n → ℝ} (hu : OrderedAngles u) : OrderedAngles (e.transportedAngles u) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    rw [e.full_transportedAngles,e.full_transportedAngles]
    apply e.transportedValue_mono hn hu
    change i.val ≤ j.val at hij
    exact_mod_cast hij
  · rw [e.full_transportedAngles]
    have h := e.transportedValue_mono hn hu (show (n : ℤ) ≤ (n+1 : ℕ) by omega)
    rw [e.transportedValue_period hn u] at h
    exact h
  · intro i
    rw [e.full_transportedAngles,e.full_transportedAngles]
    simpa using (e.transportedValue_step hn hu (i.val : ℤ)).2
  · rw [e.full_transportedAngles]
    have h := (e.transportedValue_step hn hu (n : ℤ)).2
    have hperiod := e.transportedValue_period hn u
    have hcast : (n : ℤ)+1=((n+1 : ℕ) : ℤ) := by omega
    rw [hcast,hperiod] at h
    exact h

def transportedRealization {r : ℝ} (x : OrderedRealization S r) : Realization T r :=
  let y := e.transport x.realization
  let a := lift x.angles e.cut
  if e.reflected then y.reflect.rotate (turnRotation (-a)) else y.rotate (turnRotation a)

theorem transportedRealization_anchors (hn : 11 ≤ n ∧ n ≤ 13)
    {r : ℝ} (x : OrderedRealization S r) (j : Fin (n+1)) :
    (e.transportedRealization x).anchor j=
      boundaryPoint (fullAngle (e.transportedAngles x.angles) j) := by
  rw [e.full_transportedAngles]
  cases he : e.reflected with
  | false =>
      simp only [transportedRealization,he,Bool.false_eq_true,ite_false]
      change (turnRotation (lift x.angles e.cut)).apply
        (x.realization.anchor (e.anchor.symm j))=boundaryPoint (e.transportedValue x.angles j.val)
      rw [x.anchors,← e.inverse_anchor_lift hn x.angles j,turnRotation_boundaryPoint]
      simp only [sourceIndex,transportedValue,he,Bool.false_eq_true,ite_false]
  | true =>
      simp only [transportedRealization,he,ite_true]
      change (turnRotation (-lift x.angles e.cut)).apply
        (mirror (x.realization.anchor (e.anchor.symm j)))=
          boundaryPoint (e.transportedValue x.angles j.val)
      rw [x.anchors,← e.inverse_anchor_lift hn x.angles j,mirror_boundaryPoint,turnRotation_boundaryPoint]
      simp only [sourceIndex,transportedValue,he,ite_true]
      congr 1
      ring

/-- Full normalized ordered transport, including all centers, every common
face witness, and both rods of every handoff anchor. -/
def transportOrdered (hn : 11 ≤ n ∧ n ≤ 13) {r : ℝ}
    (x : OrderedRealization S r) : OrderedRealization T r where
  realization := e.transportedRealization x
  angles := e.transportedAngles x.angles
  ordered := e.transportedAngles_ordered hn x.ordered
  anchors := e.transportedRealization_anchors hn x

/-- Both normalizing motions fix the origin and preserve the distance of
every original center from it. This carries the same origin-serving disk
through a cyclic cut or reflection. -/
theorem transportOrdered_center_length (hn : 11 ≤ n ∧ n ≤ 13) {r : ℝ}
    (x : OrderedRealization S r) (j : Fin 20) :
    length ((e.transportOrdered hn x).realization.center j)=
      length (x.realization.center (e.center.symm j)) := by
  cases he : e.reflected <;>
    simp [transportOrdered,transportedRealization,he,DiskCovering.N20.Lower.Classification.LiteralTransport.Realization.rotate,DiskCovering.N20.Lower.Classification.LiteralTransport.Realization.reflect,
      transport,length,Geometry.Basic.Rotation.sqNorm_apply,mirror_sqNorm]

include e in
theorem transportOrdered_nonempty (hn : 11 ≤ n ∧ n ≤ 13) {r : ℝ}
    (x : OrderedRealization S r) : Nonempty (OrderedRealization T r) :=
  ⟨e.transportOrdered hn x⟩

end
end DiskCovering.N20.Lower.Classification.LiteralTransport.Binding
