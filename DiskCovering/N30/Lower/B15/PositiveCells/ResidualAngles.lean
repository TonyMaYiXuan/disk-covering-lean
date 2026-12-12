module

public import DiskCovering.N30.Lower.B15.PositiveCells.ReceiverExit
public import DiskCovering.N30.Lower.B15.Phases.Residuals
meta import DiskCovering.N30.Lower.B15.PositiveCells.ReceiverExit
meta import DiskCovering.N30.Lower.B15.Phases.Residuals

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (cross dot length sqNorm vsmul)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumStress DiskCovering.N30.Lower.B15.Annulus DiskCovering.Geometry.Wheel.PolarChordDistance
open Fin.NatCast
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

private theorem tight_cap (i : Fin (original M).val.B) : 2*assignedArc M i≤(DiskCovering.N30.Lower.B15.Phases.cap:ℝ) := by
  have accepted : Exact.Interval.RationalTrig.checkSinRadian (DiskCovering.N30.Lower.B15.Phases.cap/2) upperRadiusQ 1=true:=by native_decide
  have hsin:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ accepted).1
  have cs:=Real.arcsin_le_arcsin ((radius_bound M).le.trans hsin)
  rw [Real.arcsin_sin (by norm_num [DiskCovering.N30.Lower.B15.Phases.cap]; linarith [Real.pi_pos])
    (by norm_num [DiskCovering.N30.Lower.B15.Phases.cap]; linarith [Real.pi_gt_three])] at cs
  have h:=(assigned_budget M).2 i
  push_cast at cs
  linarith only [h.2,cs]

private theorem pin_trig (hB : M.diagram.B=15) (i : Fin (original M).val.B) :
    let p:=originalPin M i
    let q:=originalPin M ((original M).val.boundary.next i)
    dot p q=Real.cos (2*assignedArc M i) ∧ cross p q=Real.sin (2*assignedArc M i) := by
  have c:=assigned_cosine M i
  have s:=assigned_sine M hB i
  have hq:=sq_pos_of_pos (zero_lt_one.trans (admissible M).1)
  have rules (p q : Point) : dot (vsmul (Q M) p) (vsmul (Q M) q)=(Q M)^2*dot p q ∧
      cross (vsmul (Q M) p) (vsmul (Q M) q)=(Q M)^2*cross p q := by
    constructor <;> dsimp [dot,cross,vsmul] <;> ring
  change dot (vsmul (Q M) _) (vsmul (Q M) _)=(Q M)^2*_ at c
  change cross (vsmul (Q M) _) (vsmul (Q M) _)=(Q M)^2*_ at s
  rw [(rules _ _).1] at c
  rw [(rules _ _).2] at s
  exact ⟨mul_left_cancel₀ hq.ne' c,mul_left_cancel₀ hq.ne' s⟩

private theorem coordinates (p q : Point) {a d : ℝ} (hp : p=(Real.cos a,Real.sin a))
    (dot_angle : dot p q=Real.cos d) (cross_angle : cross p q=Real.sin d) :
    q=(Real.cos (a+d),Real.sin (a+d)) := by
  have unit : p.1^2+p.2^2=1:=by rw [hp];linarith only [Real.sin_sq_add_cos_sq a]
  have ux:=congrArg (fun s : ℝ=>s*q.1) unit
  have uy:=congrArg (fun s : ℝ=>s*q.2) unit
  have x:=congrArg Prod.fst hp
  have y:=congrArg Prod.snd hp
  change p.1=Real.cos a at x
  change p.2=Real.sin a at y
  apply Prod.ext <;> dsimp only [Prod.fst,Prod.snd]
  · rw [Real.cos_add,←x,←y,←dot_angle,←cross_angle];dsimp [dot,cross]
    nlinarith only [ux]
  · rw [Real.sin_add,←x,←y,←dot_angle,←cross_angle];dsimp [dot,cross]
    nlinarith only [uy]

/-- A single lift, including the closing sixteenth value, of the actual
switch positions at the limiting optimum. Reversal changes both the order
of the pins and the direction of the plane. -/
theorem lifted (hB : M.diagram.B=15) {I : Site→N M} {rev : Bool} (S : Pins M I rev) :
    ∃ t : Fin 16→ℝ,
      (∀ i,Z M rev I (DiskCovering.N30.Lower.B15.Phases.toSite i)=(Real.cos (t i.castSucc),Real.sin (t i.castSucc))) ∧
      t (Fin.last 15)-t 0=2*Real.pi ∧ ∀ i : Fin 15,t i.succ-t i.castSucc≤(DiskCovering.N30.Lower.B15.Phases.cap:ℝ) := by
  let k:=S.number
  let q (i : Fin 15):=reflect rev (originalPin M (k i))
  let g (i : Fin 15):=2*assignedArc M (k (if rev then DiskCovering.N30.Lower.B15.Annulus.next i else i))
  have step (i : Fin 15) : dot (q i) (q (DiskCovering.N30.Lower.B15.Annulus.next i))=Real.cos (g i) ∧
      cross (q i) (q (DiskCovering.N30.Lower.B15.Annulus.next i))=Real.sin (g i) := by
    cases rev with
    | false =>
      have e : k (DiskCovering.N30.Lower.B15.Annulus.next i)=(original M).val.boundary.next (k i):=S.order i
      simpa [q,g,e,reflect] using pin_trig M hB (k i)
    | true =>
      have e : (original M).val.boundary.next (k (DiskCovering.N30.Lower.B15.Annulus.next i))=k i:=S.order i
      have h:=pin_trig M hB (k (DiskCovering.N30.Lower.B15.Annulus.next i))
      rw [e] at h
      dsimp [q,g,reflect,dot,cross] at h ⊢
      constructor <;> linarith only [h.1,h.2]
  have wind : (∑ i,g i)=2*Real.pi:=by
    have small : ∀ i : Fin 15,DiskCovering.N30.Lower.B15.Annulus.next i=finRotate 15 i:=by decide +kernel
    cases rev <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,←Finset.mul_sum,small]
    · rw [Equiv.sum_comp k (assignedArc M),(assigned_budget M).1]
    · rw [Equiv.sum_comp (finRotate 15) (fun j=>assignedArc M (k j)),Equiv.sum_comp k (assignedArc M),(assigned_budget M).1]
  let a:=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (q 0)
  have unit : sqNorm (q 0)=1:=by cases rev <;> simpa [q,reflect,sqNorm] using pin_unit M (k 0)
  have one : length (q 0)=1:=by unfold length;rw [unit,Real.sqrt_one]
  have base : q 0=(Real.cos a,Real.sin a):=by
    have pr := DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep (q 0) (by rw [one];norm_num)
    simpa only [one,polarPoint,one_mul] using pr
  let h (j : ℕ):=a+∑ m∈Finset.range j,g (m:Fin 15)
  have add (j : ℕ) : h (j+1)=h j+g (j:Fin 15):=by simp only [h,Finset.sum_range_succ];ring
  have atPos (j : ℕ) : q (j:Fin 15)=(Real.cos (h j),Real.sin (h j)) := by
    induction j with
    | zero => simpa [h] using base
    | succ j ih =>
      have next : DiskCovering.N30.Lower.B15.Annulus.next (j:Fin 15)=((j+1:ℕ):Fin 15):=by simp [DiskCovering.N30.Lower.B15.Annulus.next]
      have s:=step (j:Fin 15)
      rw [next] at s
      rw [add]
      exact coordinates _ _ ih s.1 s.2
  refine ⟨fun j=>h j.val,?_,?_,?_⟩
  · intro i
    have same : DiskCovering.N30.Lower.B15.Annulus.anchor i=DiskCovering.N30.Lower.B15.Phases.toSite i:=Fin.ext (Nat.mod_eq_of_lt (by omega))
    change reflect rev (position M (I (DiskCovering.N30.Lower.B15.Phases.toSite i)))=_
    rw [←same,S.names]
    have eq : (i.val:Fin 15)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [eq,q,position,Fin.val_castSucc] using atPos i.val
  · have all : (∑ j∈Finset.range 15,g (j:Fin 15))=∑ i,g i:=by
      simpa using (Fin.sum_univ_eq_sum_range (fun j=>g (j:Fin 15)) 15).symm
    simpa [h,all] using wind
  · intro i
    change h (i.val+1)-h i.val≤_
    rw [add,add_sub_cancel_left]
    exact tight_cap M _

end
end DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
