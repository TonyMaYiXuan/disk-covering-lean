module

public import DiskCovering.N29.Lower.B18.RadialPorts

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports
open Geometry.Basic (length sqDist_eq)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

def capAt {n : ℕ} (o : Fin 9→Fin n) (i : Fin 9) := angleCap (decide (o i=o (finRotate 9 i)))
def capSum {n : ℕ} (o : Fin 9→Fin n) : ℝ := ∑ i,(capAt o i:ℝ)
def deficit {n : ℕ} (o : Fin 9→Fin n) := capSum o-2*Real.pi
def coordinate {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point) (i : Fin 9) :=
  ((capAt o i:ℝ)-turn w i)/deficit o

theorem simplex {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point)
    (wind : (∑ i,turn w i)=2*Real.pi) (caps : ∀ i,|turn w i|≤(capAt o i:ℝ)) :
    0<deficit o ∧ (∀ i,0≤coordinate o w i) ∧ (∑ i,coordinate o w i)=1 ∧
      ∀ i,turn w i=(capAt o i:ℝ)-deficit o*coordinate o w i := by
  have le (i) := (le_abs_self (turn w i)).trans (caps i)
  have bound : 2*Real.pi≤capSum o := wind ▸ Finset.sum_le_sum (s:=Finset.univ) (fun i _ => le i)
  let ticks (i : Fin 9) : ℕ := if o i=o (finRotate 9 i) then 5780 else 8192
  have exactTick (i) : (ticks i:ℝ)=10000*(capAt o i:ℝ) := by
    by_cases h : o i=o (finRotate 9 i)
    · simp only [ticks, capAt, angleCap, ite_eq_left h, decide_eq_true h]
      norm_num
    · simp only [ticks, capAt, angleCap, ite_eq_right h, decide_eq_false h]
      norm_num
  have sumTick : ((∑ i,ticks i : ℕ):ℝ)=10000*capSum o := by
    push_cast; simp_rw [exactTick]; exact (Finset.mul_sum ..).symm
  have nz : capSum o≠2*Real.pi := by
    intro h
    rw [h] at sumTick
    have lo : (62831:ℝ)<(∑ i,ticks i:ℕ) := by linarith only [sumTick,Real.pi_gt_d6]
    have hi : ((∑ i,ticks i:ℕ):ℝ)<62832 := by linarith only [sumTick,Real.pi_lt_d6]
    have lo' : 62831<∑ i,ticks i := by exact_mod_cast lo
    have hi' : (∑ i,ticks i)<62832 := by exact_mod_cast hi
    omega
  have dp : 0<deficit o := sub_pos.mpr (lt_of_le_of_ne bound nz.symm)
  refine ⟨dp,fun i => div_nonneg (sub_nonneg.mpr (le i)) dp.le,?_,fun i => ?_⟩
  · unfold coordinate; rw [←Finset.sum_div,Finset.sum_sub_distrib,wind]
    exact div_self dp.ne'
  · unfold coordinate; field_simp [dp.ne']; ring

def turnSum (w : Fin 9→Point) (i : Fin 9) (k : ℕ) := ∑ j∈Finset.range k,turn w (slot i j)

theorem lifted (w : Fin 9→Point) (hw : ∀ i,0<length (w i)) (i : Fin 9) (k : ℕ) :
    w (slot i k)=polarPoint (length (w (slot i k))) (Geometry.CentralPatch.DiskRayCone.phase (w i)+turnSum w i k) := by
  induction k with
  | zero => simpa [turnSum,slot_zero] using Geometry.CentralPatch.DiskRayCone.phase_rep _ (hw i)
  | succ k ih =>
    simpa only [turnSum,Finset.sum_range_succ,slot_succ,←add_assoc,turn] using
      Geometry.Basic.SignedAngle.second_endpoint_phase (hw (slot i k)) ih

theorem anchor_of_phase {p : Point} {φ : ℝ} (hp : 0<length p)
    (repr : p=polarPoint (length p) φ) : anchor p=polarPoint (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) φ := by
  have px : p.1=length p*Real.cos φ := congrArg Prod.fst repr
  have py : p.2=length p*Real.sin φ := congrArg Prod.snd repr
  apply Prod.ext
  · change ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)/length p)*p.1=(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*Real.cos φ
    rw [px]; field_simp [hp.ne']
  · change ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)/length p)*p.2=(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*Real.sin φ
    rw [py]; field_simp [hp.ne']

/-- Each actual condensed boundary chord is the cosine of the exact
consecutive physical witness turns derived from the same nine anchors. -/
theorem port_chord {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point) (hw : ∀ i,0<length (w i))
    (wind : (∑ i,turn w i)=2*Real.pi) (caps : ∀ i,|turn w i|≤(capAt o i:ℝ))
    (i : Fin 9) (k : ℕ) :
    sqDist (anchor (w i)) (anchor (w (slot i k))) =
      2*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)^2*(1-Real.cos ((∑ j∈Finset.range k,(capAt o (slot i j):ℝ))-
        deficit o*(∑ j∈Finset.range k,coordinate o w (slot i j)))) := by
  have e := (simplex o w wind caps).2.2.2
  have ang : turnSum w i k = (∑ j∈Finset.range k,(capAt o (slot i j):ℝ))-
      deficit o*(∑ j∈Finset.range k,coordinate o w (slot i j)) := by
    unfold turnSum; simp_rw [e]; rw [Finset.sum_sub_distrib,Finset.mul_sum]
  rw [←ang,anchor_of_phase (hw i) (Geometry.CentralPatch.DiskRayCone.phase_rep _ (hw i)),
    anchor_of_phase (hw _) (lifted w hw i k),sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,
    dot_polarPoint,add_sub_cancel_left]
  ring

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports
