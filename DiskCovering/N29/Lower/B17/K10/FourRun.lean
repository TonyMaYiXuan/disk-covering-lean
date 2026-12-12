module

public import DiskCovering.N29.Lower.B17.K10.FanEndpoints
meta import DiskCovering.N29.Lower.B17.K10.FanEndpoints

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Central.Classification.SeventeenCentral Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

def four (S : Finset Slot) (a : Slot) : Finset Slot :=
  let f:=K11.Classification.SeventeenEleven.Ear.Many.next S
  {a,f a,f (f a),f (f (f a))}

private theorem typed : ∀ e a : Slot,
    let f:=K11.Classification.SeventeenEleven.Ear.Many.next {e}
    a≠f a ∧ a≠f (f a) ∧ a≠f (f (f a)) ∧ f a≠f (f a) ∧ f a≠f (f (f a)) ∧ f (f a)≠f (f (f a)) := by native_decide

theorem no_four (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ\positiveOwners d)
    (C : Central.Classification.SeventeenCentral.Annular.Chart D Q hb M.covering) (single : (origins D hb).card=1) (a : Slot) (z : Fin n)
    (hit : ∀ i∈four (origins D hb) a,i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) ∧ C.ears.w i=z) : False := by
  let S:=origins D hb;let K:=K11.Classification.SeventeenEleven.Ear.Many.kept S;let H:=four S a;let f:=K11.Classification.SeventeenEleven.Ear.Many.next S
  obtain ⟨e,one⟩:=Finset.card_eq_one.mp single
  have cardK:=K11.Classification.SeventeenEleven.Ear.Many.size S
  have distinct := typed e a
  rw [←one] at distinct
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=distinct
  have sub : H⊆K:=fun i m=>(hit i m).1
  have first : a ∉ ({f a,f (f a),f (f (f a))} : Finset Slot) := by
    simp [show a ≠ f a from ab,show a ≠ f (f a) from ac,show a ≠ f (f (f a)) from ad]
  have second : f a ∉ ({f (f a),f (f (f a))} : Finset Slot) := by
    simp [show f a ≠ f (f a) from bc,show f a ≠ f (f (f a)) from bd]
  have third : f (f a) ∉ ({f (f (f a))} : Finset Slot) := by
    exact Finset.notMem_singleton.mpr cd
  have c4 : H.card=4 := by
    change ({a,f a,f (f a),f (f (f a))} : Finset Slot).card = 4
    rw [Finset.card_insert_of_notMem first,Finset.card_insert_of_notMem second,
      Finset.card_insert_of_notMem third,Finset.card_singleton]
  have t : (K\H).card=12 := by
    have h := Finset.card_sdiff_add_card_eq_card sub
    change K.card+S.card=17 at cardK
    change S.card = 1 at single
    omega
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let debitAt:=debit D hb C.ears T
  have all:=global M A hn coarse cap full C T pos
  have ma : a∈H:=Finset.mem_insert_self _ _
  obtain ⟨G,edge⟩:=fixed_shell M coarse cap C T pos z ⟨a,(hit a ma).1,(hit a ma).2⟩
  have «local» (i) (hi : i∈H) := edge i (hit i hi).1 (hit i hi).2
  have p0:=«local» a ma
  have p1:=«local» (f a) (by simp [H,f,four])
  have p2:=«local» (f (f a)) (by simp [H,f,four])
  have p3:=«local» (f (f (f a))) (by simp [H,f,four])
  have sum : (∑ i∈H,debitAt i)=G (f (f (f (f a))))-G a := by
    change (∑ i ∈ ({a,f a,f (f a),f (f (f a))} : Finset Slot), debitAt i) = _
    rw [Finset.sum_insert first,Finset.sum_insert second,Finset.sum_insert third,Finset.sum_singleton]
    rw [show debitAt a=_ from p0.1,show debitAt (f a)=_ from p1.1,
      show debitAt (f (f a))=_ from p2.1,show debitAt (f (f (f a)))=_ from p3.1];ring
  have lb : -(2*(366511/100000:ℝ))≤∑ i∈H,debitAt i:=by
    rw [sum];linarith only [(abs_le.mp p0.2.1).2,(abs_le.mp p3.2.2).1]
  let R:=K\H
  have step (i) (m : i∈R) : -(2317/1000:ℝ)-(if i=e then (187/50-2317/1000:ℝ) else 0)≤debitAt i := by
    have h:=(actual_step M coarse cap C.ears T pos i (Finset.mem_sdiff.mp m).1).le
    by_cases eq : i=e
    · subst i;norm_num [one,limit,debitAt] at h ⊢;exact h
    · norm_num [one,eq,limit,debitAt] at h ⊢;exact h
  have total:=Finset.sum_le_sum step
  have used : (∑ i∈R,if i=e then (187/50-2317/1000:ℝ) else 0)≤187/50-2317/1000:=by
    by_cases mem : e∈R <;> norm_num [mem]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at total
  change R.card=12 at t
  rw [t] at total
  have whole:=Finset.sum_sdiff (f:=debitAt) sub
  change (∑ i∈R,debitAt i)+(∑ i∈H,debitAt i)=∑ i∈K,debitAt i at whole
  change (∑ i∈K,debitAt i)+_≤_ at all
  linarith only [all,total,whole,used,lb,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
