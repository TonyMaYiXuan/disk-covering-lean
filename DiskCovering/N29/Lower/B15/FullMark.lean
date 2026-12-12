module

public import DiskCovering.N29.Lower.B15.FullCuts
meta import DiskCovering.N29.Lower.B15.FullCuts

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open Geometry.Basic (length)
open scoped Fin.NatCast Classical BigOperators
variable {m : ℕ} [NeZero m]

def prefixCheck (m : ℕ) [NeZero m] := ∀ (a : Fin m) (b : Bool),
  (∀ j : Fin (m+1),travel a ((walk a b m).take j.val)=some (point a b j.val)) ∧
  (∀ j : Fin m,(walk a b m)[j.val]?=some (edge a b j.val) ∧
    ({edge a b j.val,edge a b j.val+1}:Finset (Fin m))={point a b j.val,point a b (j+1).val})
instance (m : ℕ) [NeZero m] : Decidable (prefixCheck m) := by unfold prefixCheck;infer_instance
set_option maxHeartbeats 0 in
theorem versions : prefixCheck 10 ∧ prefixCheck 11 ∧ prefixCheck 12 := by native_decide

structure Course (T : Frame m) where
  localSteps : Local T
  start : O
  flip : Bool
  last : cursor localSteps start 15=m
  proper : ∀ i : O,cursor localSteps start i.val<m
  sides : ∀ i : O,T.side (start+i)=point (T.side start) flip (cursor localSteps start i.val)
  switches : ∀ j : Fin m,T.port (edge (T.side start) flip j.val)=start+(before (cursor localSteps start) (j.val+1):O)
  pairs : ∀ j : Fin m,({edge (T.side start) flip j.val,edge (T.side start) flip j.val+1}:Finset (Fin m))=
    {point (T.side start) flip j.val,point (T.side start) flip (j+1).val}

theorem course (size : m=10 ∨ m=11 ∨ m=12) (T : Frame m) (even : Balanced T) : Nonempty (Course T) := by
  obtain ⟨L⟩ := «local» size T even
  let s := T.port 0
  let a := T.side s
  obtain ⟨b,walked⟩ := tour size T L s
  have guard : prefixCheck m := by
    rcases size with h|h|h
    · subst m;exact versions.1
    · subst m;exact versions.2.1
    · subst m;exact versions.2.2
  obtain ⟨nodes,edges⟩ := guard a b
  have len : (walk a b m).length=m := by simp [walk]
  have endPt : cursor L s 15=m := (congrArg List.length walked).trans len
  have val (i : O) : (i.val:O)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have strict (i : O) : cursor L s i.val<m := by
    have next := advance L s 14
    change cursor L s 15=cursor L s 14+(L.tokens (s+14+1)).length at next
    rw [endPt,(by decide : ∀ t:O,t+14+1=t) s] at next
    have used : (L.tokens s).count 0=1 := by rw [L.paid];simp [s]
    have has := List.count_le_length (a:=(0:Fin m)) (l:=L.tokens s)
    have prior := monotone L s (show i.val≤14 by omega)
    omega
  refine ⟨⟨L,s,b,endPt,strict,?_,?_,fun j => (edges j).2⟩⟩
  · intro i
    let l := readSlots s L.tokens i.val
    obtain ⟨post,eq⟩ := extend L s i.val (15-i.val)
    rw [show i.val+(15-i.val)=15 by omega,walked] at eq
    have part : walk a b m=l++post := eq
    have sz : l.length<m+1 := Nat.lt_succ_of_lt (strict i)
    have p := nodes ⟨l.length,sz⟩
    rw [show (walk a b m).take l.length=l by simp [part]] at p
    have got := read_end s L.tokens T.side L.path i.val
    rw [val] at got
    exact Option.some.inj (got.symm.trans p)
  · intro j
    obtain ⟨k,t,atEnd,atTurn,bound⟩ := change_at L s endPt j
    let u := s+k+1
    let l := readSlots s L.tokens k.val
    obtain ⟨post,eq⟩ := extend L s (k.val+1) (15-(k.val+1))
    rw [show k.val+1+(15-(k.val+1))=15 by omega,walked] at eq
    have segment : readSlots s L.tokens (k.val+1)=l++L.tokens u := by simp only [l,u,readSlots,val]
    rw [segment] at eq
    let e := (L.tokens u)[t]'bound
    have h : (L.tokens u)[t]?=some e := List.getElem?_eq_getElem bound
    have idx : l.length+t=j.val := atTurn
    have atEdge : (walk a b m)[j.val]?=some e := by
      rw [eq,←idx,List.append_assoc,List.getElem?_append_right (by omega),
          show l.length+t-l.length=t by omega,List.getElem?_append_left bound,h]
    have eEq : edge a b j.val=e := Option.some.inj ((edges j).1.symm.trans atEdge)
    have used : (L.tokens u).count e≠0 := fun zero => List.count_eq_zero.mp zero (List.mem_of_getElem? h)
    have src : T.port e=u := by
      by_contra ne
      exact used (by simp [L.paid,ne])
    rw [eEq,src,atEnd,Nat.cast_succ,val]
    change s+k+1=s+(k+1)
    abel

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
