module

public import DiskCovering.N29.Lower.B17.Central.AnnularCuts
meta import DiskCovering.N29.Lower.B17.Central.AnnularCuts

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators Fin.NatCast
noncomputable section
private theorem prefixes : ∀ (a : ShellSlot) (rev : Bool),
    (∀ j : Fin 11,travel a ((sequence a rev).take j.val)=some (spin a rev j.val)) ∧
    (∀ j : ShellSlot,(sequence a rev)[j.val]?=some (link a rev j.val) ∧
      ({link a rev j.val,link a rev j.val+1}:Finset ShellSlot)={spin a rev j.val,spin a rev (j+1).val}) := by native_decide

structure Course (S : Finset Slot) (F : Frame) where
  localSteps : LocalReplay S F
  start : Slot
  flip : Bool
  last : cursor localSteps start 17=10
  proper : ∀ i : Slot,cursor localSteps start i.val<10
  sides : ∀ i : Slot,side S F (start+i)=spin (side S F start) flip (cursor localSteps start i.val)
  switches : ∀ j : ShellSlot,F.port (link (side S F start) flip j.val)=start+(beforeCount (cursor localSteps start) (j.val+1):Slot)
  pairs : ∀ j : ShellSlot,({link (side S F start) flip j.val,link (side S F start) flip j.val+1}:Finset ShellSlot)=
    {spin (side S F start) flip j.val,spin (side S F start) flip (j+1).val}

theorem course {S : Finset Slot} {F : Frame} (L : LocalReplay S F) : Nonempty (Course S F) := by
  let s:=F.port 0
  let a:=side S F s
  obtain ⟨b,walked⟩:=oriented L s
  have guard:=prefixes
  obtain ⟨nodes,edges⟩ := guard a b
  have len : (sequence a b).length=10 := by cases b <;> simp [sequence,backward,forward]
  have endPt : cursor L s 17=10 := (congrArg List.length walked).trans len
  have val (i : Slot) : (i.val:Slot)=i := Fin.ext (by simp)
  have strict (i : Slot) : cursor L s i.val<10 := by
    have next := advance L s 16
    change cursor L s 17=cursor L s 16+(L.word (s+16+1)).length at next
    rw [endPt,(by decide : ∀ t:Slot,t+16+1=t) s] at next
    have used : (L.word s).count 0=1 := by rw [L.count];simp [s]
    have has := List.count_le_length (a:=(0:ShellSlot)) (l:=L.word s)
    have prior := monotone L s (show i.val≤16 by omega)
    omega
  refine ⟨⟨L,s,b,endPt,strict,?_,?_,fun j => (edges j).2⟩⟩
  · intro i
    let l := readSlots s L.word i.val
    obtain ⟨post,eq⟩ := extend L s i.val (17-i.val)
    rw [show i.val+(17-i.val)=17 by omega,walked] at eq
    have part : sequence a b=l++post := eq
    have sz : l.length<10+1 := Nat.lt_succ_of_lt (strict i)
    have p := nodes ⟨l.length,sz⟩
    rw [show (sequence a b).take l.length=l by simp [part]] at p
    have got := read_end L s i.val
    rw [val] at got
    exact Option.some.inj (got.symm.trans p)
  · intro j
    obtain ⟨k,t,atEnd,atTurn,bound⟩ := change_at L s endPt j
    let u := s+k+1
    let l := readSlots s L.word k.val
    obtain ⟨post,eq⟩ := extend L s (k.val+1) (17-(k.val+1))
    rw [show k.val+1+(17-(k.val+1))=17 by omega,walked] at eq
    have segment : readSlots s L.word (k.val+1)=l++L.word u := by simp only [l,u,readSlots,val]
    rw [segment] at eq
    let e := (L.word u)[t]'bound
    have h : (L.word u)[t]?=some e := by simp [e]
    have idx : l.length+t=j.val := atTurn
    have atEdge : (sequence a b)[j.val]?=some e := by
      rw [eq,←idx,List.append_assoc,List.getElem?_append_right (by omega),
          show l.length+t-l.length=t by omega,List.getElem?_append_left bound,h]
    have eEq : link a b j.val=e := Option.some.inj ((edges j).1.symm.trans atEdge)
    have used : (L.word u).count e≠0 := fun zero => List.count_eq_zero.mp zero (List.mem_of_getElem? h)
    have src : F.port e=u := by
      by_contra hne
      simp [L.count,hne] at used
    rw [eEq,src,atEnd,Nat.cast_add,Nat.cast_one,val]
    dsimp [u]
    abel

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
