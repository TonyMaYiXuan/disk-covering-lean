module

public import DiskCovering.N29.Lower.B15.Bridge.SpokeTour
meta import DiskCovering.N29.Lower.B15.Bridge.SpokeTour

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical Fin.NatCast
noncomputable section

abbrev Run := Fin 12

/-- Twelve positions in the original B15 verify_bridge_leaf.WALK, containing the two distinct
occurrences of the parent and the single occurrence of its attached leaf. -/
def walk : Run→Small := ![0,10,0,1,2,3,4,5,6,7,8,9]
def site (back : Bool) (i : Small) : Small :=
  if i=10 then 10 else if back then shell (-((i.val:ℕ):Fin 10)) else i
def tour (back : Bool) := if back then negativeTour else positiveTour
def pos (m : ℕ) : Run := ((m+1:ℕ):Run)
def cursor (T : Frame) (L : LocalReplay T) (m : ℕ) := (prefixWalk T L m).length
def origin (T : Frame) (i : Slot) := T.first+i
def group (T : Frame) (L : LocalReplay T) (i : Slot) := pos (cursor T L i.val)
def word (T : Frame) (L : LocalReplay T) (j : Run) := (Finset.univ.filter (fun k => group T L k=j)).card

private theorem prefix_append (T : Frame) (L : LocalReplay T) (i n : ℕ) :
    ∃ t,prefixWalk T L (i+n)=prefixWalk T L i++t := by
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨t,eq⟩ := ih
    refine ⟨t++L.word (T.first+((i+n:ℕ):Slot)+1),?_⟩
    rw [Nat.add_succ]
    change prefixWalk T L (i+n)++L.word (T.first+((i+n:ℕ):Slot)+1)=_
    rw [eq,List.append_assoc]

private theorem at_vertex : ∀ b (j : Fin 13),
    travel 10 ((tour b).take j.val)=some (site b (walk (pos j.val))) := by native_decide
private theorem oriented_edge : ∀ b (j : Run) (e : Small),(tour b)[j.val]?=some e →
    (if e=10 then ({site b (walk (pos j.val)),site b (walk (pos (j.val+1)))}:Finset Small)={10,0}
      else ({site b (walk (pos j.val)),site b (walk (pos (j.val+1)))}:Finset Small)=
        {shell ((e.val:ℕ):Fin 10),shell (((e.val:ℕ):Fin 10)+1)}) := by native_decide
private theorem order (i : Slot) : ((i.val:ℕ):Slot)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

structure Reading (T : Frame) (L : LocalReplay T) (b : Bool) : Prop where
  total : cursor T L 15=12
  length : (∑ j,word T L j)=15
  leaf : word T L 1=2
  sides : ∀ i,T.side (origin T i)=site b (walk (group T L i))
  transitions : ∀ (i : Slot) (j : ℕ),j<(L.word (origin T i+1)).length →
    let l := cursor T L i.val+j
    let k := origin T i+1
    ∃ e : Small,(tour b)[l]?=some e ∧
      (if e=10 then bridgeAt T k=true else T.support ((e.val:ℕ):Fin 10)=k) ∧
      (if e=10 then ({site b (walk (pos l)),site b (walk (pos (l+1)))}:Finset Small)={10,0}
       else ({site b (walk (pos l)),site b (walk (pos (l+1)))}:Finset Small)=
          {shell ((e.val:ℕ):Fin 10),shell (((e.val:ℕ):Fin 10)+1)})

theorem read (T : Frame) (L : LocalReplay T) (b : Bool)
    (whole : prefixWalk T L 15=tour b) (leaf : ∀ i,T.side i=10 ↔ i=T.first ∨ i=T.first+1) :
    Reading T L b := by
  have sz : (tour b).length=12 := by cases b <;> rfl
  have length : cursor T L 15=12 := (congrArg List.length whole).trans sz
  have total := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
    (f:=group T L) (fun i _ => Finset.mem_univ _)
  have first : T.side T.first=10 := (leaf _).mpr (Or.inl rfl)
  have sides (i : Slot) : T.side (origin T i)=site b (walk (group T L i)) := by
    let l := prefixWalk T L i.val
    obtain ⟨t,eq⟩ := prefix_append T L i.val (15-i.val)
    rw [show i.val+(15-i.val)=15 by omega,whole] at eq
    have split : tour b=l++t := eq
    have lt : l.length<13 := by have h := congrArg List.length split;rw [sz,List.length_append] at h;omega
    have «prefix» := at_vertex b ⟨l.length,lt⟩
    have small : (tour b).take l.length=l := by simp [split]
    rw [small] at «prefix»
    have actual := prefix_end T L i.val
    rw [first,order] at actual
    exact Option.some.inj (actual.symm.trans «prefix»)
  have pair (i : Slot) : group T L i=1 ↔ origin T i=T.first ∨ origin T i=T.first+1 := by
    rw [←leaf,sides]
    exact (by decide +kernel : ∀ (j : Run) b,j=1 ↔ site b (walk j)=10) _ _
  have pairCount : word T L 1=2 := by
    have eq : Finset.univ.filter (fun k => group T L k=1)=({0,1}:Finset Slot) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,pair]
      exact (by decide : ∀ s k : Slot,s+k=s ∨ s+k=s+1 ↔ k=0 ∨ k=1) T.first i
    rw [word,eq];decide
  refine ⟨length,by simpa [word] using total.symm,pairCount,sides,?_⟩
  intro i j bound
  let k := origin T i+1
  let l := prefixWalk T L i.val
  obtain ⟨post,h⟩ := prefix_append T L (i.val+1) (15-(i.val+1))
  rw [show i.val+1+(15-(i.val+1))=15 by omega,whole] at h
  have atS : prefixWalk T L (i.val+1)=l++L.word k := by
    change l++L.word (T.first+(i.val:Slot)+1)=_
    rw [order]
    rfl
  have part : tour b=l++L.word k++post := by rw [atS] at h;exact h
  have small := congrArg List.length part
  rw [sz,List.length_append,List.length_append] at small
  have lt : l.length+j<12 := by change j<(L.word k).length at bound;omega
  obtain ⟨e,hit⟩ : ∃ e,(L.word k)[j]?=some e := ⟨(L.word k)[j],by simp [k,bound]⟩
  have located : (tour b)[l.length+j]?=some e := by
    rw [part,List.append_assoc,List.getElem?_append_right (by omega),
      show l.length+j-l.length=j by omega,List.getElem?_append_left bound,hit]
  refine ⟨e,located,?_,oriented_edge b ⟨l.length+j,lt⟩ e located⟩
  have used : (L.word k).count e≠0 := fun z => List.count_eq_zero.mp z (List.mem_of_getElem? hit)
  change if e=10 then bridgeAt T k=true else T.support (e.val:Fin 10)=k
  by_cases h : e=10
  · rw [ite_eq_left h]
    rw [h,L.bridgeCount] at used
    by_contra nz
    simp [nz] at used
  · rw [ite_eq_right h]
    obtain ⟨s,es⟩ := (by decide : ∀ e : Small,e≠10 → ∃ s : Fin 10,e=shell s) e h
    rw [es,L.shellCount] at used
    have support : T.support s=k := by by_contra nz;simp [nz] at used
    rw [es,show ((shell s).val:Fin 10)=s from Fin.ext (Nat.mod_eq_of_lt s.isLt)]
    exact support

theorem cap_word (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b)
    (sideCount : ∀ s,(Finset.univ.filter (fun i => T.side i=s)).card≤2) (m : Run) : word T L m≤2 := by
  let S := Finset.univ.filter (fun i => group T L i=m)
  let A := Finset.univ.filter (fun i => T.side i=site b (walk m))
  have sub : S.image (origin T)⊆A := by
    intro i h;obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(R.sides k).trans (congrArg (fun j => site b (walk j)) (Finset.mem_filter.mp hk).2)⟩
  have le := (Finset.card_le_card sub).trans (sideCount _)
  rw [Finset.card_image_of_injective _ (show Function.Injective (origin T) from fun i j eq => add_left_cancel eq)] at le
  exact le

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook
