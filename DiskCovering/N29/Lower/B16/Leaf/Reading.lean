module

public import DiskCovering.N29.Lower.B16.Leaf.Tour
meta import DiskCovering.N29.Lower.B16.Leaf.Tour

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators Fin.NatCast
noncomputable section

abbrev Run := Fin 11

/-- Eleven positions in the original bridge_ring.WALK, containing the two distinct
occurrences of the parent and the single occurrence of its attached leaf. -/
def walk : Run→Small := ![0,9,0,1,2,3,4,5,6,7,8]
def site (back : Bool) (i : Small) : Small :=
  if i=9 then 9 else if back then shell (-((i.val:ℕ):Fin 9)) else i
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

private theorem at_vertex : ∀ b (j : Fin 12),
    travel 9 ((tour b).take j.val)=some (site b (walk (pos j.val))) := by native_decide
private theorem oriented_edge : ∀ b (j : Run) (e : Small),(tour b)[j.val]?=some e →
    (if e=9 then ({site b (walk (pos j.val)),site b (walk (pos (j.val+1)))}:Finset Small)={9,0}
      else ({site b (walk (pos j.val)),site b (walk (pos (j.val+1)))}:Finset Small)=
        {shell ((e.val:ℕ):Fin 9),shell (((e.val:ℕ):Fin 9)+1)}) := by native_decide
private theorem order (i : Slot) : ((i.val:ℕ):Slot)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

structure Reading (T : Frame) (L : LocalReplay T) (b : Bool) : Prop where
  total : cursor T L 16=11
  length : (∑ j,word T L j)=16
  leaf : 2≤word T L 1
  sides : ∀ i,T.side (origin T i)=site b (walk (group T L i))
  transitions : ∀ (i : Slot) (j : ℕ),j<(L.word (origin T i+1)).length →
    let l := cursor T L i.val+j
    let k := origin T i+1
    ∃ e : Small,(tour b)[l]?=some e ∧
      (if e=9 then bridgeAt T k=true else T.support ((e.val:ℕ):Fin 9)=k) ∧
      (if e=9 then ({site b (walk (pos l)),site b (walk (pos (l+1)))}:Finset Small)={9,0}
       else ({site b (walk (pos l)),site b (walk (pos (l+1)))}:Finset Small)=
          {shell ((e.val:ℕ):Fin 9),shell (((e.val:ℕ):Fin 9)+1)})

theorem read (T : Frame) (L : LocalReplay T) (width : 2≤T.width.val) (b : Bool)
    (whole : prefixWalk T L 16=tour b) (leaf : ∀ i,T.side i=9 ↔ i∈innerPairs (window T.first T.width.val)) :
    Reading T L b := by
  have sz : (tour b).length=11 := by cases b <;> rfl
  have length : cursor T L 16=11 := (congrArg List.length whole).trans sz
  have total := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
    (f:=group T L) (fun i _ => Finset.mem_univ _)
  have first : T.side T.first=9 := (leaf _).mpr ((by native_decide :
      ∀ (i : Slot) (m : Fin 6),2≤m.val → i∈innerPairs (window i m.val)) _ _ width)
  have sides (i : Slot) : T.side (origin T i)=site b (walk (group T L i)) := by
    let l := prefixWalk T L i.val
    obtain ⟨t,eq⟩ := prefix_append T L i.val (16-i.val)
    rw [show i.val+(16-i.val)=16 by omega,whole] at eq
    have split : tour b=l++t := eq
    have lt : l.length<12 := by have h := congrArg List.length split;rw [sz,List.length_append] at h;omega
    have «prefix» := at_vertex b ⟨l.length,lt⟩
    have small : (tour b).take l.length=l := by simp [split]
    rw [small] at «prefix»
    have actual := prefix_end T L i.val
    rw [first,order] at actual
    exact Option.some.inj (actual.symm.trans «prefix»)
  have map : ∀ i,group T L i=1 ↔ origin T i∈innerPairs (window T.first T.width.val) := by
    intro i
    rw [←leaf,sides]
    exact (by decide +kernel : ∀ (j : Run) b,j=1 ↔ site b (walk j)=9) _ _
  have card : word T L 1=(innerPairs (window T.first T.width.val)).card := by
    have mem : Finset.univ.filter (fun k => group T L k=1)=
        (innerPairs (window T.first T.width.val)).map (Equiv.addLeft T.first).symm.toEmbedding := by
      ext i
      simp [map,origin,Equiv.addLeft]
    simp [word,mem]
  refine ⟨length,by simpa [word] using total.symm,?_,sides,?_⟩
  · rw [card]
    exact (by native_decide : ∀ (i : Slot) (m : Fin 6),2≤m.val → 2≤(innerPairs (window i m.val)).card) _ _ width
  · intro i j bound
    let k := origin T i+1
    let l := prefixWalk T L i.val
    obtain ⟨post,h⟩ := prefix_append T L (i.val+1) (16-(i.val+1))
    rw [show i.val+1+(16-(i.val+1))=16 by omega,whole] at h
    have atS : prefixWalk T L (i.val+1)=l++L.word k := by
      change l++L.word (T.first+(i.val:Slot)+1)=_
      rw [order]
      rfl
    have part : tour b=l++L.word k++post := by rw [atS] at h;exact h
    have small := congrArg List.length part
    rw [sz,List.length_append,List.length_append] at small
    have lt : l.length+j<11 := by change j<(L.word k).length at bound;omega
    obtain ⟨e,hit⟩ : ∃ e,(L.word k)[j]?=some e := ⟨(L.word k)[j],by simp [k,bound]⟩
    have located : (tour b)[l.length+j]?=some e := by
      rw [part,List.append_assoc,List.getElem?_append_right (by omega),
        show l.length+j-l.length=j by omega,List.getElem?_append_left bound,hit]
    refine ⟨e,located,?_,oriented_edge b ⟨l.length+j,lt⟩ e located⟩
    have used : (L.word k).count e≠0 := fun z => List.count_eq_zero.mp z (List.mem_of_getElem? hit)
    change if e=9 then bridgeAt T k=true else T.support (e.val:Fin 9)=k
    by_cases h : e=9
    · rw [ite_eq_left h]
      rw [h,L.bridgeCount] at used
      by_contra nz
      simp [nz] at used
    · rw [ite_eq_right h]
      obtain ⟨s,es⟩ := (by decide : ∀ e : Small,e≠9 → ∃ s : Fin 9,e=shell s) e h
      rw [es,L.shellCount] at used
      have support : T.support s=k := by by_contra nz;simp [nz] at used
      rw [es,show ((shell s).val:Fin 9)=s from Fin.ext (Nat.mod_eq_of_lt s.isLt)]
      exact support

def ordinary (e : Fin 8) : Run := ⟨e.val+3,by omega⟩
def vertex (b : Bool) (e : Fin 8) : Fin 9 := if b then -((e.val+1:ℕ):Fin 9) else ((e.val+1:ℕ):Fin 9)

private theorem unsupported (T : Frame) (hw : 2≤T.width.val) (bal : Balanced T)
    (j : Fin 9) (nz : j≠0) (miss : ∀ k,T.side k≠shell j) : T.support (j-1)=T.support j := by
  let k := T.support j
  have even := bal (shell j) k
  rw [←degree_eq T hw] at even
  have sj (a b : Fin 9) : shell a=shell b ↔ a=b := ⟨fun h => Fin.ext (congrArg (fun s : Small => s.val) h),congrArg shell⟩
  by_contra ne
  have count (a : Fin 9) : (if a∈fiber T k ∧ (shell j=shell a ∨ shell j=shell (a+1)) then 1 else (0:ℕ))=
      if a=j then 1 else 0 := by
    by_cases eq : a=j
    · subst a;simp [fiber,k]
    · have fail : ¬(a∈fiber T k ∧ (j=a ∨ j=a+1)) := by
        rintro ⟨ha,left|right⟩
        · exact eq left.symm
        · have prev : j-1=a := by rw [right];abel
          exact ne (prev.symm ▸ (Finset.mem_filter.mp ha).2)
      simp only [sj,fail,eq,ite_false]
  have special := (by decide : ∀ j : Fin 9,j≠0 → shell j≠0 ∧ shell j≠9) j nz
  simp [degree,count,bits,special,miss] at even

/-- Injectivity of the nine actual supporters forces every ordinary
shell occurrence to receive a positive SOO count. The two parent
occurrences are allowed to be empty and remain distinct addresses. -/
theorem positive (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b)
    (hw : 2≤T.width.val) (bal : Balanced T) (inj : Function.Injective T.support) :
    ∀ e : Fin 8,0<word T L (ordinary e) := by
  have collide (e : Fin 8) (zero : word T L (ordinary e)=0) :
      T.support (vertex b e-1)=T.support (vertex b e) := by
    apply unsupported T hw bal _ ((by decide +kernel : ∀ b e,vertex b e≠0) _ _)
    intro k hit
    let i := k-T.first
    have pos : origin T i=k := by dsimp [origin,i];abel
    have seen : site b (walk (group T L i))=shell (vertex b e) := by rw [←R.sides,pos];exact hit
    have named := (by decide +kernel : ∀ b e j,site b (walk j)=shell (vertex b e) → j=ordinary e) b e _ seen
    have positive : 0<word T L (ordinary e) :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,named⟩⟩
    omega
  intro e
  by_contra! low
  have equality := inj (collide e (by omega))
  exact ((by decide : ∀ i : Fin 9,i-1≠i) _) equality

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
