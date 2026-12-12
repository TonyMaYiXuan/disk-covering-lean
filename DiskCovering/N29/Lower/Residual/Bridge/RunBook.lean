module

public import DiskCovering.N29.Lower.Residual.Bridge.Route
meta import DiskCovering.N29.Lower.Residual.Bridge.Route

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical
noncomputable section

abbrev Run := Fin 11

/-- Eleven positions in the original bridge_ring.WALK, containing the two distinct
occurrences of the parent and the single occurrence of its attached leaf. -/
def walk : Run→Small := ![0,9,0,1,2,3,4,5,6,7,8]
def site (back : Bool) (i : Small) : Small :=
  if i=9 then 9 else if back then shell (-(Fin.ofNat 9 i.val)) else i
def tour (back : Bool) := if back then negativeTour else positiveTour
def pos (m : ℕ) : Run := Fin.ofNat 11 (m+1)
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
    exact ⟨t++L.word (T.first+Fin.ofNat 17 (i+n)+1),by rw [Nat.add_succ,prefixWalk,readSlots,
      show readSlots T.first L.word (i+n)=prefixWalk T L (i+n) from rfl,eq,List.append_assoc]; rfl⟩

private theorem at_vertex : ∀ b (j : Fin 12),
    travel 9 ((tour b).take j.val)=some (site b (walk (pos j.val))) := by native_decide
private theorem oriented_edge : ∀ b (j : Run) (e : Small),(tour b)[j.val]?=some e →
    (if e=9 then ({site b (walk (pos j.val)),site b (walk (pos (j.val+1)))}:Finset Small)={9,0}
      else ({site b (walk (pos j.val)),site b (walk (pos (j.val+1)))}:Finset Small)=
        {shell (Fin.ofNat 9 e.val),shell ((Fin.ofNat 9 e.val)+1)}) := by native_decide
private theorem order (i : Slot) : Fin.ofNat 17 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

structure Reading (T : Frame) (L : LocalReplay T) (b : Bool) : Prop where
  total : cursor T L 17=11
  length : (∑ j,word T L j)=17
  leaf : 2≤word T L 1
  sides : ∀ i,T.side (origin T i)=site b (walk (group T L i))
  transitions : ∀ (i : Slot) (j : ℕ),j<(L.word (origin T i+1)).length →
    let l := cursor T L i.val+j
    let k := origin T i+1
    ∃ e : Small,(tour b)[l]?=some e ∧
      (if e=9 then bridgeAt T k else T.support (Fin.ofNat 9 e.val)=k) ∧
      (if e=9 then ({site b (walk (pos l)),site b (walk (pos (l+1)))}:Finset Small)={9,0}
       else ({site b (walk (pos l)),site b (walk (pos (l+1)))}:Finset Small)=
          {shell (Fin.ofNat 9 e.val),shell ((Fin.ofNat 9 e.val)+1)})

theorem read (T : Frame) (L : LocalReplay T) (width : 2≤T.width.val) (b : Bool)
    (whole : prefixWalk T L 17=tour b) (leaf : ∀ i,T.side i=9 ↔ i∈innerPairs (window T.first T.width.val)) :
    Reading T L b := by
  have sz : (tour b).length=11 := by cases b <;> rfl
  have length : cursor T L 17=11 := (congrArg List.length whole).trans sz
  have total := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
    (f:=group T L) (fun i _ => Finset.mem_univ _)
  have first : T.side T.first=9 := (leaf _).mpr ((by native_decide :
      ∀ (i : Slot) (m : Fin 6),2≤m.val → i∈innerPairs (window i m.val)) _ _ width)
  have sides (i : Slot) : T.side (origin T i)=site b (walk (group T L i)) := by
    let l := prefixWalk T L i.val
    obtain ⟨t,eq⟩ := prefix_append T L i.val (17-i.val)
    rw [show i.val+(17-i.val)=17 by omega,whole] at eq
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
    exact (by decide : ∀ (j : Run) b,j=1 ↔ site b (walk j)=9) _ _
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
    obtain ⟨post,h⟩ := prefix_append T L (i.val+1) (17-(i.val+1))
    rw [show i.val+1+(17-(i.val+1))=17 by omega,whole] at h
    have atS : prefixWalk T L (i.val+1)=l++L.word k := by
      simp only [l,prefixWalk,readSlots,k,origin,order]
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
    by_cases h : e=9
    · subst e;rw [L.bridgeCount] at used
      change bridgeAt T k = true
      by_contra nz
      simp [nz] at used
    · obtain ⟨s,es⟩ := (by decide : ∀ e : Small,e≠9 → ∃ s : Fin 9,e=shell s) e h
      rw [es,L.shellCount] at used
      have support : T.support s=k := by by_contra nz;simp [nz] at used
      rw [ite_eq_right h, es]
      have same : Fin.ofNat 9 (shell s).val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
      rw [same]
      exact decide_eq_true support

def ordinary (e : Fin 8) : Run := ⟨e.val+3,by omega⟩
def vertex (b : Bool) (e : Fin 8) : Fin 9 := if b then -(Fin.ofNat 9 (e.val+1)) else (Fin.ofNat 9 (e.val+1))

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

theorem one_zero (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b)
    (hw : 2≤T.width.val) (bal : Balanced T) (many : 8≤(Finset.univ.image T.support).card) :
    (Finset.univ.filter (fun e : Fin 8 => word T L (ordinary e)=0)).card≤1 := by
  have collide (e : Fin 8) (zero : word T L (ordinary e)=0) :
      T.support (vertex b e-1)=T.support (vertex b e) := by
    apply unsupported T hw bal _ ((by decide : ∀ b e,vertex b e≠0) _ _)
    intro k hit
    let i := k-T.first
    have pos : origin T i=k := by dsimp [origin,i];abel
    have seen : site b (walk (group T L i))=shell (vertex b e) := by rw [←R.sides,pos];exact hit
    have named := (by decide : ∀ b e j,site b (walk j)=shell (vertex b e) → j=ordinary e) b e _ seen
    have positive : 0<word T L (ordinary e) :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,named⟩⟩
    omega
  by_contra bad
  obtain ⟨a,ha,b',hb,ne⟩ := Finset.one_lt_card.mp (show 1<(Finset.univ.filter
    (fun e : Fin 8 => word T L (ordinary e)=0)).card by omega)
  let i := vertex b a
  let j := vertex b b'
  have ij : i≠j := ((by decide : ∀ b,Function.Injective (vertex b)) b).ne ne
  let S : Finset (Fin 9) := {i,j}
  have back (k : Fin 9) (h : k∈S) : T.support (k-1)=T.support k := by
    rcases (show k=i ∨ k=j by simpa [S] using h) with rfl|rfl
    · exact collide a (Finset.mem_filter.mp ha).2
    · exact collide b' (Finset.mem_filter.mp hb).2
  have skip : ∀ k∈S,k-1∉S ∨ (k-1)-1∉S :=
    (by decide : ∀ i j : Fin 9,i≠j → ∀ k∈({i,j}:Finset (Fin 9)),
      k-1∉({i,j}:Finset (Fin 9)) ∨ (k-1)-1∉({i,j}:Finset (Fin 9))) i j ij
  have sub : Finset.univ.image T.support⊆(Finset.univ \ S).image T.support := by
    intro v vv
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp vv
    by_cases m : k∈S
    · by_cases p : k-1∈S
      · exact Finset.mem_image.mpr ⟨(k-1)-1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(skip k m).resolve_left (not_not.mpr p)⟩,
          (back _ p).trans (back _ m)⟩
      · exact Finset.mem_image.mpr ⟨k-1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,p⟩,back _ m⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,m⟩)
  have upper := (Finset.card_le_card sub).trans Finset.card_image_le
  have diff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have pair : S.card=2 := Finset.card_pair ij
  simp only [Finset.card_univ,Fintype.card_fin,pair] at diff
  omega

/-- Extracted directly from a true eleven-site autonomous block and its occupied exterior
leaf. The same realization supplies 28 exterior faces and both endpoints of its bridge. -/
theorem original {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}
    (R : Remaining D Q hb x) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) :
    ∃ T : Frame,∃ z : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Realization D hb (rows T),∃ L : LocalReplay T,∃ b : Bool,
      Reading T L b ∧ (Finset.univ.filter (fun e : Fin 8 => word T L (ordinary e)=0)).card≤1 ∧ z.l (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9)=x ∧ 8≤(Finset.univ.image T.support).card ∧
      Window.Floyd.check (rows T)=true ∧ ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨
        ∃ t : Row,(vertices T t).image z.l=f := by
  obtain ⟨Z⟩ := R.rows P hs
  obtain ⟨T,z,hw,_,leaf,windows,bal,many,⟨L,pos|neg⟩,fan,faces,_⟩ := R.frame P hs Z
  · have reading := read T L hw false pos fan
    exact ⟨T,z,L,false,reading,one_zero T L reading hw bal many,leaf,many,windows,faces⟩
  · have reading := read T L hw true neg fan
    exact ⟨T,z,L,true,reading,one_zero T L reading hw bal many,leaf,many,windows,faces⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
