module

public import DiskCovering.N30.Lower.B18.Caps.MotherCenters
public import DiskCovering.N30.Lower.B18.Caps.Single.Physical
meta import DiskCovering.N30.Lower.B18.Caps.MotherCenters
meta import DiskCovering.N30.Lower.B18.Caps.Single.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile K10.B18Actual.TenOuter
open scoped Classical

def models (threeHats : Bool) := if threeHats then three else two
def rendered (c : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.Center) (s : Fin 10) (rev : Bool) :=
  (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core c).image (Finset.image (Single.B18Actual.OneCap.Frame.name s rev))
def wideTag (kind : Bool) (c : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.Center) := !kind && decide ((c.word.take 3).count 1=2)
def wideFan (kind : Bool) (A X : Finset (Fin 10)) := !kind && decide
  (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A=∅ ∧ ∀e∈Planar.B18Actual.ActiveCycle.pairs A,(¬∃i : Fin 10,e={i,i+1}) → e⊆X)
def indexed (threeHats wide : Bool) (s : Fin 10) : Finset (Finset (Finset Site)) :=
  (Finset.range (models threeHats).size).biUnion fun j=>
    let c:=(models threeHats).getD j default
    if wideTag threeHats c=wide then {rendered c s false,rendered c s true} else ∅
def dirFF := Array.ofFn (fun s : Fin 10=>indexed false false s)
def dirFT := Array.ofFn (fun s : Fin 10=>indexed false true s)
def dirTF := Array.ofFn (fun s : Fin 10=>indexed true false s)
def dirTT := Array.ofFn (fun s : Fin 10=>indexed true true s)
def directory (threeHats wide : Bool) :=
  match threeHats, wide with
  | false, false => dirFF
  | false, true => dirFT
  | true, false => dirTF
  | true, true => dirTT
def listed (threeHats wide : Bool) (s : Fin 10) := (directory threeHats wide).getD s.val ∅

def central (A X Y B : Finset (Fin 10)) : Finset (Finset Site) :=
  (K10.Bare.B18Actual.BareGrammar.rows A X Y B).image (Finset.image Sum.inr)
def marked (F : Finset (Finset Site)) (s : Fin 10) := (F.filter (fun f=>shell s∈f)).card=4
instance (F : Finset (Finset Site)) (s : Fin 10) : Decidable (marked F s) := by unfold marked;infer_instance

/-- If both hats are separate single caps, at least one is rooted on the
three-edge fan. Two single caps entirely on the longer fan form the separate
long-fan case of the original angular ledger. -/
def shortHat (A X : Finset (Fin 10)) := (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A).Nonempty ∨
  ∃e∈Planar.B18Actual.ActiveCycle.pairs A,e⊆X ∧ ¬∃i : Fin 10,e={i,i+1}
instance (A X : Finset (Fin 10)) : Decidable (shortHat A X) := by unfold shortHat;infer_instance

private theorem single_double : ∀A : Finset (Fin 10),7≤A.card → (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A).card≤1 := by native_decide

private theorem represent (threeHats : Bool) :
    ∀A : Finset (Fin 10),A.card=(if threeHats then 7 else 8) → DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.eligible A →
    ∀p q : Fin 10,p≠q → p∈A → q∈A →
    (Single.B18Actual.OneCap.Physical.fan A p q).card=4 →
    (Single.B18Actual.OneCap.Physical.fan A q p).card=(if threeHats then 5 else 6) →
    (threeHats=true ∨ shortHat A (Single.B18Actual.OneCap.Physical.fan A p q)) →
    ∀v : Bool,∀s : Fin 10,
      let B:=if v then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A else ∅
      let F:=central A (Single.B18Actual.OneCap.Physical.fan A p q) (Single.B18Actual.OneCap.Physical.fan A q p) B
      marked F s → F∈listed threeHats (wideFan threeHats A (Single.B18Actual.OneCap.Physical.fan A p q)) s := by cases threeHats <;> native_decide

private theorem entry {F : Finset (Finset Site)} {threeHats wide : Bool} {s : Fin 10}
    (mem : F∈listed threeHats wide s) :
    ∃j : Fin (models threeHats).size,∃r : Bool,F=rendered (models threeHats)[j] s r ∧ wideTag threeHats (models threeHats)[j]=wide := by
  have hdir : directory threeHats wide = Array.ofFn (fun s : Fin 10 => indexed threeHats wide s) := by
    cases threeHats <;> cases wide <;> rfl
  have found : F∈indexed threeHats wide s:=by simpa [listed,hdir,Array.getD_eq_getD_getElem?,s.isLt] using mem
  obtain ⟨j,inrange,one⟩:=Finset.mem_biUnion.mp found
  have range:=Finset.mem_range.mp inrange
  have get : (models threeHats).getD j default=(models threeHats)[j]:=by
    simp [Array.getD_eq_getD_getElem?,range]
  dsimp only at one
  rw [get] at one
  by_cases tag : wideTag threeHats (models threeHats)[j]=wide
  · rw [ite_eq_left tag,Finset.mem_insert,Finset.mem_singleton] at one
    rcases one with h|h
    · exact ⟨⟨j,range⟩,false,h,tag⟩
    · exact ⟨⟨j,range⟩,true,h,tag⟩
  · rw [ite_eq_right tag] at one
    exact (Finset.notMem_empty _ one).elim

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include whole hb in
/-- Read both physical deep fans, the two original DDS ports, the actual hat
diagonal, and the specified shell of central incidence four. The resulting
central mother and orientation are conclusions. -/
theorem physical (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (threeHats : Bool) (dx : (neighbors M.diagram.center x).card=5)
    (dy : (neighbors M.diagram.center y).card=(if threeHats then 6 else 7))
    (s : Fin 10) (four : marked (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y) s)
    (placement : threeHats=true ∨ shortHat (Planar.B18Actual.ActiveCycle.labels M P hk x y) (Planar.Deep.B18Actual.DeepArcs.near M P hk x)) :
    ∃j : Fin (models threeHats).size,∃r : Bool,
      DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y=rendered (models threeHats)[j] s r ∧
      wideTag threeHats (models threeHats)[j]=wideFan threeHats (Planar.B18Actual.ActiveCycle.labels M P hk x y) (Planar.Deep.B18Actual.DeepArcs.near M P hk x) := by
  let A:=Planar.B18Actual.ActiveCycle.labels M P hk x y
  let X:=Planar.Deep.B18Actual.DeepArcs.near M P hk x
  let Y:=Planar.Deep.B18Actual.DeepArcs.near M P hk y
  let B:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical.diagonal M P hk x y
  have union : X∪Y=A:=Planar.Deep.B18Actual.DeepArcs.cover M P hk x y
  have xcount:=Planar.Deep.B18Actual.DeepArcs.source_count M P hk whole pair edge
  have ycount:=Planar.Deep.B18Actual.DeepArcs.source_count M P hk whole (pair.trans (Finset.pair_comm x y)) edge.symm
  have cx : X.card=4:=by change (Planar.Deep.B18Actual.DeepArcs.near M P hk x).card=4;omega
  have cy : Y.card=(if threeHats then 5 else 6):=by
    change (Planar.Deep.B18Actual.DeepArcs.near M P hk y).card=_
    cases threeHats <;> simp only [Bool.false_eq_true,ite_false,ite_true] at dy ⊢ <;> omega
  have meet : (X∩Y).card=2:=Planar.Deep.B18Actual.DeepArcs.ports M P hk whole pair edge
  have both:=Finset.card_union_add_card_inter X Y
  rw [union,cx,cy,meet] at both
  have card : A.card=(if threeHats then 7 else 8):=by
    cases threeHats <;> simp only [Bool.false_eq_true,ite_false,ite_true] at both ⊢ <;> omega
  have span:=(DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
  have eligible:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical.eligible M P hk (Or.inl rfl) hm (Or.inr hb) span whole pair edge
  obtain ⟨p,q,ne,ports,left,right⟩:=Planar.Deep.B18Actual.DeepArcs.original_fans M P hk (Or.inl rfl) hm (Or.inr hb) span whole pair edge
  have xp:=Single.B18Actual.OneCap.Physical.fan_complete A X Y p q ne union ports left right
  have yp:=Single.B18Actual.OneCap.Physical.fan_complete A Y X q p ne.symm ((Finset.union_comm Y X).trans union)
    ((Finset.inter_comm Y X).trans (ports.trans (Finset.pair_comm p q))) right left
  have ep (v : Fin 10) (h : v=p ∨ v=q) : v∈A:=by
    have mem : v∈X∩Y:=by
      rw [ports]
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    exact union ▸ Finset.mem_union_left _ (Finset.mem_inter.mp mem).1
  have sub : B⊆DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A:=Finset.filter_subset _ _
  have orientation : ∃v : Bool,B=if v then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A else ∅:=by
    by_cases empty : B=∅
    · exact ⟨false,empty⟩
    · have atLeast:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      have atMost:=single_double A (by rw [card];cases threeHats <;> decide)
      exact ⟨true, by simp only [ite_true]; exact Finset.eq_of_subset_of_card_le sub (by omega)⟩
  obtain ⟨v,diagonal⟩:=orientation
  change marked (central A X Y B) s at four
  change threeHats=true ∨ shortHat A X at placement
  change ∃j : Fin (models threeHats).size,∃r : Bool,central A X Y B=rendered (models threeHats)[j] s r ∧
    wideTag threeHats (models threeHats)[j]=wideFan threeHats A X
  rw [xp,yp,diagonal] at four ⊢
  apply entry
  exact represent threeHats A card eligible p q ne (ep p (Or.inl rfl)) (ep q (Or.inr rfl))
    (xp ▸ cx) (yp ▸ cy) (xp ▸ placement) v s four

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother
