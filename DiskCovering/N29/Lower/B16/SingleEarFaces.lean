module

public import DiskCovering.N29.Lower.B16.TwoEarBranch
meta import DiskCovering.N29.Lower.B16.TwoEarBranch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open B17.K10.Classification.SeventeenTen.BridgeEars (allOwner cuts)
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim}
variable (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)

def fromSlot (i : Slot) (k : Fin 15) : Slot := if k=0 then i else i+(k.val:Slot)+1
def toSlot (i : Slot) (k : Fin 15) := fromSlot i (k+1)
def key (i : Slot) (k : Fin 15) : Finset Slot := {fromSlot i k,toSlot i k}
def earKey (i : Slot) : Finset Slot := {i,i+1,i+2}
def base (i : Slot) (k : Fin 15) := (key i k).image (ownerAt D hb)
def rimRow (i : Slot) (w : Fin 15→Fin n) (k : Fin 15) := insert (w k) (base D hb i k)

theorem layout : ∀ i : Slot,Function.Injective (key i) ∧
    (∀ k : Fin 15,(key i k).card=2 ∧ fromSlot i k≠toSlot i k) ∧
    (key i 0⊆earKey i ∧ ∀ s:Slot,key i 0≠{s,s+1}) ∧
    (∀ k:Fin 15,k≠0 → toSlot i k=fromSlot i k+1 ∧ ¬key i k⊆earKey i) := by native_decide

structure Compressed (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16) (i : Slot) where
  w : Fin 15→Fin n
  outside : ∀ j,w j∉positiveOwners d
  face : ∀ j,rimRow D hb i w j∈D.labels.1
  owns : ∀ j,rimRow D hb i w j∩positiveOwners d=base D hb i j
  source : row D 2=Finset.univ.image (rimRow D hb i w)
  distinct : Function.Injective (rimRow D hb i w)

theorem physical (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    {i : Slot} (unique : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) : Nonempty (Compressed D hb i) := by
  let o:=ownerAt D hb;let O:=positiveOwners d;let F:=D.labels.1
  have oi:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).1
  have own (s) : o s∈O := by
    change o s∈positiveOwners d
    exact (OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ s)
  have card (k : Fin 15) : (base D hb i k).card=2 := (Finset.card_image_of_injective _ oi).trans ((layout i).2.1 k).1
  have inside (k : Fin 15) : base D hb i k⊆O := by intro v m;obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp m;exact own s
  have earF : triangle D hb i∈F := by
    have origin : i∈DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.origins D hb := unique.1.symm ▸ Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp origin).2
  have earImage : (earKey i).image o=triangle D hb i := by simp [earKey,triangle,o]
  have only {f} (h : f∈F) (s : f⊆O) : f=triangle D hb i := Finset.mem_singleton.mp (unique.2.1 ▸ (show f∈allOwner D from Finset.mem_filter.mpr ⟨h,s⟩))
  have jump (k : Fin 15) (zero : k=0) : base D hb i k∉rimEdges D.labels.2 := by
    subst k
    intro mem
    obtain ⟨edge,rim,eq⟩:=Finset.mem_image.mp mem
    obtain ⟨s,_,h⟩:=Finset.mem_image.mp ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2 ▸ rim)
    subst edge
    have pair : ({s,s+1}:Finset Slot).image o=(key i 0).image o := by simpa [o,base,OwnerAnnulus.Sixteen.Cut.nextOwner] using eq
    exact (layout i).2.2.1.2 s (Finset.image_injective oi pair.symm)
  have other (k : Fin 15) : ∃ f∈F,base D hb i k⊆f ∧ f≠triangle D hb i := by
    by_cases zero : k=0
    · let E:=base D hb i k
      have sub : E⊆triangle D hb i := by
        rw [←earImage];exact Finset.image_subset_image (zero.symm ▸ (layout i).2.2.1.1)
      have inc:=D.incidences.recurs.edge_incidence earF sub (card k)
      change (F.filter (fun f=>E⊆f)).card=(if E∈rimEdges D.labels.2 then 1 else 2) at inc
      rw [ite_eq_right (jump k zero)] at inc
      obtain ⟨a,ha,b,hb',ab⟩:=Finset.one_lt_card.mp (by omega : 1<(F.filter (fun f=>E⊆f)).card)
      by_cases e : a=triangle D hb i
      · exact ⟨b,(Finset.mem_filter.mp hb').1,(Finset.mem_filter.mp hb').2,fun h=>ab (e.trans h.symm)⟩
      · exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2,e⟩
    · have ord:=(layout i).2.2.2 k zero
      have rim : base D hb i k∈rimEdges D.labels.2 := by simpa [base,key,ord.1,OwnerAnnulus.Sixteen.Cut.nextOwner] using OwnerAnnulus.Sixteen.Cut.rim_side (D:=D) (hb:=hb) (fromSlot i k)
      obtain ⟨f,hf,b⟩:=Finset.mem_biUnion.mp ((D.incidences.recurs.filled_labels (by omega)).rim_subset rim)
      refine ⟨f,hf,(Finset.mem_powersetCard.mp b).1,?_⟩
      intro e
      have sub:=e ▸ (Finset.mem_powersetCard.mp b).1
      rw [←earImage] at sub
      exact ord.2 ((Finset.image_subset_image_iff oi).mp sub)
  have get (k : Fin 15) : ∃ w,w∉O ∧ insert w (base D hb i k)∈F := by
    obtain ⟨f,hf,inc,diff⟩:=other k
    obtain ⟨w,wf,out⟩:=Finset.not_subset.mp (fun h=>diff (only hf h))
    have absent : w∉base D hb i k := fun h=>out (inside k h)
    have eq : insert w (base D hb i k)=f := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨wf,inc⟩)
      (by rw [Finset.card_insert_of_notMem absent,card,(D.incidences.faces _ hf).1])
    exact ⟨w,out,eq.symm ▸ hf⟩
  choose w out face using get
  let f:=rimRow D hb i w
  have ownerPart (k) : f k∩O=base D hb i k := by
    ext x;constructor
    · intro h;rcases Finset.mem_insert.mp (Finset.mem_inter.mp h).1 with e|mem
      · exact (out k (e ▸ (Finset.mem_inter.mp h).2)).elim
      · exact mem
    · intro h;exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem h,inside k h⟩
  have inj : Function.Injective f := by
    intro a b eq;apply (layout i).1
    exact Finset.image_injective oi ((ownerPart a).symm.trans ((congrArg (fun s:Finset (Fin n)=>s∩O) eq).trans (ownerPart b)))
  let S:=Finset.univ.image f
  have sub : S⊆row D 2 := by
    intro g h;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨face k,(congrArg Finset.card (ownerPart k)).trans (card k)⟩
  let maxF:=F.filter (fun h=>1<(h∩O).card)
  have upper:=B17.K10.Classification.SeventeenTen.BridgeEars.budget D (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.enough D hb M hn coarse cap)
  change maxF.card≤O.card at upper
  have full : triangle D hb i⊆O := by change ({o i,o (i+1),o (i+2)}:Finset (Fin n))⊆O;simp [Finset.insert_subset_iff,own]
  have ec : ((triangle D hb i)∩O).card=3 := by rw [Finset.inter_eq_left.mpr full,(D.incidences.faces _ earF).1]
  have both : insert (triangle D hb i) (row D 2)⊆maxF := by
    intro g h;rcases Finset.mem_insert.mp h with e|r
    · subst g;exact Finset.mem_filter.mpr ⟨earF,by omega⟩
    · have t:=Finset.mem_filter.mp r
      have c : (g∩O).card=2 := t.2
      exact Finset.mem_filter.mpr ⟨t.1,by omega⟩
  have ex : triangle D hb i∉row D 2 := fun h=>by have a:=(Finset.mem_filter.mp h).2;change ((triangle D hb i)∩O).card=2 at a;omega
  have n15:=Finset.card_le_card both;rw [Finset.card_insert_of_notMem ex] at n15
  have s15 : S.card=15 := by simp [S,Finset.card_image_of_injective _ inj]
  have top : O.card=16 := hb
  exact ⟨⟨w,out,face,ownerPart,(Finset.eq_of_subset_of_card_le sub (by omega)).symm,inj⟩⟩

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
