module

public import DiskCovering.N29.Lower.B15.K12.PairRead

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (original)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- From the true 12-shell block with two distinct deep vertices to one of the
complete finite rows. The cycle, both deep stars, and all incidence counts
are extracted from the same original face family. -/
theorem necessary (P : ShellPatch (positiveOwners d) Q D.labels.1) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (W : CountWindow d r) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=15) (hq : Q.card=14) (sz : P.size=12)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) {x y : Fin n} (xy : x≠y)
    (labs : Q\shell Q (positiveOwners d) D.labels.1={x,y}) (miss : y∉neighbors (F D) x) :
    ∃ (K : Chords) (U V : Finset S),K⊆shortEdges ∧ K.card≤4 ∧ starOK K U ∧ starOK K V ∧ twoOK K U V:=by
  obtain ⟨v,o,a,L,G,_,_,inc⟩:=B18.Classification.Eighteen.Marked.original_with_incidence D A cap (by omega) (P.size_eq.symm.trans sz)
  let P':=patch P sz L inc
  let K:=cuts (F D) v
  let U:=members (F D) v x
  let V:=members (F D) v y
  have small : K⊆shortEdges:=Finset.filter_subset _ _
  have full : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  have actual:=side_iff L (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords.locality M W cap hb L G)
  have paid:=DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar.original P' A M coarse cap hn hb hq noOOO
  have swap:=labs.trans (Finset.pair_comm _ _)
  have miss' : x∉neighbors (F D) y:=fun h=>miss (neighbor_symm h)
  have left:=read_star P sz L inc full paid xy labs miss actual
  have right:=read_star P sz L inc full paid xy.symm swap miss' actual
  have dx:=Finset.mem_sdiff.mp (labs.symm ▸ Finset.mem_insert_self x {y})
  have dy:=Finset.mem_sdiff.mp (swap.symm ▸ Finset.mem_insert_self y {x})
  have site (i) : v i∈shell Q (positiveOwners d) D.labels.1:=L.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have count:=edge_budget P sz hq (fun i=>(Finset.mem_filter.mp (site i)).1) L.1 xy dx.1 dy.1
    (fun i=>⟨fun h=>dx.2 (h ▸ site i),fun h=>dy.2 (h ▸ site i)⟩) small actual
  have ux : U.card=(neighbors (F D) x).card:=by
    rw [←neighbors_image labs full L.2.1 miss,Finset.card_image_of_injective _ L.1]
  have vy : V.card=(neighbors (F D) y).card:=by
    rw [←neighbors_image swap full L.2.1 miss',Finset.card_image_of_injective _ L.1]
  have deepSub : ({x,y}:Finset (Fin n))⊆Q\shell Q (positiveOwners d) D.labels.1:=by rw [labs]
  have both:=(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.joint P' A M coarse cap hn hb hq noOOO {x,y} deepSub).1 rfl (Finset.card_pair xy)
  rw [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.degreeSum,Finset.sum_pair xy,←ux,←vy] at both
  change K.card+U.card+V.card≤15 at count
  exact ⟨K,U,V,small,by omega,left,right,read_two P sz L inc xy labs actual count⟩

def Joined (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop:=
  ∀ x∈Q\shell Q (positiveOwners d) D.labels.1,∀ y∈Q\shell Q (positiveOwners d) D.labels.1,
    x≠y → y∈neighbors (F D) x

theorem original_of_check (checked : complete=true) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (W : CountWindow d r)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (sz : P.size=12) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : Joined D Q:=by
  intro x hx y hy xy
  by_contra miss
  let Z:=Q\shell Q (positiveOwners d) D.labels.1
  have c:=Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : shell Q (positiveOwners d) D.labels.1⊆Q)
  change Z.card+(ownerShell Q (positiveOwners d) (diskEdges D.labels.1)).card=Q.card at c
  rw [←P.size_eq,sz,hq] at c
  have sub : ({x,y}:Finset (Fin n))⊆Z := Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
  have size : Z.card=2 := by omega
  have eq : Z={x,y} := (Finset.eq_of_subset_of_card_le sub (by rw [size,Finset.card_pair xy])).symm
  obtain ⟨K,U,V,sub,size,left,right,row⟩:=necessary P M A W coarse cap hn hb hq sz noOOO xy eq miss
  exact checked_sound checked sub size left right row

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
