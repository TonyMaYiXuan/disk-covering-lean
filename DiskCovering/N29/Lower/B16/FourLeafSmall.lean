module

public import DiskCovering.N29.Lower.B16.FourLeafExit
public import DiskCovering.N29.Lower.B17.Bridge.Star
meta import DiskCovering.N29.Lower.B16.FourLeafExit
meta import DiskCovering.N29.Lower.B17.Bridge.Star

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open Leaf.Classification.SixteenLeaf (OuterRows ownerSlots window finish innerPairs)
open Residual.Bridge.Receiver.BridgeLeaf (rest sideFaces)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1}

structure SmallFan (D : PhysicalDiagram d m r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (x y : Fin n) where
  original : OuterRows D Q hb P x
  parent : original.y=y
  start : Slot
  width : Fin 6
  small : width.val=2 ∨ width.val=3
  owners : ownerSlots D hb x=window start width.val
  apex : ∀ i,original.w i=x ↔ i∈innerPairs (window start width.val)
  ends : ({original.a,original.b}:Finset (Fin n))={ownerAt D hb start,ownerAt D hb (finish start width)}
  flank : ∀ k∈window start width.val,k≠start → k≠finish start width → ∀ u∈neighbors D.labels.1 (ownerAt D hb k),
    u∈positiveOwners d ∨ u=x
  side_count : (sideFaces D.labels.1 (positiveOwners d) x).card=width.val
  degree : (neighbors D.labels.1 x).card=width.val+2
  star : B17.Bridge.Classification.SeventeenBridgeCorner.Star D x y

private theorem first_four : ∀ (j:Slot) (v:Fin 6),4≤v.val → ∀ k:Fin 4,atSlot j k∈innerPairs (window j v.val) := by native_decide
private theorem total : ∀ (j:Slot) (v:Fin 6),(window j v.val).card=v.val+1 := by native_decide

theorem from_chordless (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q) (hn : n≤29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {x y : Fin n} (shape : OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
    (clear : Residual.Bridge.Receiver.BridgeLeaf.NoChord D) (Z : OuterRows D Q hb P x) (parent : Z.y=y) : Nonempty (SmallFan D Q hb P x y) := by
  obtain ⟨alone,yQ,parentFilter,_,_,_,mass,_⟩:=shape
  have away := (Finset.mem_sdiff.mp (alone.symm ▸ Finset.mem_singleton_self x : x∈rest (positiveOwners d) Q)).2
  have xo : x∉positiveOwners d := fun h=>away (Finset.mem_union_right _ h)
  have yo : y∉positiveOwners d := Finset.disjoint_left.mp A.nonowners yQ
  have xy : x≠y := fun e=>away (Finset.mem_union_left _ (e.symm ▸ yQ))
  obtain ⟨j,v,lo,run,apex,endpoints,flank⟩:=Leaf.Classification.SixteenLeaf.leaf_endpoints A Z alone clear M cap
  have small : v.val≤3 := by
    by_contra! wide
    apply impossible D hb M hn coarse cap (x:=x) (i:=j)
    refine ⟨xo,fun k=>?_⟩
    let s:=atSlot j k
    have w : Z.w s=x := (apex s).mpr (first_four j v wide k)
    have eq : Leaf.Classification.SixteenLeaf.rimTriple D hb Z.w s=row D hb x s := by
      unfold Leaf.Classification.SixteenLeaf.rimTriple row
      rw [w]
      ext b
      simp only [OwnerAnnulus.Sixteen.Cut.nextOwner, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact eq ▸ Z.actual s
  let N:=neighbors D.labels.1 x
  let V:=(positiveOwners d).filter (fun u=>u∈N)
  have yn : y∈N := (Finset.mem_filter.mp (parentFilter.symm ▸ Finset.mem_singleton_self y)).2
  have vy : y∉V := fun h=>yo (Finset.mem_filter.mp h).1
  have whole : N=insert y V := by
    ext k
    constructor
    · intro kn
      rcases Residual.Bridge.Receiver.BridgeLeaf.site_cases x alone k with kq|ko|rfl
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (parentFilter ▸ (Finset.mem_filter.mpr ⟨kq,kn⟩ : k∈Q.filter (fun u=>u∈N)))))
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ko,kn⟩)
      · exact (not_self _ _ kn).elim
    · intro h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact yn
      · exact (Finset.mem_filter.mp h).2
  have count : V.card=(ownerSlots D hb x).card := by
    change ((positiveOwners d).filter _).card=_
    rw [←Leaf.Classification.SixteenLeaf.original_image D hb x,Finset.card_image_of_injective _ (OwnerAnnulus.Sixteen.Cut.rim16 D hb).1]
  have deg : N.card=v.val+2 := by rw [whole,Finset.card_insert_of_notMem vy,count,run,total]
  change (sideFaces D.labels.1 (positiveOwners d) x).card+2=N.card at mass
  exact ⟨⟨Z,parent,j,v,by omega,run,apex,endpoints,flank,by omega,deg,B17.Bridge.Classification.SeventeenBridgeCorner.star D M xo yo xy mass⟩⟩

end
end DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
