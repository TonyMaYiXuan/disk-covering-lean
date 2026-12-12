module

public import DiskCovering.N29.Lower.B16.Sole.CentralBudget

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow Orientation PhysicalDiagram Rim ShellPatch cover_radius_pos cycleNext positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

/-- The price uses the original central faces and all original one-owner
faces. It is independent of a choice of coordinates on the shell cycle. -/
def net (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (s : ℝ) (T : Orientation D.labels) :=
  (∑ f∈F D Q,DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f)+
    ∑ f∈row D 1,(DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f-(13/20)*ownerAngle d f)

theorem actualRows (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : m=12) (sz : P.size=12) :
    Finset.univ.image (outerFace P)=row D 1 := by
  have own (i : Index d) : D.owner i∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have sub : row D 1⊆Finset.univ.image (shellSide v o):=by
    intro f mem
    obtain ⟨mf,num⟩:=Finset.mem_filter.mp mem
    rw [A.fill] at mf
    rcases Finset.mem_union.mp mf with inside|rim
    · rcases Finset.mem_union.mp inside with central|shell
      · have empty : f∩positiveOwners d=∅:=Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr
          (fun _ fm=>Finset.disjoint_left.mp B.nonowners ((Finset.mem_filter.mp central).2 fm)))
        rw [empty,Finset.card_empty] at num;omega
      · exact shell
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp rim
      have edge : ({D.owner i,D.owner (cycleNext i)}:Finset (Fin n))⊆side D A.third i∩positiveOwners d:=by
        apply Finset.insert_subset_iff.mpr
        exact ⟨Finset.mem_inter.mpr ⟨by simp [side],own _⟩,Finset.singleton_subset_iff.mpr
          (Finset.mem_inter.mpr ⟨by simp [side],own _⟩)⟩
      have small:=Finset.card_le_card edge
      rw [Finset.card_pair (D.listed.1.ne (DiskCovering.N29.Lower.Classification.AnnularPrice.next_ne (by omega) i)),num] at small
      omega
  apply Finset.eq_of_subset_of_card_le
  · intro f mem
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem;exact row_one P B i
  · have c:=(Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_univ,Fintype.card_fin,size] at c
    rw [Finset.card_image_of_injective _ (outer_injective P B (sz.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12)),Finset.card_univ,Fintype.card_fin,sz]
    exact c

theorem actual (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16) (hn : n=29)
    (size : m=12) (sh : (shell Q (positiveOwners d) D.labels.1).card=12) (q13 : Q.card=13)
    {x : Fin n} (C : Circle D Q x) (small : (neighbors D.labels.1 x).card≤8)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    net D Q (1/r) T<(limit (neighbors D.labels.1 x).card:ℝ) := by
  have attach : n<(positiveOwners d).card+Q.card+4:=by omega
  obtain ⟨P,sz,diam⟩:=no_diameter B M W hu hb attach sh
  let k:=(neighbors D.labels.1 x).card
  have lo : 5≤k:=C.star.1
  have hi : k≤8:=small
  let j : Fin 4:=⟨k-5,by omega⟩
  have num : k=j.val+5:=by dsimp [j];omega
  have hr:=cover_radius_pos M.covering
  have bound:=upper P B M T pos (s:=1/r) (by positivity) (by rw [one_div_mul_cancel hr.ne']) C sz q13 attach diam j num
  have image:=actualRows A B hb P size sz
  let t:=fun f=>DiskCovering.N29.Lower.Classification.OriginalScaled.value (1/r) T d f-(13/20)*ownerAngle d f
  have reindex : (∑ f∈row D 1,t f)=∑ i : Fin P.size,t (outerFace P i):=by
    rw [←image,Finset.sum_image (outer_injective P B (sz.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12)).injOn]
  have byFace : (∑ f∈F D Q,∑ i∈slots P f,outsideFee P (1/r) T i)=∑ i,outsideFee P (1/r) T i:=
    Finset.sum_fiberwise_of_maps_to (fun i (_ : i∈(Finset.univ : Finset (Fin P.size)))=>P.inside_mem i) _
  unfold faceCost at bound;rw [Finset.sum_add_distrib,byFace,←num] at bound
  change (∑ f∈F D Q,DiskCovering.N29.Lower.Classification.OriginalScaled.value (1/r) T d f)+(∑ f∈row D 1,t f)<_
  rw [reindex];exact bound
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
