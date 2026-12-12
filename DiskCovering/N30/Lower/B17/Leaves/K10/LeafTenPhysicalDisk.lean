module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalFill
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill

meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalFill

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalDisk
open K9.LeafNineWords K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalFill
open K9.LeafNineBand K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
def corners (t : Triangle) := [t.1,t.2.1,t.2.2]
def countCase (t : Triangle) (k : ℕ) : Prop := match k with
  | 0=>∀v∈corners t,v<10
  | 1=>10∈corners t ∧ 11∉corners t
  | 2=>11∈corners t ∧ 10∉corners t
  | 3=>10∈corners t ∧ 11∈corners t
  | _=>False

instance (t : Triangle) (k : ℕ) : Decidable (countCase t k) :=
  match k with
  | 0 => inferInstanceAs (Decidable (∀v∈corners t,v<10))
  | 1 => inferInstanceAs (Decidable (10∈corners t ∧ 11∉corners t))
  | 2 => inferInstanceAs (Decidable (11∈corners t ∧ 10∉corners t))
  | 3 => inferInstanceAs (Decidable (10∈corners t ∧ 11∈corners t))
  | _ + 4 => inferInstanceAs (Decidable False)

private theorem fourKinds {t : Triangle} (hit : t∈triples) :
    DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.kind t<4 ∧ countCase t (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.kind t) ∧ ∀v∈corners t,v<12:=by
  have data:triples.all (fun t=>decide (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.kind t<4 ∧ countCase t (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.kind t) ∧
    ∀v∈corners t,v<12))=true:=by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp data t hit)

open scoped Classical Fin.NatCast
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A) (Z : Deeps M)

private theorem iff_member (t : Triangle) (v : Fin M.diagram.m) :
    v∈labels Q Z t ↔ ∃a∈corners t,loc Q Z (a:Fin 12)=v:=by
  simp [labels,corners,eq_comm]

private theorem deep_on {t : Triangle} (tm : t∈active Q Z) (j : Fin 2) :
    Z.site j∈(chooseFace Q Z t).val ↔ 10+j.val∈corners t:=by
  rw [←(actual Q Z tm).2.1,iff_member]
  have lim:=j.isLt
  have id:loc Q Z ⟨10+j.val,by omega⟩=Z.site j:=loc_deep Q Z j
  constructor
  · rintro ⟨a,am,eq⟩
    have bounds:=(fourKinds (List.mem_toFinset.mp (Finset.mem_filter.mp tm).1)).2.2 a am
    have same:=congrArg Fin.val (loc_injective Q Z (eq.trans id.symm))
    change a%12=10+j.val at same
    rw [Nat.mod_eq_of_lt bounds] at same
    exact same ▸ am
  · intro mem
    have same : ((10+j.val:ℕ):Fin 12)=⟨10+j.val,by omega⟩:=Fin.ext (Nat.mod_eq_of_lt (by omega))
    exact ⟨_,mem,same.symm ▸ id⟩

theorem capacity (six : ∀j,(neighbors M.diagram.center (Z.site j)).card=6)
    (mixed : (DiskCovering.N30.Lower.B17.Leaf.mixedTwo M (Z.site 0) (Z.site 1)).card=2)
    (caps : (DiskCovering.N30.Lower.B17.Leaf.shells M).card=2) (k : ℕ) :
    ((active Q Z).filter (fun t=>DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.kind t=k)).card≤DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.limit k:=by
  let F:=(active Q Z).filter (fun t=>DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.kind t=k)
  let X:=B16.StarFaceGeometry.star M.diagram.center (Z.site 0)
  let Y:=B16.StarFaceGeometry.star M.diagram.center (Z.site 1)
  have both:(X∩Y).card=2:=mixed
  have each (j : Fin 2) : (B16.StarFaceGeometry.star M.diagram.center (Z.site j)).card=6:=
    (star_card M.diagram.normalizedCover (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (Finset.mem_sdiff.mp (Z.mem j)).1)).trans (six j)
  have left:(X\Y).card=4:=by
    have h:=Finset.card_sdiff_add_card_inter X Y
    rw [both,show X.card=6 from each 0] at h
    omega
  have right:(Y\X).card=4:=by
    have h:=Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm Y X,both,show Y.card=6 from each 1] at h
    omega
  let target:=if k=0 then DiskCovering.N30.Lower.B17.Leaf.shells M else if k=1 then X\Y else if k=2 then Y\X else X∩Y
  have use:F.image (chooseFace Q Z)⊆target:=by
    intro f hf
    obtain ⟨t,tm,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨on,eq⟩:=Finset.mem_filter.mp tm
    have h:=fourKinds (List.mem_toFinset.mp (Finset.mem_filter.mp on).1)
    rw [eq] at h
    have smaller:=h.1
    rcases (by omega : k=0 ∨ k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl|rfl
    · change chooseFace Q Z t∈DiskCovering.N30.Lower.B17.Leaf.shells M
      apply Finset.mem_filter.mpr
      refine ⟨(actual Q Z on).1,?_⟩
      intro v vm
      obtain ⟨a,am,rfl⟩:=(iff_member Q Z t v).mp ((actual Q Z on).2.1.symm ▸ vm)
      have small:=h.2.1 a am
      let j : Fin 10:=⟨a,small⟩
      have aeq:(a:Fin 12)=⟨j.val,by dsimp [j];omega⟩:=Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [aeq,loc_shell]
      exact (Finset.mem_inter.mp (rim_members Q j)).2
    · change chooseFace Q Z t∈X\Y
      have cut:=h.2.1
      exact Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr ((deep_on Q Z on 0).mpr cut.1),
        fun m=>cut.2 ((deep_on Q Z on 1).mp ((mem_star _ _).mp m))⟩
    · change chooseFace Q Z t∈Y\X
      have cut:=h.2.1
      exact Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr ((deep_on Q Z on 1).mpr cut.1),
        fun m=>cut.2 ((deep_on Q Z on 0).mp ((mem_star _ _).mp m))⟩
    · change chooseFace Q Z t∈X∩Y
      have cut:=h.2.1
      exact Finset.mem_inter.mpr ⟨(mem_star _ _).mpr ((deep_on Q Z on 0).mpr cut.1),
        (mem_star _ _).mpr ((deep_on Q Z on 1).mpr cut.2)⟩
  have total:=Finset.card_le_card use
  rw [Finset.card_image_of_injOn ((injective Q Z).mono (show (F:Set Triangle)⊆active Q Z from
    fun _ h=>(Finset.mem_filter.mp h).1))] at total
  by_cases hi:k<4
  · rcases (by omega : k=0 ∨ k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl|rfl <;>
      simpa [DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.limit,target,caps,left,right,both] using total
  · have empty:F=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t tm
      obtain ⟨on,eq⟩:=Finset.mem_filter.mp tm
      have small:=(fourKinds (List.mem_toFinset.mp (Finset.mem_filter.mp on).1)).1
      omega
    change F.card≤_
    simp [empty]

theorem disk (twelve : (DiskCovering.N30.Lower.B17.Leaf.core M).card=12) (six : ∀j,(neighbors M.diagram.center (Z.site j)).card=6)
    (mixed : (DiskCovering.N30.Lower.B17.Leaf.mixedTwo M (Z.site 0) (Z.site 1)).card=2)
    (caps : (DiskCovering.N30.Lower.B17.Leaf.shells M).card=2) : DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.Disk (active Q Z):=
  ⟨fun _ h=>List.mem_toFinset.mp (Finset.mem_filter.mp h).1,(card Q Z).trans twelve,
    capacity Q Z six mixed caps,fun _ ht _ hu _ a b=>distinct_edges Q Z ht hu a b,
    border Q Z,free Q Z⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalDisk
