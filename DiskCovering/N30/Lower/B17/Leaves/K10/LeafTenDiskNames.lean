module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchExit
public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames
open K9.LeafNineBand K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNumbering
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A)

/-- The two names may be exchanged to select a canonical face list. -/
structure Deeps (M : StrictModel ρ) where
  site : Fin 2 ↪ Fin M.diagram.m
  range : Finset.univ.image site = deepSites M.diagram.center

theorem Deeps.mem (Z : Deeps M) (i : Fin 2) : Z.site i∈deepSites M.diagram.center:=by
  rw [←Z.range]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

def deepsOf (z w : Fin M.diagram.m) (ne : z≠w) (pair : deepSites M.diagram.center={z,w}) : Deeps M where
  site:=⟨![z,w],by intro a b eq;fin_cases a <;> fin_cases b <;> simp_all [ne.symm]⟩
  range:=by
    rw [pair]
    ext v
    constructor
    · intro h
      obtain ⟨j,_,eq⟩:=Finset.mem_image.mp h
      fin_cases j
      · exact eq ▸ (Finset.mem_insert_self z {w})
      · exact eq ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    · intro h
      rcases Finset.mem_insert.mp h with rfl|mem
      · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
      · obtain rfl:=Finset.mem_singleton.mp mem
        exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩

def reverse (Z : Deeps M) : Deeps M where
  site:=(finRotate 2).toEmbedding.trans Z.site
  range:=by
    ext v
    rw [←Z.range]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,eq⟩;exact ⟨_,eq⟩
    · rintro ⟨i,eq⟩
      exact ⟨(finRotate 2).symm i,by simpa using eq⟩

def rimIndex (j : Fin 10) : Fin P.size:=(K9.LeafNinePay.shifted (Q.i.cast Q.size) Q.back j).cast Q.size.symm
def rimSite (j : Fin 10) : Fin M.diagram.m:=P.vertex (rimIndex Q j)

theorem rim_bijective : Function.Bijective (rimIndex Q):=by
  constructor
  · intro a b eq
    have same:=congrArg (fun j : Fin P.size=>j.cast Q.size) eq
    simp only [rimIndex,Fin.cast_cast,Fin.cast_eq_self] at same
    cases r:Q.back <;> simpa [K9.LeafNinePay.shifted,r] using same
  · intro b
    cases r:Q.back
    · exact ⟨b.cast Q.size-Q.i.cast Q.size,by unfold rimIndex;simp [K9.LeafNinePay.shifted,r]⟩
    · exact ⟨Q.i.cast Q.size-b.cast Q.size,by unfold rimIndex;simp [K9.LeafNinePay.shifted,r]⟩

theorem rim_injective : Function.Injective (rimSite Q):=P.vertex.injective.comp (rim_bijective Q).1

theorem rim_members (j : Fin 10) : rimSite Q j∈originalBlock M.root ∩ shellSites M.diagram.center:=P.vertex_mem _

theorem deep_ne_rim (Z : Deeps M) (v : Fin 2) (j : Fin 10) : Z.site v≠rimSite Q j:=by
  intro h
  exact (Finset.mem_sdiff.mp (Z.mem v)).2 (h ▸ (Finset.mem_inter.mp (rim_members Q j)).2)

def loc (Z : Deeps M) (a : Fin 12) : Fin M.diagram.m :=
  if h:a.val<10 then rimSite Q ⟨a.val,h⟩ else Z.site ⟨a.val-10,by have hi:=a.isLt;omega⟩

theorem loc_shell (Z : Deeps M) (v : Fin 10) : loc Q Z ⟨v.val,by have hi:=v.isLt;omega⟩=rimSite Q v:=by simp [loc,v.isLt]

theorem loc_deep (Z : Deeps M) (v : Fin 2) :
    loc Q Z ⟨10+v.val,by have hi:=v.isLt;omega⟩=Z.site v:=by simp [loc]

theorem loc_injective (Z : Deeps M) : Function.Injective (loc Q Z):=by
  intro a b eq
  have ah:=a.isLt
  have bh:=b.isLt
  unfold loc at eq
  split at eq <;> split at eq
  · exact Fin.ext (by simpa using congrArg Fin.val (rim_injective Q eq))
  · exact False.elim (deep_ne_rim Q Z _ _ eq.symm)
  · exact False.elim (deep_ne_rim Q Z _ _ eq)
  · have h:=congrArg Fin.val (Z.site.injective eq)
    dsimp only at h
    apply Fin.ext;omega

theorem loc_onto (Z : Deeps M) {u : Fin M.diagram.m} (inBlock : u∈originalBlock M.root) : ∃a,loc Q Z a=u:=by
  by_cases shell:u∈shellSites M.diagram.center
  · have mem:=Finset.mem_inter.mpr ⟨inBlock,shell⟩
    rw [← P.vertex_image] at mem
    obtain ⟨k,_,eq⟩:=Finset.mem_image.mp mem
    obtain ⟨j,rfl⟩:=(rim_bijective Q).2 k
    exact ⟨⟨j.val,by have edge:=j.isLt;omega⟩,(loc_shell Q Z j).trans eq⟩
  · have d : u∈deepSites M.diagram.center:=Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root inBlock,shell⟩
    rw [←Z.range] at d
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp d
    exact ⟨⟨10+j.val,by have edge:=j.isLt;omega⟩,(loc_deep Q Z j).trans eq⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames
