module

public import DiskCovering.N26.Lower.B15.K10.Domain.Surface
public import DiskCovering.N26.Lower.B15.Core.CappedStar
public import DiskCovering.N26.Lower.Residual.MaxDegree

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.B15.Core.Residual.B15Core Classification.ActualCentral
open scoped Classical

def degreeOK (ear : Bool) (n : Nat) : Bool :=
  let d := (internal n (10 : Label)).card
  decide (d≠10 ∧ (ear=true → d≠4 ∧ d≠9))

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center)

set_option maxRecDepth 4096 in
include full in
theorem internal_edge (hm : D.m=26) (v u : Label) :
    u∈internal (Minimality.SignedFan.realMask D A hb) v ↔
    VoronoiAdjacent D.center (DiskCovering.N26.Lower.B15.Core.Residual.B15Core.label D A hb v) (DiskCovering.N26.Lower.B15.Core.Residual.B15Core.label D A hb u) := by
  let l := DiskCovering.N26.Lower.B15.Core.Residual.B15Core.label D A hb
  let q := original_card D A hb hm full
  have il := injective_labels D A hb q
  have hl := all_labels D A hb q
  constructor
  · intro h
    unfold internal at h
    obtain ⟨ne,yes⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp h).2
    obtain ⟨f,_,ok⟩ := List.any_eq_true.mp yes
    obtain ⟨bit,pair⟩ := Bool.and_eq_true_iff.mp ok
    have mem := (code_contains (original D A hb) f).mp bit
    have source := (Finset.mem_filter.mp ((Finset.mem_filter.mp mem).2)).1
    let t : D.Face := ⟨(triple f).image l,source⟩
    obtain ⟨hv,hu⟩ := of_decide_eq_true pair
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover t (il.ne (of_decide_eq_true ne))
      (Finset.mem_image_of_mem l hv) (Finset.mem_image_of_mem l hu)
  · intro adj
    have ne : v≠u := fun e => adj.1 (congrArg l e)
    obtain ⟨e,he⟩ := finiteShape.2.2.2.2.1 ({v,u}:Finset Label) (Finset.card_pair ne)
    obtain ⟨f,h⟩ := Finset.card_pos.mp ((adjacent l il hl ne e he).mpr adj)
    obtain ⟨listed,inc⟩ := Finset.mem_filter.mp h
    have both := (finiteShape.2.1 e f).1.mp inc
    rw [he] at both
    unfold internal
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ne,
      List.any_eq_true.mpr ⟨f,List.mem_finRange _,Bool.and_eq_true_iff.mpr
        ⟨(code_contains (original D A hb) f).mpr listed,decide_eq_true ⟨both (by simp),both (by simp)⟩⟩⟩⟩⟩

theorem actual_degree (hm : D.m=26) (ten : A.rim.size=10) (cap : R≤workingUpper) :
    degreeOK (Domain.Residual.B15TenDomain.hasEar (Minimality.SignedFan.realFan D A hb full)) (Minimality.SignedFan.realMask D A hb)=true := by
  let v : Label := 10
  let l := DiskCovering.N26.Lower.B15.Core.Residual.B15Core.label D A hb
  let n := Minimality.SignedFan.realMask D A hb
  have q := original_card D A hb hm full
  have deep := at_deep D A hb q v (by simp [ten,v])
  have eq : (internal n v).image l = neighbors D.center (l v) := by
    ext x
    constructor
    · rintro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact mem_neighbors.mpr ((internal_edge D A hb full hm v u).mp hu)
    · intro hx
      have adj := mem_neighbors.mp hx
      have inside : x∈Finset.univ.image l := by
        rw [all_labels D A hb q,full]
        exact mem_interiorSites.mpr (DiskCovering.N26.Lower.Residual.Star.deep_neighbor_interior deep adj)
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp inside
      exact Finset.mem_image_of_mem l ((internal_edge D A hb full hm v u).mpr adj)
  have card : (internal n v).card=(neighbors D.center (l v)).card := by
    rw [←eq,Finset.card_image_of_injective _ (injective_labels D A hb q)]
  apply decide_eq_true
  change (internal n v).card≠10 ∧ (_ → (internal n v).card≠4 ∧ (internal n v).card≠9)
  rw [card]
  refine ⟨fun h => DiskCovering.N26.Lower.Residual.Star.max_degree_excludes D cap hm deep (Or.inl ⟨hb,h⟩),?_⟩
  intro ear
  obtain ⟨f,owner⟩ := Domain.Residual.B15TenDomain.real_ear D A hb full (Minimality.SignedFan.base D A) cap ear
  exact ⟨fun h => capped_star_excludes D A cap hm hb full f owner deep (Or.inl h),
    fun h => capped_star_excludes D A cap hm hb full f owner deep (Or.inr h)⟩

end
end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore
