module

public import DiskCovering.N27.Lower.Classification.OwnerCount
public import DiskCovering.N27.Lower.Classification.OwnerCycle
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains

@[expose] public section

/-! The same original face at each true owner-cycle edge, and full-face
F₂ fillings. Boundary coefficients are transported through the actual
clipped Voronoi segment. No abstract outer face table is assumed. -/
namespace DiskCovering.N27.Classification.OwnerBoundaryCoefficients

open UnitDiskVoronoi VoronoiCycleFilling VoronoiFaceCoefficients VoronoiWalkChains
open RadialBoundaryVertices
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem owner_count_ge_two : 2 ≤ C.ownerCycle.count := by
  have h := C.owners_range.1
  rw [← C.ownerCycle_count] at h
  omega

theorem owner_step_adjacent (i : Fin C.ownerCycle.count) :
    VoronoiAdjacent C.centers (C.ownerCycle.owner i)
      (C.ownerCycle.owner (C.ownerCycle.next i)) :=
  ⟨C.ownerCycle.neighbor_labels_ne (owner_count_ge_two C) i,
    C.ownerCycle.switch i, (C.ownerCycle.switch_cells i).1,
    (C.ownerCycle.switch_cells i).2⟩

def ownerEdge (i : Fin C.ownerCycle.count) : Edge C.centers :=
  edgeOfAdjacent (owner_step_adjacent C i)

/-- The boundary switch and its inner triple give one original face.
The complete shared Voronoi segment makes this face unique. -/
theorem owner_face_exists_unique (i : Fin C.ownerCycle.count) :
    ∃! f : C.Face,
      C.ownerCycle.owner i ∈ f.val ∧
        C.ownerCycle.owner (C.ownerCycle.next i) ∈ f.val := by
  let hn := C.prepared.normalizedCover
  have hne := C.ownerCycle.neighbor_labels_ne (owner_count_ge_two C) i
  have hs := C.ownerCycle.switch_cells i
  obtain ⟨q,k,_,hki,hkj,hqi,hqj,hqk⟩ :=
    boundary_switch_has_inner_triple hn C.radius_lt_half hne
      (C.ownerCycle.switch_unit i) hs.1 hs.2
  obtain ⟨f,hf,_⟩ := triple_voronoi_tie_mem_faces C.centers hn.no_three_collinear
    hne hkj.symm hki.symm hqi hqj hqk
  refine ⟨f,⟨by rw [hf]; simp,by rw [hf]; simp⟩,?_⟩
  intro g hg
  exact BoundaryFaceIncidence.boundary_pair_face_unique hn hne
    (C.ownerCycle.switch_unit i) hs.1 hs.2 g f hg.1 hg.2
    (by rw [hf]; simp) (by rw [hf]; simp)

def ownerFace (i : Fin C.ownerCycle.count) : C.Face :=
  (owner_face_exists_unique C i).choose

theorem ownerFace_mem (i : Fin C.ownerCycle.count) :
    C.ownerCycle.owner i ∈ (ownerFace C i).val ∧
      C.ownerCycle.owner (C.ownerCycle.next i) ∈ (ownerFace C i).val :=
  (owner_face_exists_unique C i).choose_spec.1

theorem ownerFace_touch (i : Fin C.ownerCycle.count) :
    touch (ownerFace C i) (ownerEdge C i) := by
  have h := ownerFace_mem C i
  simpa only [touch,ownerEdge,edgeOfAdjacent,Finset.insert_subset_iff,
    Finset.singleton_subset_iff] using h

/-- No support restriction: annular cuts may have faces on both sides of
the central rim. They use the unique filling by ALL original faces. -/
structure FaceFilling (chain : Edge C.centers → ZMod 2) where
  coeff : C.Face → ZMod 2
  boundary : (∑ f, coeff f • faceBoundary f) = chain

def FaceFilling.of_cycle (chain : Edge C.centers → ZMod 2)
    (hcycle : (FiniteCycleFilling.incidence Edge.src Edge.dst).mulVecLin chain = 0) :
    FaceFilling C chain := by
  let h := existsUnique_actual_filling C.prepared.normalizedCover chain hcycle
  exact ⟨h.choose,h.choose_spec.1⟩

namespace FaceFilling
variable {chain : Edge C.centers → ZMod 2} (F : FaceFilling C chain)

theorem edge_equation (e : Edge C.centers) :
    edgeCoefficient F.coeff e = chain e :=
  edgeCoefficient_of_filling F.coeff chain F.boundary e

theorem two_face_equation (e : Edge C.centers) (f g : C.Face)
    (hfg : f ≠ g) (hf : touch f e) (hg : touch g e) :
    F.coeff f + F.coeff g = chain e := by
  let T : Finset C.Face := Finset.univ.filter (fun f => touch f e)
  have hsub : ({f,g} : Finset C.Face) ⊆ T := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    · have hkg := Finset.mem_singleton.mp hk
      subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
  have hT : T = {f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    have hc : T.card ≤ 2 := touching_faces_card_le_two C.prepared.normalizedCover e
    simpa only [Finset.card_pair hfg] using hc
  have he := F.edge_equation (C := C) e
  rw [edgeCoefficient_eq_filter,
    show Finset.univ.filter (fun f => touch f e) = T from rfl,
    hT,Finset.sum_pair hfg] at he
  exact he

theorem equal_across_zero (e : Edge C.centers) (hz : chain e = 0)
    (f g : C.Face) (hf : touch f e) (hg : touch g e) :
    F.coeff f = F.coeff g := by
  by_cases hfg : f = g
  · exact congrArg F.coeff hfg
  have he := (F.two_face_equation (C := C) e f g hfg hf hg).trans hz
  have hh : F.coeff f = -F.coeff g := eq_neg_of_add_eq_zero_left he
  simpa only [ZMod.neg_eq_self_mod_two] using hh

/-- Evaluate the same global chain on a genuine owner-cycle edge. -/
theorem owner_coefficient (i : Fin C.ownerCycle.count) :
    F.coeff (ownerFace C i) = chain (ownerEdge C i) := by
  have hT : Finset.univ.filter (fun f : C.Face => touch f (ownerEdge C i)) =
      {ownerFace C i} := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hf
      have hm : C.ownerCycle.owner i ∈ f.val ∧
          C.ownerCycle.owner (C.ownerCycle.next i) ∈ f.val := by
        simpa only [touch,ownerEdge,edgeOfAdjacent,Finset.insert_subset_iff,
          Finset.singleton_subset_iff] using hf
      exact (owner_face_exists_unique C i).choose_spec.2 f hm
    · rintro rfl
      exact ownerFace_touch C i
  have he := F.edge_equation (C := C) (ownerEdge C i)
  rw [edgeCoefficient_eq_filter,hT,Finset.sum_singleton] at he
  exact he

/-- If a closed chain never uses an edge through a true owner, every
original face at that owner has coefficient zero. This is actual convex
cell-frontier propagation, including the unit-circle zero seed. -/
theorem zero_at_untouched_owner (o : Fin C.siteCount) (ho : o ∈ C.owners)
    (hz : ∀ e : Edge C.centers, o ∈ e.val → chain e = 0)
    (f : C.Face) (hof : o ∈ f.val) : F.coeff f = 0 := by
  apply boundary_site_faces_zero C.prepared.normalizedCover F.coeff o ho _ f hof
  intro e hoe
  exact (F.edge_equation (C := C) e).trans (hz e hoe)

end FaceFilling




end
end DiskCovering.N27.Classification.OwnerBoundaryCoefficients

