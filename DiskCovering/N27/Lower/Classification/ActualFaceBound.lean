module

public import DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients

@[expose] public section

/-! A sharp upper bound for the NUMBER OF ORIGINAL faces, without an
assumed outer triangulation. Count original face-edge incidences: every
edge has at most two original faces, while each of the B distinct actual
owner-circle edges has exactly one. The original Euler identity then
gives F+B+2 ≤ 2V. Equality of a selected family with all original faces
therefore follows from reaching this cardinal bound.

This is an upper bound, not an unsupported claim that Euler alone fixes F. -/
namespace DiskCovering.N27.Classification.ActualFaceBound

open UnitDiskVoronoi VoronoiCycleFilling VoronoiFaceCoefficients
open OwnerBoundaryCoefficients
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def incidentFaces (e : Edge C.centers) : Finset C.Face :=
  Finset.univ.filter (fun f => touch f e)

def incidentEdges (f : C.Face) : Finset (Edge C.centers) :=
  Finset.univ.filter (fun e => touch f e)

def ownerEdges : Finset (Edge C.centers) := Finset.univ.image (ownerEdge C)

theorem ownerEdge_injective : Function.Injective (ownerEdge C) := by
  intro i j he
  have hval : ({C.ownerCycle.owner i,C.ownerCycle.owner (C.ownerCycle.next i)} : Finset _) =
      {C.ownerCycle.owner j,C.ownerCycle.owner (C.ownerCycle.next j)} :=
    congrArg Subtype.val he
  have hi : i=j ∨ i=C.ownerCycle.next j := by
    have hh : C.ownerCycle.owner i ∈
        ({C.ownerCycle.owner j,C.ownerCycle.owner (C.ownerCycle.next j)} : Finset _) := by
      rw [←hval]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton,C.ownerCycle.owner_injective.eq_iff]
      using hh
  have hn : C.ownerCycle.next i=j ∨ C.ownerCycle.next i=C.ownerCycle.next j := by
    have hh : C.ownerCycle.owner (C.ownerCycle.next i) ∈
        ({C.ownerCycle.owner j,C.ownerCycle.owner (C.ownerCycle.next j)} : Finset _) := by
      rw [←hval]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton,C.ownerCycle.owner_injective.eq_iff]
      using hh
  rcases hi with hi | hi
  · exact hi
  rcases hn with hn | hn
  · have hc : 3 ≤ C.ownerCycle.count := by
      rw [C.ownerCycle_count]
      have := C.owners_range.1
      omega
    exact False.elim (C.ownerCycle.next_next_ne_self hc j
      ((congrArg C.ownerCycle.next hi).symm.trans hn))
  · exact C.ownerCycle.next_injective hn

theorem ownerEdges_card : (ownerEdges C).card = C.ownerCycle.count := by
  rw [ownerEdges,Finset.card_image_of_injective _ (ownerEdge_injective C)]
  simp

theorem incident_owner_edge (i : Fin C.ownerCycle.count) :
    incidentFaces C (ownerEdge C i) = {ownerFace C i} := by
  ext f
  simp only [incidentFaces,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro hf
    have hm : C.ownerCycle.owner i ∈ f.val ∧
        C.ownerCycle.owner (C.ownerCycle.next i) ∈ f.val := by
      simpa only [touch,ownerEdge,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using hf
    exact (owner_face_exists_unique C i).choose_spec.2 f hm
  · rintro rfl
    exact ownerFace_touch C i

theorem incident_edges_three (f : C.Face) : (incidentEdges C f).card = 3 := by
  have he : incidentEdges C f = Finset.univ.image (faceEdge C.prepared.normalizedCover f) := by
    ext e
    simp only [incidentEdges,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_image]
    exact touch_iff_faceEdge C.prepared.normalizedCover f e
  rw [he,Finset.card_image_of_injective _ (faceEdge_injective C.prepared.normalizedCover f)]
  simp

theorem incidence_double_count :
    (∑ e : Edge C.centers, (incidentFaces C e).card) = 3 * Fintype.card C.Face := by
  have hrow (e : Edge C.centers) : (incidentFaces C e).card =
      ∑ f : C.Face, if touch f e then (1 : ℕ) else 0 := by
    calc
      _ = ∑ _f ∈ incidentFaces C e, (1 : ℕ) := by simp
      _ = _ := by simp only [incidentFaces,Finset.sum_filter]
  have hcol (f : C.Face) : (∑ e : Edge C.centers, if touch f e then (1 : ℕ) else 0) =
      (incidentEdges C f).card := by
    calc
      _ = ∑ _e ∈ incidentEdges C f, (1 : ℕ) := by
        simp only [incidentEdges,Finset.sum_filter]
      _ = _ := by simp
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp_rw [hcol,incident_edges_three]
  simp [Nat.mul_comm]

theorem face_edge_inequality :
    3 * Fintype.card C.Face + C.ownerCycle.count ≤ 2 * Fintype.card (Edge C.centers) := by
  have he (e : Edge C.centers) : (incidentFaces C e).card +
      (if e ∈ ownerEdges C then 1 else 0) ≤ 2 := by
    by_cases ho : e ∈ ownerEdges C
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
      rw [incident_owner_edge,Finset.card_singleton,ite_eq_left ho]
    · rw [ite_eq_right ho,add_zero]
      exact touching_faces_card_le_two C.prepared.normalizedCover e
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset (Edge C.centers))) => he e)
  have howner : (∑ e : Edge C.centers, if e ∈ ownerEdges C then (1 : ℕ) else 0) =
      C.ownerCycle.count := by
    rw [← ownerEdges_card C, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib,incidence_double_count C,howner] at hsum
  simpa [Nat.mul_comm] using hsum

/-- The original Euler identity plus genuine original incidence, valid
before an actual outer product has been selected. -/
theorem original_face_count_bound :
    Fintype.card C.Face + C.ownerCycle.count + 2 ≤ 2*C.siteCount := by
  have hi := face_edge_inequality C
  have he := C.actual_euler
  have hF : Fintype.card C.Face = (voronoiFaces C.centers).card := Fintype.card_coe _
  have hE : Fintype.card (Edge C.centers) = (voronoiEdges C.centers).card := Fintype.card_coe _
  rw [←hF,←hE] at he
  omega

theorem original_face_count_le (hsite : C.siteCount = 27) :
    Fintype.card C.Face ≤ 52-C.ownerCycle.count := by
  have h := original_face_count_bound C
  omega

/-- A selected original-face family reaching the sharp bound is all of
the original faces. This is the exact remaining cardinal gate for the
full three-clique filter; it does not hide an unproved face-count premise. -/
theorem eq_univ_of_card_bound (S : Finset C.Face)
    (hcard : 2*C.siteCount ≤ S.card+C.ownerCycle.count+2) : S = Finset.univ := by
  have h := original_face_count_bound C
  have hle : (Finset.univ : Finset C.Face).card ≤ S.card := by
    rw [Finset.card_univ]
    omega
  exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S) hle







end
end DiskCovering.N27.Classification.ActualFaceBound
