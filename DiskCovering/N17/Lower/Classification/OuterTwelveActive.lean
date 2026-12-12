module

public import DiskCovering.N17.Lower.Classification.OuterTwelveEars
public import DiskCovering.Geometry.Radial.BoundaryEarCount

@[expose] public section

/-! The retained active owners and actual mixed BB edges for B12. -/
namespace DiskCovering.N17.Lower.Classification.PreparedCover

open Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

variable {ρ : ℝ} (G : PreparedCover ρ)

def earMiddles : Finset (Fin G.boundary.count) := Finset.univ.filter G.EarMiddle
def activeOwners : Finset (Fin G.boundary.count) := Finset.univ.filter G.ActiveOwner

theorem activeOwners_card_ge_six (hB : G.boundary.count = 12) : 6 ≤ G.activeOwners.card := by
  have h := Geometry.Radial.BoundaryEarCount.twice_card_le_of_no_adjacent G.earMiddles G.next
    G.next_injective (by
      intro i hi hni
      exact G.earMiddles_not_adjacent hB i (Finset.mem_filter.mp hi).2
        (Finset.mem_filter.mp hni).2)
  have hcomp : G.activeOwners = G.earMiddlesᶜ := by
    ext i
    simp only [activeOwners, earMiddles, ActiveOwner, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl]
  rw [hcomp, Finset.card_compl]
  simp only [Fintype.card_fin] at h ⊢
  omega

/-- The active successor retains the base of each removed ear. -/
def activeNext (i : Fin G.boundary.count) : Fin G.boundary.count :=
  if G.IsEar i then G.next (G.next i) else G.next i

theorem activeNext_active (hB : G.boundary.count = 12) (i : Fin G.boundary.count) :
    G.ActiveOwner (G.activeNext i) := by
  by_cases hi : G.IsEar i
  · simp only [activeNext, hi, ite_true, ActiveOwner]
    intro hm
    exact G.ears_not_adjacent hB i hi ((G.earMiddle_next_iff (G.next i)).mp hm)
  · simp only [activeNext, hi, ite_false, ActiveOwner]
    exact fun hm => hi ((G.earMiddle_next_iff i).mp hm)

theorem activeNext_adj (i : Fin G.boundary.count) :
    VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner (G.activeNext i)) := by
  by_cases hi : G.IsEar i
  · rw [activeNext, ite_eq_left hi]
    exact hi
  · rw [activeNext, ite_eq_right hi]
    exact G.boundary_step_adj i

theorem inner_incident_face_outer_active (hB : G.boundary.count = 12)
    (f : G.Face) (hinner : ∃ v ∈ f.val, G.InnerSite v)
    (i : Fin G.boundary.count) (hi : G.boundary.owner i ∈ f.val) : G.ActiveOwner i := by
  intro hmid
  obtain ⟨v, hv, hin⟩ := hinner
  exact G.face_at_earMiddle_outer hB i hmid f hi v hv hin

/-- Every BB edge in an actual mixed face is an edge of the retained
active ring, with the original endpoint labels. -/
theorem mixed_BB_edge_active (hB : G.boundary.count = 12)
    (f : G.Face) (hinner : ∃ v ∈ f.val, G.InnerSite v)
    (i j : Fin G.boundary.count) (hne : i ≠ j)
    (hi : G.boundary.owner i ∈ f.val) (hj : G.boundary.owner j ∈ f.val) :
    G.ActiveOwner i ∧ G.ActiveOwner j ∧
      (G.activeNext i = j ∨ G.activeNext j = i) := by
  have hai := G.inner_incident_face_outer_active hB f hinner i hi
  have haj := G.inner_incident_face_outer_active hB f hinner j hj
  have hadj := f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
    (f.linkTriangle_valid G.normalized.no_three_collinear)
    (G.boundary.owner_injective.ne hne)
    (by simpa only [f.linkTriangle_vertices] using hi)
    (by simpa only [f.linkTriangle_vertices] using hj)
  refine ⟨hai, haj, ?_⟩
  have hnear := G.outer_edge_twoNear hB i j hadj
  rcases hnear with (h | h) | h | h
  · have he : j = G.next i := Fin.ext h
    have hn : ¬ G.IsEar i := by
      intro hear
      exact haj (he.symm ▸ (G.earMiddle_next_iff i).mpr hear)
    exact Or.inl (by simp only [activeNext, hn, ite_false, he])
  · have he : i = G.next j := Fin.ext h
    have hn : ¬ G.IsEar j := by
      intro hear
      exact hai (he.symm ▸ (G.earMiddle_next_iff j).mpr hear)
    exact Or.inr (by simp only [activeNext, hn, ite_false, he])
  · have he : j = G.next (G.next i) := by
      apply Fin.ext
      change j.val = (((i.val + 1) % G.boundary.count) + 1) % G.boundary.count
      simp only [hB] at h ⊢
      omega
    have hear : G.IsEar i := by
      change VoronoiAdjacent G.centers (G.boundary.owner i)
        (G.boundary.owner (G.next (G.next i)))
      rw [← he]
      exact hadj
    exact Or.inl (by simp only [activeNext, hear, ite_true, he])
  · have he : i = G.next (G.next j) := by
      apply Fin.ext
      change i.val = (((j.val + 1) % G.boundary.count) + 1) % G.boundary.count
      simp only [hB] at h ⊢
      omega
    have hear : G.IsEar j := by
      change VoronoiAdjacent G.centers (G.boundary.owner j)
        (G.boundary.owner (G.next (G.next j)))
      rw [← he]
      exact ((actualLinkSkeleton G.centers).adj_comm _ _).mp hadj
    exact Or.inr (by simp only [activeNext, hear, ite_true, he])

end
end DiskCovering.N17.Lower.Classification.PreparedCover
