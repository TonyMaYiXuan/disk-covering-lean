module

public import DiskCovering.N17.Lower.Classification.OuterTriangleFilling

@[expose] public section

/-! Every actual span-two outer chord in the twelve-owner branch is an
actual triangular ear.  This includes its original face and full star. -/
namespace DiskCovering.N17.Lower.Classification
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open scoped BigOperators

namespace OuterEarIndices

open DiskCovering.N17.Lower.Classification.PreparedCover

def next12 (i : ℕ) : ℕ := (i + 1) % 12

theorem twelve_distinct : ∀ i : Fin 12,
    i.val ≠ next12 i.val ∧ i.val ≠ next12 (next12 i.val) ∧
    next12 i.val ≠ next12 (next12 i.val) ∧
    ¬ OneNear 12 i.val (next12 (next12 i.val)) := by
  unfold next12 OneNear
  decide +kernel

theorem common_neighbor_two : ∀ i k : Fin 12,
    k.val ≠ i.val → k.val ≠ next12 (next12 i.val) →
    TwoNear 12 i.val k.val → TwoNear 12 (next12 (next12 i.val)) k.val →
    k.val = next12 i.val := by
  unfold next12 TwoNear OneNear
  decide +kernel

theorem common_neighbor_one : ∀ i k : Fin 12,
    k.val ≠ i.val → k.val ≠ next12 i.val →
    TwoNear 12 i.val k.val → TwoNear 12 (next12 i.val) k.val →
    next12 k.val = i.val ∨ k.val = next12 (next12 i.val) := by
  unfold next12 TwoNear OneNear
  decide +kernel

theorem four_distinct : ∀ i : Fin 12,
    next12 (next12 (next12 i.val)) ≠ i.val ∧
    next12 (next12 (next12 i.val)) ≠ next12 i.val ∧
    next12 (next12 (next12 i.val)) ≠ next12 (next12 i.val) := by
  unfold next12
  decide +kernel


end OuterEarIndices

noncomputable section

open scoped Classical

namespace PreparedCover
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem twelve_next_distinct (hB : G.boundary.count = 12) (i : Fin G.boundary.count) :
    i ≠ G.next i ∧ i ≠ G.next (G.next i) ∧ G.next i ≠ G.next (G.next i) := by
  let j : Fin 12 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  have h := DiskCovering.N17.Lower.Classification.OuterEarIndices.twelve_distinct j
  simp only [DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, j] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro he
    have hv := congrArg Fin.val he
    simp only [next, Fin.val_mk, hB] at hv
    tauto

theorem twelve_chord_not_boundary (hB : G.boundary.count = 12) (i : Fin G.boundary.count) :
    ¬ G.BoundaryPair (G.boundary.owner i) (G.boundary.owner (G.next (G.next i))) := by
  have hne := G.boundary.owner_injective.ne (G.twelve_next_distinct hB i).2.1
  intro hpair
  obtain ⟨k, hk | hk⟩ := (G.boundaryPair_iff_neighbors hne).mp hpair
  · have hi : i = k := G.boundary.owner_injective hk.1
    have hn := G.boundary.owner_injective hk.2
    subst k
    exact (G.twelve_next_distinct hB i).2.2 hn.symm
  · have hk' := G.boundary.owner_injective hk.1
    have hi := G.boundary.owner_injective hk.2
    have hv := congrArg Fin.val (hi.trans (congrArg G.next hk'.symm))
    let j : Fin 12 := ⟨i.val, by simpa only [hB] using i.isLt⟩
    have hf := (DiskCovering.N17.Lower.Classification.OuterEarIndices.four_distinct j).1
    simp only [next, Fin.val_mk, hB] at hv
    exact hf (by simpa only [DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, j] using hv.symm)

def IsEar (i : Fin G.boundary.count) : Prop :=
  VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner (G.next (G.next i)))

def EarMiddle (i : Fin G.boundary.count) : Prop :=
  ∃ j : Fin G.boundary.count, G.IsEar j ∧ G.next j = i

def ActiveOwner (i : Fin G.boundary.count) : Prop := ¬ G.EarMiddle i

theorem earMiddle_next_iff (i : Fin G.boundary.count) :
    G.EarMiddle (G.next i) ↔ G.IsEar i := by
  constructor
  · rintro ⟨j, hj, he⟩
    exact G.next_injective he ▸ hj
  · intro h
    exact ⟨i, h, rfl⟩

/-- Two actual span-at-most-two outer edges determine the common
middle owner of a span-two chord. -/
theorem twelve_common_neighbor (hB : G.boundary.count = 12)
    (i k : Fin G.boundary.count)
    (hik : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner k))
    (hck : VoronoiAdjacent G.centers (G.boundary.owner (G.next (G.next i)))
      (G.boundary.owner k)) : k = G.next i := by
  let c := G.next (G.next i)
  let i' : Fin 12 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  let k' : Fin 12 := ⟨k.val, by simpa only [hB] using k.isLt⟩
  have hki : k'.val ≠ i'.val := by
    intro he
    exact hik.1 (congrArg G.boundary.owner (Fin.ext he.symm))
  have hkc : k'.val ≠ DiskCovering.N17.Lower.Classification.OuterEarIndices.next12 (DiskCovering.N17.Lower.Classification.OuterEarIndices.next12 i'.val) := by
    intro he
    have he' : k = c := Fin.ext (by simpa only [c, next, Fin.val_mk, hB,
      DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, i', k'] using he)
    exact hck.1 (congrArg G.boundary.owner he'.symm)
  have hkm := DiskCovering.N17.Lower.Classification.OuterEarIndices.common_neighbor_two i' k' hki hkc
    (by simpa only [hB, i', k'] using G.outer_edge_twoNear hB i k hik)
    (by simpa only [hB, c, next, Fin.val_mk, DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, i', k'] using
      G.outer_edge_twoNear hB c k hck)
  have hkm' : k = G.next i := Fin.ext
    (by simpa only [next, Fin.val_mk, hB, DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, i', k'] using hkm)
  exact hkm'

/-- The outer third vertex at a span-two chord is forced by the actual
span bound, independently of any filling or side convention. -/
theorem outer_face_at_two_chord (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (f : G.Face)
    (hi : G.boundary.owner i ∈ f.val)
    (hc : G.boundary.owner (G.next (G.next i)) ∈ f.val)
    (hout : ∀ v ∈ f.val, ¬ G.InnerSite v) :
    f.val = {G.boundary.owner i, G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))} := by
  have hn := G.twelve_next_distinct hB i
  have ho01 := G.boundary.owner_injective.ne hn.1
  have ho02 := G.boundary.owner_injective.ne hn.2.1
  have ho12 := G.boundary.owner_injective.ne hn.2.2
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases hvi : v = G.boundary.owner i
    · exact Or.inl hvi
    by_cases hvc : v = G.boundary.owner (G.next (G.next i))
    · exact Or.inr (Or.inr hvc)
    have hvout : v ∈ unitBoundaryCells G.centers := by
      simpa only [InnerSite,not_not] using hout v hv
    obtain ⟨k,hk⟩ := (G.boundary.owner_range v).mp hvout
    have hik : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner k) := by
      apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
        (f.linkTriangle_valid G.normalized.no_three_collinear)
      · intro h
        exact hvi (hk.symm.trans h.symm)
      · simpa only [f.linkTriangle_vertices] using hi
      · simpa only [f.linkTriangle_vertices,hk] using hv
    have hck : VoronoiAdjacent G.centers (G.boundary.owner (G.next (G.next i)))
        (G.boundary.owner k) := by
      apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
        (f.linkTriangle_valid G.normalized.no_three_collinear)
      · intro h
        exact hvc (hk.symm.trans h.symm)
      · simpa only [f.linkTriangle_vertices] using hc
      · simpa only [f.linkTriangle_vertices,hk] using hv
    have hm := G.twelve_common_neighbor hB i k hik hck
    exact Or.inr (Or.inl (hk.symm.trans (congrArg G.boundary.owner hm)))
  · rw [f.card]
    simp [ho01,ho02,ho12]

theorem ear_face_exists (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    ∃ f : G.Face, f.val = {G.boundary.owner i, G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))} := by
  obtain ⟨S⟩ := G.supported_cycle_exists
  let T : G.EdgeTriangle := ⟨G.boundary.owner i, G.boundary.owner (G.next i),
    G.boundary.owner (G.next (G.next i)), G.boundary_step_adj i,
    G.boundary_step_adj (G.next i), hear⟩
  obtain ⟨f, hi, hc, hout⟩ := T.chord_has_outer_face S
    (G.outer_owner_not_inner i) (G.outer_owner_not_inner (G.next i))
    (G.outer_owner_not_inner (G.next (G.next i))) (G.twelve_chord_not_boundary hB i)
  exact ⟨f, G.outer_face_at_two_chord hB i f hi hc hout⟩

def earFace (hB : G.boundary.count = 12) (i : Fin G.boundary.count) (hear : G.IsEar i) : G.Face :=
  Classical.choose (G.ear_face_exists hB i hear)

theorem earFace_val (hB : G.boundary.count = 12) (i : Fin G.boundary.count) (hear : G.IsEar i) :
    (G.earFace hB i hear).val = {G.boundary.owner i, G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))} :=
  Classical.choose_spec (G.ear_face_exists hB i hear)

theorem earFace_outer (hB : G.boundary.count = 12) (i : Fin G.boundary.count) (hear : G.IsEar i)
    (v : Fin 17) (hv : v ∈ (G.earFace hB i hear).val) : ¬ G.InnerSite v := by
  rw [G.earFace_val] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> exact G.outer_owner_not_inner _

/-- The ear's two edges at its middle are original boundary edges.  Their
unique faces isolate this one face in the middle's connected actual link. -/
theorem face_at_ear_middle (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (hear : G.IsEar i) (g : G.Face)
    (hg : G.boundary.owner (G.next i) ∈ g.val) : g = G.earFace hB i hear := by
  let f := G.earFace hB i hear
  have hf : f.val = {G.boundary.owner i, G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))} := G.earFace_val hB i hear
  have hm : G.boundary.owner (G.next i) ∈ f.val := by rw [hf]; simp
  have hfixed (a : Fin 17) (q : G.Face)
      (hadj : VoronoiAdjacent G.centers (G.boundary.owner (G.next i)) a)
      (haf : a ∈ f.val) (hmq : G.boundary.owner (G.next i) ∈ q.val) (haq : a ∈ q.val) : q = f := by
    rw [hf] at haf
    simp only [Finset.mem_insert, Finset.mem_singleton] at haf
    rcases haf with rfl | rfl | rfl
    · exact G.boundary_pair_face_unique (G.adjacent_owners_ne i) (G.boundaryPair_next i)
        q f haq hmq (by rw [hf]; simp) hm
    · exact (hadj.1 rfl).elim
    · exact G.boundary_pair_face_unique (G.adjacent_owners_ne (G.next i))
        (G.boundaryPair_next (G.next i)) q f hmq haq hm (by rw [hf]; simp)
  have hglue : ∀ a (q r : G.Face),
      VoronoiAdjacent G.centers (G.boundary.owner (G.next i)) a →
      G.boundary.owner (G.next i) ∈ q.val → a ∈ q.val →
      G.boundary.owner (G.next i) ∈ r.val → a ∈ r.val → (q = f) = (r = f) := by
    intro a q r hadj hmq haq hmr har
    apply propext
    constructor
    · intro hq
      subst q
      exact hfixed a r hadj haq hmr har
    · intro hr
      subst r
      exact hfixed a q hadj har hmq haq
  have hlabels := G.actualFace_labels_at_vertex G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
    (fun q : G.Face => q = f) (G.boundary.owner (G.next i)) hglue g f hg hm
  exact Eq.mpr hlabels rfl

theorem ear_middle_neighbors (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (hear : G.IsEar i) (v : Fin 17)
    (hadj : VoronoiAdjacent G.centers (G.boundary.owner (G.next i)) v) :
    v = G.boundary.owner i ∨ v = G.boundary.owner (G.next (G.next i)) := by
  obtain ⟨f, hm, hv⟩ := G.adjacent_pair_face_exists hadj
  rw [G.face_at_ear_middle hB i hear f hm, G.earFace_val] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · exact Or.inl h
  · exact (hadj.1 h.symm).elim
  · exact Or.inr h

theorem ear_middle_no_inner_neighbor (hB : G.boundary.count = 12)
    (m : Fin G.boundary.count) (hm : G.EarMiddle m) (v : Fin 17) (hv : G.InnerSite v) :
    ¬ VoronoiAdjacent G.centers (G.boundary.owner m) v := by
  obtain ⟨i, hi, rfl⟩ := hm
  intro hadj
  rcases G.ear_middle_neighbors hB i hi v hadj with h | h
  · exact G.outer_owner_not_inner i (h ▸ hv)
  · exact G.outer_owner_not_inner (G.next (G.next i)) (h ▸ hv)

/-- Every face touching an ear middle is the all-outer ear. -/
theorem face_at_earMiddle_outer (hB : G.boundary.count = 12)
    (m : Fin G.boundary.count) (hm : G.EarMiddle m) (f : G.Face)
    (hmem : G.boundary.owner m ∈ f.val) : ∀ v ∈ f.val, ¬ G.InnerSite v := by
  obtain ⟨i, hi, rfl⟩ := hm
  rw [G.face_at_ear_middle hB i hi f hmem]
  exact G.earFace_outer hB i hi

theorem ears_not_adjacent (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (hi : G.IsEar i) : ¬ G.IsEar (G.next i) := by
  intro hj
  let f := G.earFace hB (G.next i) hj
  have hmf : G.boundary.owner (G.next i) ∈ f.val := by
    rw [G.earFace_val]; simp
  have hfar : G.boundary.owner (G.next (G.next (G.next i))) ∈ f.val := by
    rw [G.earFace_val]; simp
  rw [G.face_at_ear_middle hB i hi f hmf, G.earFace_val] at hfar
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfar
  let j : Fin 12 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  have hdistinct := DiskCovering.N17.Lower.Classification.OuterEarIndices.four_distinct j
  simp only [DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, j] at hdistinct
  rcases hfar with h | h | h
  all_goals
    have he := congrArg Fin.val (G.boundary.owner_injective h)
    simp only [next, Fin.val_mk, hB] at he
    tauto

theorem earMiddles_not_adjacent (hB : G.boundary.count = 12)
    (m : Fin G.boundary.count) (hm : G.EarMiddle m) : ¬ G.EarMiddle (G.next m) := by
  obtain ⟨i, hi, rfl⟩ := hm
  intro hn
  exact G.ears_not_adjacent hB i hi ((G.earMiddle_next_iff (G.next i)).mp hn)

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
