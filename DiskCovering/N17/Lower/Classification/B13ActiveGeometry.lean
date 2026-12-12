module

public import DiskCovering.N17.Lower.Classification.B13SpanThree
meta import DiskCovering.N17.Lower.Classification.B13SpanThree

@[expose] public section

/-! Real B13 active-ring geometry after the proved span-three exclusion.
The definitions of ear middles and the skip successor are the same
actual predicates used by the B12 active ring.  Only the small finite
cyclic-index facts change from twelve to thirteen positions. -/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

namespace B13ActiveIndices

open DiskCovering.N17.Lower.Classification.PreparedCover

def next13 (i : ℕ) : ℕ := (i+1)%13

theorem thirteen_distinct : ∀ i : Fin 13,
    i.val≠next13 i.val ∧ i.val≠next13 (next13 i.val) ∧
    next13 i.val≠next13 (next13 i.val) ∧
    ¬OneNear 13 i.val (next13 (next13 i.val)) := by
  unfold OneNear
  native_decide

theorem common_neighbor_two : ∀ i k : Fin 13,
    k.val≠i.val → k.val≠next13 (next13 i.val) →
    TwoNear 13 i.val k.val → TwoNear 13 (next13 (next13 i.val)) k.val →
    k.val=next13 i.val := by
  unfold TwoNear OneNear
  native_decide

theorem common_neighbor_one : ∀ i k : Fin 13,
    k.val≠i.val → k.val≠next13 i.val →
    TwoNear 13 i.val k.val → TwoNear 13 (next13 i.val) k.val →
    next13 k.val=i.val ∨ k.val=next13 (next13 i.val) := by
  unfold TwoNear OneNear
  native_decide

theorem four_distinct : ∀ i : Fin 13,
    next13 (next13 (next13 i.val))≠i.val ∧
    next13 (next13 (next13 i.val))≠next13 i.val ∧
    next13 (next13 (next13 i.val))≠next13 (next13 i.val) := by native_decide

end B13ActiveIndices

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical

noncomputable section

namespace PreparedCover
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem thirteen_next_distinct (hB : G.boundary.count = 13) (i : Fin G.boundary.count) :
    i ≠ G.next i ∧ i ≠ G.next (G.next i) ∧ G.next i ≠ G.next (G.next i) := by
  let j : Fin 13 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  have h := DiskCovering.N17.Lower.Classification.B13ActiveIndices.thirteen_distinct j
  simp only [DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, j] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro he
    have hv := congrArg Fin.val he
    simp only [next, Fin.val_mk, hB] at hv
    tauto

theorem thirteen_chord_not_boundary (hB : G.boundary.count = 13) (i : Fin G.boundary.count) :
    ¬ G.BoundaryPair (G.boundary.owner i) (G.boundary.owner (G.next (G.next i))) := by
  have hne := G.boundary.owner_injective.ne (G.thirteen_next_distinct hB i).2.1
  intro hpair
  obtain ⟨k, hk | hk⟩ := (G.boundaryPair_iff_neighbors hne).mp hpair
  · have hi : i = k := G.boundary.owner_injective hk.1
    have hn := G.boundary.owner_injective hk.2
    subst k
    exact (G.thirteen_next_distinct hB i).2.2 hn.symm
  · have hk' := G.boundary.owner_injective hk.1
    have hi := G.boundary.owner_injective hk.2
    have hv := congrArg Fin.val (hi.trans (congrArg G.next hk'.symm))
    let j : Fin 13 := ⟨i.val, by simpa only [hB] using i.isLt⟩
    have hf := (DiskCovering.N17.Lower.Classification.B13ActiveIndices.four_distinct j).1
    simp only [next, Fin.val_mk, hB] at hv
    exact hf (by simpa only [DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, j] using hv.symm)

theorem thirteen_outer_face_at_two_chord (hB : G.boundary.count = 13)
    (i : Fin G.boundary.count) (f : G.Face)
    (hi : G.boundary.owner i ∈ f.val)
    (hc : G.boundary.owner (G.next (G.next i)) ∈ f.val)
    (hout : ∀ v ∈ f.val, ¬ G.InnerSite v) :
    f.val = {G.boundary.owner i, G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))} := by
  have hne := G.boundary.owner_injective.ne (G.thirteen_next_distinct hB i).2.1
  let c := G.next (G.next i)
  have hs := f.linkTriangle.third_spec (actualLinkSkeleton G.centers)
    (f.linkTriangle_valid G.normalized.no_three_collinear) _ _ hne
    (by simpa only [f.linkTriangle_vertices] using hi)
    (by simpa only [f.linkTriangle_vertices] using hc)
  let v := f.linkTriangle.thirdVertex (G.boundary.owner i) (G.boundary.owner c)
  have hv : v ∈ f.val := by simpa only [f.linkTriangle_vertices] using hs.1
  have hvout : v ∈ unitBoundaryCells G.centers := by
    simpa only [InnerSite, not_not] using hout v hv
  obtain ⟨k, hk⟩ := (G.boundary.owner_range v).mp hvout
  have hik : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner k) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear)
    · simpa only [hk] using hs.2.1.symm
    · simpa only [f.linkTriangle_vertices] using hi
    · simpa only [f.linkTriangle_vertices, hk] using hv
  have hck : VoronoiAdjacent G.centers (G.boundary.owner c) (G.boundary.owner k) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear)
    · simpa only [hk] using hs.2.2.1.symm
    · simpa only [f.linkTriangle_vertices] using hc
    · simpa only [f.linkTriangle_vertices, hk] using hv
  let i' : Fin 13 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  let k' : Fin 13 := ⟨k.val, by simpa only [hB] using k.isLt⟩
  have hki : k'.val ≠ i'.val := by
    intro he
    exact hik.1 (congrArg G.boundary.owner (Fin.ext he.symm))
  have hkc : k'.val ≠ DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13 (DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13 i'.val) := by
    intro he
    have he' : k = c := Fin.ext (by simpa only [c, next, Fin.val_mk, hB,
      DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, i', k'] using he)
    exact hck.1 (congrArg G.boundary.owner he'.symm)
  have hkm := DiskCovering.N17.Lower.Classification.B13ActiveIndices.common_neighbor_two i' k' hki hkc
    (by simpa only [hB, i', k'] using G.thirteen_outer_edge_twoNear hB i k hik)
    (by simpa only [hB, c, next, Fin.val_mk, DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, i', k'] using
      G.thirteen_outer_edge_twoNear hB c k hck)
  have hkm' : k = G.next i := Fin.ext
    (by simpa only [next, Fin.val_mk, hB, DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, i', k'] using hkm)
  have heq : f.val = {G.boundary.owner i, G.boundary.owner c, v} := by
    simpa only [f.linkTriangle_vertices] using hs.2.2.2
  rw [heq, ← hk, hkm']
  exact congrArg (insert (G.boundary.owner i)) (Finset.pair_comm _ _)

def thirteenEarFace (hB : G.boundary.count = 13) (i : Fin G.boundary.count) (hear : G.IsEar i) : G.Face :=
  Classical.choose (G.thirteen_ear_face_exists hB i hear)

theorem thirteenEarFace_val (hB : G.boundary.count = 13) (i : Fin G.boundary.count) (hear : G.IsEar i) :
    (G.thirteenEarFace hB i hear).val = {G.boundary.owner i, G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))} :=
  Classical.choose_spec (G.thirteen_ear_face_exists hB i hear)

theorem thirteenEarFace_outer (hB : G.boundary.count = 13) (i : Fin G.boundary.count) (hear : G.IsEar i)
    (v : Fin 17) (hv : v ∈ (G.thirteenEarFace hB i hear).val) : ¬ G.InnerSite v := by
  rw [G.thirteenEarFace_val] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> exact G.outer_owner_not_inner _

theorem thirteen_face_at_ear_middle (hB : G.boundary.count = 13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) (g : G.Face)
    (hg : G.boundary.owner (G.next i) ∈ g.val) : g = G.thirteenEarFace hB i hear :=
  G.face_at_true_ear_middle i (G.thirteenEarFace hB i hear)
    (G.thirteenEarFace_val hB i hear) g hg

theorem thirteen_ear_middle_neighbors (hB : G.boundary.count = 13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) (v : Fin 17)
    (hadj : VoronoiAdjacent G.centers (G.boundary.owner (G.next i)) v) :
    v = G.boundary.owner i ∨ v = G.boundary.owner (G.next (G.next i)) := by
  obtain ⟨f, hm, hv⟩ := G.adjacent_pair_face_exists hadj
  rw [G.thirteen_face_at_ear_middle hB i hear f hm, G.thirteenEarFace_val] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · exact Or.inl h
  · exact (hadj.1 h.symm).elim
  · exact Or.inr h

theorem thirteen_ear_middle_no_inner_neighbor (hB : G.boundary.count = 13)
    (m : Fin G.boundary.count) (hm : G.EarMiddle m) (v : Fin 17) (hv : G.InnerSite v) :
    ¬ VoronoiAdjacent G.centers (G.boundary.owner m) v := by
  obtain ⟨i, hi, rfl⟩ := hm
  intro hadj
  rcases G.thirteen_ear_middle_neighbors hB i hi v hadj with h | h
  · exact G.outer_owner_not_inner i (h ▸ hv)
  · exact G.outer_owner_not_inner (G.next (G.next i)) (h ▸ hv)

theorem thirteen_face_at_earMiddle_outer (hB : G.boundary.count = 13)
    (m : Fin G.boundary.count) (hm : G.EarMiddle m) (f : G.Face)
    (hmem : G.boundary.owner m ∈ f.val) : ∀ v ∈ f.val, ¬ G.InnerSite v := by
  obtain ⟨i, hi, rfl⟩ := hm
  rw [G.thirteen_face_at_ear_middle hB i hi f hmem]
  exact G.thirteenEarFace_outer hB i hi

theorem thirteen_ears_not_adjacent (hB : G.boundary.count = 13)
    (i : Fin G.boundary.count) (hi : G.IsEar i) : ¬ G.IsEar (G.next i) := by
  intro hj
  let f := G.thirteenEarFace hB (G.next i) hj
  have hmf : G.boundary.owner (G.next i) ∈ f.val := by
    rw [G.thirteenEarFace_val]; simp
  have hfar : G.boundary.owner (G.next (G.next (G.next i))) ∈ f.val := by
    rw [G.thirteenEarFace_val]; simp
  rw [G.thirteen_face_at_ear_middle hB i hi f hmf, G.thirteenEarFace_val] at hfar
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfar
  let j : Fin 13 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  have hdistinct := DiskCovering.N17.Lower.Classification.B13ActiveIndices.four_distinct j
  simp only [DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, j] at hdistinct
  rcases hfar with h | h | h
  all_goals
    have he := congrArg Fin.val (G.boundary.owner_injective h)
    simp only [next, Fin.val_mk, hB] at he
    tauto

theorem thirteen_earMiddles_not_adjacent (hB : G.boundary.count = 13)
    (m : Fin G.boundary.count) (hm : G.EarMiddle m) : ¬ G.EarMiddle (G.next m) := by
  obtain ⟨i, hi, rfl⟩ := hm
  intro hn
  exact G.thirteen_ears_not_adjacent hB i hi ((G.earMiddle_next_iff (G.next i)).mp hn)

theorem thirteen_activeOwners_card_ge_six (hB : G.boundary.count = 13) : 6 ≤ G.activeOwners.card := by
  have h := DiskCovering.Geometry.Radial.BoundaryEarCount.twice_card_le_of_no_adjacent G.earMiddles G.next
    G.next_injective (by
      intro i hi hni
      exact G.thirteen_earMiddles_not_adjacent hB i (Finset.mem_filter.mp hi).2
        (Finset.mem_filter.mp hni).2)
  have hcomp : G.activeOwners = G.earMiddlesᶜ := by
    ext i
    simp only [activeOwners, earMiddles, ActiveOwner, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl]
  rw [hcomp, Finset.card_compl]
  simp only [Fintype.card_fin] at h ⊢
  omega

theorem thirteen_activeNext_active (hB : G.boundary.count = 13) (i : Fin G.boundary.count) :
    G.ActiveOwner (G.activeNext i) := by
  by_cases hi : G.IsEar i
  · simp only [activeNext, hi, ite_true, ActiveOwner]
    intro hm
    exact G.thirteen_ears_not_adjacent hB i hi ((G.earMiddle_next_iff (G.next i)).mp hm)
  · simp only [activeNext, hi, ite_false, ActiveOwner]
    exact fun hm => hi ((G.earMiddle_next_iff i).mp hm)

theorem thirteen_inner_incident_face_outer_active (hB : G.boundary.count = 13)
    (f : G.Face) (hinner : ∃ v ∈ f.val, G.InnerSite v)
    (i : Fin G.boundary.count) (hi : G.boundary.owner i ∈ f.val) : G.ActiveOwner i := by
  intro hmid
  obtain ⟨v, hv, hin⟩ := hinner
  exact G.thirteen_face_at_earMiddle_outer hB i hmid f hi v hv hin

theorem thirteen_mixed_BB_edge_active (hB : G.boundary.count = 13)
    (f : G.Face) (hinner : ∃ v ∈ f.val, G.InnerSite v)
    (i j : Fin G.boundary.count) (hne : i ≠ j)
    (hi : G.boundary.owner i ∈ f.val) (hj : G.boundary.owner j ∈ f.val) :
    G.ActiveOwner i ∧ G.ActiveOwner j ∧
      (G.activeNext i = j ∨ G.activeNext j = i) := by
  have hai := G.thirteen_inner_incident_face_outer_active hB f hinner i hi
  have haj := G.thirteen_inner_incident_face_outer_active hB f hinner j hj
  have hadj := f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
    (f.linkTriangle_valid G.normalized.no_three_collinear)
    (G.boundary.owner_injective.ne hne)
    (by simpa only [f.linkTriangle_vertices] using hi)
    (by simpa only [f.linkTriangle_vertices] using hj)
  refine ⟨hai, haj, ?_⟩
  have hnear := G.thirteen_outer_edge_twoNear hB i j hadj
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
      simpa only [IsEar, ← he, actualLinkSkeleton, voronoiDualGraph] using hadj
    exact Or.inl (by simp only [activeNext, hear, ite_true, he])
  · have he : i = G.next (G.next j) := by
      apply Fin.ext
      change i.val = (((j.val + 1) % G.boundary.count) + 1) % G.boundary.count
      simp only [hB] at h ⊢
      omega
    have hear : G.IsEar j := by
      simpa only [IsEar, ← he, actualLinkSkeleton, voronoiDualGraph] using hadj.symm
    exact Or.inr (by simp only [activeNext, hear, ite_true, he])

theorem thirteen_activeNext_injective_on_active (_hB : G.boundary.count = 13)
    (i j : Fin G.boundary.count) (hi : G.ActiveOwner i) (hj : G.ActiveOwner j)
    (heq : G.activeNext i = G.activeNext j) : i = j := by
  by_cases hei : G.IsEar i <;> by_cases hej : G.IsEar j
  · simp only [activeNext, hei, hej, ite_true] at heq
    exact G.next_injective (G.next_injective heq)
  · simp only [activeNext, hei, hej, ite_true, ite_false] at heq
    have he : G.next i = j := G.next_injective heq
    exact (hj ⟨i, hei, he⟩).elim
  · simp only [activeNext, hei, hej, ite_true, ite_false] at heq
    have he : i = G.next j := G.next_injective heq
    exact (hi ⟨j, hej, he.symm⟩).elim
  · simp only [activeNext, hei, hej, ite_false] at heq
    exact G.next_injective heq

theorem thirteen_outer_face_at_boundary_edge_middle (hB : G.boundary.count = 13)
    (i : Fin G.boundary.count) (f : G.Face)
    (hi : G.boundary.owner i ∈ f.val) (hn : G.boundary.owner (G.next i) ∈ f.val)
    (hout : ∀ v ∈ f.val, ¬ G.InnerSite v) :
    G.EarMiddle i ∨ G.EarMiddle (G.next i) := by
  have hs := f.linkTriangle.third_spec (actualLinkSkeleton G.centers)
    (f.linkTriangle_valid G.normalized.no_three_collinear) _ _ (G.adjacent_owners_ne i)
    (by simpa only [f.linkTriangle_vertices] using hi)
    (by simpa only [f.linkTriangle_vertices] using hn)
  let v := f.linkTriangle.thirdVertex (G.boundary.owner i) (G.boundary.owner (G.next i))
  have hv : v ∈ f.val := by simpa only [f.linkTriangle_vertices] using hs.1
  have hvout : v ∈ unitBoundaryCells G.centers := by
    simpa only [InnerSite, not_not] using hout v hv
  obtain ⟨k, hk⟩ := (G.boundary.owner_range v).mp hvout
  have hik : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner k) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear)
    · simpa only [hk] using hs.2.1.symm
    · simpa only [f.linkTriangle_vertices] using hi
    · simpa only [f.linkTriangle_vertices, hk] using hv
  have hnk : VoronoiAdjacent G.centers (G.boundary.owner (G.next i)) (G.boundary.owner k) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear)
    · simpa only [hk] using hs.2.2.1.symm
    · simpa only [f.linkTriangle_vertices] using hn
    · simpa only [f.linkTriangle_vertices, hk] using hv
  let i' : Fin 13 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  let k' : Fin 13 := ⟨k.val, by simpa only [hB] using k.isLt⟩
  have hki : k'.val ≠ i'.val := by
    intro he
    exact hik.1 (congrArg G.boundary.owner (Fin.ext he.symm))
  have hkn : k'.val ≠ DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13 i'.val := by
    intro he
    have he' : k = G.next i := Fin.ext (by simpa only [next, Fin.val_mk, hB,
      DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, i', k'] using he)
    exact hnk.1 (congrArg G.boundary.owner he'.symm)
  have hcommon := DiskCovering.N17.Lower.Classification.B13ActiveIndices.common_neighbor_one i' k' hki hkn
    (by simpa only [hB, i', k'] using G.thirteen_outer_edge_twoNear hB i k hik)
    (by simpa only [hB, next, Fin.val_mk, DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, i', k'] using
      G.thirteen_outer_edge_twoNear hB (G.next i) k hnk)
  rcases hcommon with h | h
  · have he : G.next k = i := Fin.ext
      (by simpa only [next, Fin.val_mk, hB, DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, i', k'] using h)
    have hear : G.IsEar k := by
      change VoronoiAdjacent G.centers (G.boundary.owner k)
        (G.boundary.owner (G.next (G.next k)))
      rw [he]
      exact voronoiDualGraph_symmetric G.centers hnk
    exact Or.inl ⟨k, hear, he⟩
  · have he : k = G.next (G.next i) := Fin.ext
      (by simpa only [next, Fin.val_mk, hB, DiskCovering.N17.Lower.Classification.B13ActiveIndices.next13, i', k'] using h)
    have hear : G.IsEar i := by simpa only [IsEar, he] using hik
    exact Or.inr ⟨i, hear, rfl⟩

theorem thirteen_active_edge_unique_mixed_face (hB : G.boundary.count = 13)
    (i : Fin G.boundary.count) (hi : G.ActiveOwner i) :
    ∃! f : G.Face, G.boundary.owner i ∈ f.val ∧
      G.boundary.owner (G.activeNext i) ∈ f.val ∧
      ∃ v ∈ f.val, G.InnerSite v := by
  by_cases hear : G.IsEar i
  · have hnext : G.activeNext i = G.next (G.next i) := by simp only [activeNext, hear, ite_true]
    let ear := G.thirteenEarFace hB i hear
    let faces : Finset G.Face := Finset.univ.filter
      (fun f => s(G.boundary.owner i, G.boundary.owner (G.next (G.next i))) ∈ f.linkTriangle.edges)
    have hear_mem : ear ∈ faces := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply (ear.linkTriangle_edge _ _).mpr
      refine ⟨hear.1, ?_, ?_⟩ <;> rw [G.thirteenEarFace_val] <;> simp
    have hcard : faces.card = 2 := by
      have h := G.actualLink_pair_incidence G.normalized.no_three_collinear
        G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter _ _ hear
      have hn : ({G.boundary.owner i, G.boundary.owner (G.next (G.next i))} : Finset (Fin 17)) ∉
          G.boundaryEdges := fun hm => G.thirteen_chord_not_boundary hB i
            ((G.pair_mem_boundaryEdges hear.1).mp hm)
      simpa only [faces, hn, ite_false] using h
    have herase : (faces.erase ear).card = 1 := by
      rw [Finset.card_erase_of_mem hear_mem, hcard]
    obtain ⟨f, hf, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp herase
    have hf' := Finset.mem_erase.mp hf
    have hfedge := (Finset.mem_filter.mp hf'.2).2
    have hends := (f.linkTriangle_edge _ _).mp hfedge
    have hinner : ∃ v ∈ f.val, G.InnerSite v := by
      by_contra hn
      have hout : ∀ v ∈ f.val, ¬ G.InnerSite v := by
        intro v hv hin
        exact hn ⟨v, hv, hin⟩
      have hval := G.thirteen_outer_face_at_two_chord hB i f hends.2.1 hends.2.2 hout
      exact hf'.1 (Subtype.ext (hval.trans (G.thirteenEarFace_val hB i hear).symm))
    refine ⟨f, ⟨hends.2.1, by simpa only [hnext] using hends.2.2, hinner⟩, ?_⟩
    intro g hg
    apply huniq g
    apply Finset.mem_erase.mpr
    constructor
    · intro he
      obtain ⟨v, hv, hin⟩ := hg.2.2
      rw [he] at hv
      exact G.thirteenEarFace_outer hB i hear v hv hin
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (g.linkTriangle_edge _ _).mpr ⟨hear.1, hg.1, ?_⟩⟩
      simpa only [hnext] using hg.2.1
  · have hnext : G.activeNext i = G.next i := by simp only [activeNext, hear, ite_false]
    have hnactive : G.ActiveOwner (G.next i) := by
      simpa only [hnext] using G.thirteen_activeNext_active hB i
    obtain ⟨f, hf, huniq⟩ := G.actualLink_boundary_face_unique G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter i
    have hends := (f.linkTriangle_edge _ _).mp hf
    have hinner : ∃ v ∈ f.val, G.InnerSite v := by
      by_contra hn
      have hout : ∀ v ∈ f.val, ¬ G.InnerSite v := by
        intro v hv hin
        exact hn ⟨v, hv, hin⟩
      exact (G.thirteen_outer_face_at_boundary_edge_middle hB i f hends.2.1 hends.2.2 hout).elim
        hi hnactive
    refine ⟨f, ⟨hends.2.1, by simpa only [hnext] using hends.2.2, hinner⟩, ?_⟩
    intro g hg
    apply huniq g
    apply (g.linkTriangle_edge _ _).mpr
    exact ⟨G.adjacent_owners_ne i, hg.1, by simpa only [hnext] using hg.2.1⟩

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
