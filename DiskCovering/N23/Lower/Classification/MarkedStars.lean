module

public import DiskCovering.N23.Lower.Classification.TwoFanPrices
public import DiskCovering.N23.Lower.Classification.CentralWheel

@[expose] public section

/-! The five original neighbors of a two-step-fan shallow point.  Equality
at degree five forces a central triangular ear. Two such ears cannot be
adjacent on the actual rim, whose length is at least eight. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem rim_third_successor_ne (hB : D.B = 13) (i : Fin D.centralBoundary.size) :
    finRotate D.centralBoundary.size
      (finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)) ≠ i := by
  intro he
  have hh := D.b13_central_eight_le hB
  rw [← D.centralBoundary_size] at hh
  have hv := congrArg Fin.val he
  have hiter := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val 3 i
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hiter
  rw [hiter] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 3 < D.centralBoundary.size
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem rim_previous_ne_next (hB : D.B = 13) (i : Fin D.centralBoundary.size) :
    previous D.centralBoundary i ≠ finRotate D.centralBoundary.size i := by
  intro he
  have hv := congrArg (fun j => (finRotate D.centralBoundary.size j).val) he
  rw [next_previous] at hv
  have hh := D.b13_central_eight_le hB
  rw [← D.centralBoundary_size] at hh
  have hi := i.isLt
  have hiter := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val 2 i
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hiter
  rw [hiter] at hv
  by_cases hlt : i.val + 2 < D.centralBoundary.size
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

def twoFanRimNeighbor (i : D.TwoFan) : Fin 2 → Fin D.centralBoundary.size :=
  ![previous D.centralBoundary i.val, finRotate D.centralBoundary.size i.val]

def twoFanNeighbor (hB : D.B = 13) (i : D.TwoFan) : Fin 2 ⊕ Fin 3 → Fin D.m :=
  Sum.elim (fun k => D.centralBoundary.vertex (D.twoFanRimNeighbor i k))
    (fun k => D.boundary.owner (D.twoFanOuter (D.b13_no_outside hB) i k))

theorem twoFanNeighbor_injective (hB : D.B = 13) (i : D.TwoFan) :
    Function.Injective (D.twoFanNeighbor hB i) := by
  intro x y he
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have he' := D.centralBoundary.vertex.injective he
      have hne := D.rim_previous_ne_next hB i.val
      have hxy : x = y := by fin_cases x <;> fin_cases y <;> simp_all [twoFanRimNeighbor]
      exact congrArg Sum.inl hxy
    | inr y =>
      change D.centralBoundary.vertex (D.twoFanRimNeighbor i x) =
          D.boundary.owner (D.twoFanOuter (D.b13_no_outside hB) i y) at he
      exact (D.centralVertex_inner _ (he.symm ▸ D.boundary.owner_boundary _)).elim
  | inr x =>
    cases y with
    | inl y =>
      change D.boundary.owner (D.twoFanOuter (D.b13_no_outside hB) i x) =
          D.centralBoundary.vertex (D.twoFanRimNeighbor i y) at he
      exact (D.centralVertex_inner _ (he ▸ D.boundary.owner_boundary _)).elim
    | inr y =>
      exact congrArg Sum.inr
        (D.twoFanOuter_injective (D.b13_no_outside hB) i (D.owner_injective he))

theorem twoFanNeighbor_mem (hB : D.B = 13) (i : D.TwoFan) (k : Fin 2 ⊕ Fin 3) :
    D.twoFanNeighbor hB i k ∈ neighbors D.center (D.centralBoundary.vertex i.val) := by
  apply mem_neighbors.mpr
  cases k with
  | inl k =>
    fin_cases k
    · have h := D.centralRim_adjacent (previous D.centralBoundary i.val)
      rw [next_previous] at h
      exact voronoiDualGraph_symmetric D.center h
    · exact D.centralRim_adjacent i.val
  | inr k =>
    exact (Finset.mem_filter.mp (D.fanOwner_neighbor (D.b13_no_outside hB) i.val
      ⟨k.val, by have h := D.twoFan_length i; have hk := k.isLt; omega⟩)).2

def twoFanNeighbors (hB : D.B = 13) (i : D.TwoFan) : Finset (Fin D.m) :=
  Finset.univ.image (D.twoFanNeighbor hB i)

theorem twoFanNeighbors_card (hB : D.B = 13) (i : D.TwoFan) :
    (D.twoFanNeighbors hB i).card = 5 := by
  rw [twoFanNeighbors, Finset.card_image_of_injective _ (D.twoFanNeighbor_injective hB i),
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem twoFanNeighbors_subset (hB : D.B = 13) (i : D.TwoFan) :
    D.twoFanNeighbors hB i ⊆ neighbors D.center (D.centralBoundary.vertex i.val) := by
  intro a ha
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  exact D.twoFanNeighbor_mem hB i k

theorem twoFan_degree_ge_five (hB : D.B = 13) (i : D.TwoFan) :
    5 ≤ D.degree (D.centralBoundary.vertex i.val) := by
  have h := Finset.card_le_card (D.twoFanNeighbors_subset hB i)
  rwa [D.twoFanNeighbors_card] at h

theorem twoFan_neighbors_eq (hB : D.B = 13) (i : D.TwoFan)
    (hd : D.degree (D.centralBoundary.vertex i.val) = 5) :
    neighbors D.center (D.centralBoundary.vertex i.val) = D.twoFanNeighbors hB i := by
  apply (Finset.eq_of_subset_of_card_le (D.twoFanNeighbors_subset hB i) ?_).symm
  rw [D.twoFanNeighbors_card]
  exact hd.le

theorem twoFan_inner_neighbor (hB : D.B = 13) (i : D.TwoFan)
    (hd : D.degree (D.centralBoundary.vertex i.val) = 5)
    {a : Fin D.m} (ha : a ∈ D.interiorSites)
    (hadj : VoronoiAdjacent D.center (D.centralBoundary.vertex i.val) a) :
    a = D.centralBoundary.vertex (previous D.centralBoundary i.val) ∨
      a = D.centralBoundary.vertex (finRotate D.centralBoundary.size i.val) := by
  have hmem := mem_neighbors.mpr hadj
  rw [D.twoFan_neighbors_eq hB i hd] at hmem
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  cases k with
  | inl k =>
    fin_cases k
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  | inr k =>
    exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp ha
      (hk ▸ D.boundary.owner_boundary _)).elim

/-- Degree five identifies the same real central face on both neighboring
rim edges; its third vertex is the previous shallow point. -/
theorem twoFan_ear_vertices (hB : D.B = 13) (i : D.TwoFan)
    (hd : D.degree (D.centralBoundary.vertex i.val) = 5) :
    (D.centralBoundary.insideFace i.val).val =
      {D.centralBoundary.vertex i.val,
       D.centralBoundary.vertex (finRotate D.centralBoundary.size i.val),
       D.centralBoundary.vertex (previous D.centralBoundary i.val)} := by
  let f := D.centralBoundary.insideFace i.val
  obtain ⟨c, hc, ha, hb, hab, hbc, hac, _⟩ := directed_edge_owners
    D.normalizedCover f (D.centralBoundary.inside_edge i.val)
  have hcI : c ∈ D.interiorSites := D.centralBlock_interior
    (D.centralBoundary.inside_subset i.val hc)
  have hac' : VoronoiAdjacent D.center (D.centralBoundary.vertex i.val) c :=
    ⟨hac, D.witness f, D.witness_nearest f ha, D.witness_nearest f hc⟩
  have hcp := D.twoFan_inner_neighbor hB i hd hcI hac'
  have hce : c = D.centralBoundary.vertex (previous D.centralBoundary i.val) :=
    hcp.resolve_right (Ne.symm hbc)
  rw [← hce]
  exact f.eq_three_members hab hac hbc ha hb hc

theorem twoFan_ear_chord (hB : D.B = 13) (i : D.TwoFan)
    (hd : D.degree (D.centralBoundary.vertex i.val) = 5) :
    VoronoiAdjacent D.center
      (D.centralBoundary.vertex (previous D.centralBoundary i.val))
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i.val)) := by
  let f := D.centralBoundary.insideFace i.val
  have hv := D.twoFan_ear_vertices hB i hd
  refine ⟨D.centralBoundary.vertex.injective.ne (D.rim_previous_ne_next hB i.val),
    D.witness f, D.witness_nearest f ?_, D.witness_nearest f ?_⟩ <;> rw [hv] <;> simp

private theorem twoFan_five_next_false (hB : D.B = 13) (i j : D.TwoFan)
    (hd : D.degree (D.centralBoundary.vertex i.val) = 5)
    (he : D.degree (D.centralBoundary.vertex j.val) = 5)
    (hj : j.val = finRotate D.centralBoundary.size i.val) : False := by
  have hchord := voronoiDualGraph_symmetric D.center (D.twoFan_ear_chord hB i hd)
  rw [← hj] at hchord
  have hpI : D.centralBoundary.vertex (previous D.centralBoundary i.val) ∈ D.interiorSites :=
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner _)
  rcases D.twoFan_inner_neighbor hB j he hpI hchord with h | h
  · have hi := D.centralBoundary.vertex.injective h
    rw [hj] at hi
    change previous D.centralBoundary i.val =
      (finRotate D.centralBoundary.size).symm (finRotate D.centralBoundary.size i.val) at hi
    rw [Equiv.symm_apply_apply] at hi
    exact D.previous_ne_self i.val hi
  · have hi := D.centralBoundary.vertex.injective h
    rw [hj] at hi
    have hn := congrArg (finRotate D.centralBoundary.size) hi
    rw [next_previous] at hn
    exact D.rim_third_successor_ne hB i.val hn.symm

theorem twoFan_five_not_adjacent (hB : D.B = 13) (i j : D.TwoFan) (_hij : i ≠ j)
    (hd : D.degree (D.centralBoundary.vertex i.val) = 5)
    (he : D.degree (D.centralBoundary.vertex j.val) = 5) :
    ¬ VoronoiAdjacent D.center (D.centralBoundary.vertex i.val)
      (D.centralBoundary.vertex j.val) := by
  intro hadj
  have hjI : D.centralBoundary.vertex j.val ∈ D.interiorSites :=
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner _)
  rcases D.twoFan_inner_neighbor hB i hd hjI hadj with hj | hj
  · have hj' := D.centralBoundary.vertex.injective hj
    have heq : i.val = finRotate D.centralBoundary.size j.val := by
      rw [hj', next_previous]
    exact D.twoFan_five_next_false hB j i he hd heq
  · exact D.twoFan_five_next_false hB i j hd he (D.centralBoundary.vertex.injective hj)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
