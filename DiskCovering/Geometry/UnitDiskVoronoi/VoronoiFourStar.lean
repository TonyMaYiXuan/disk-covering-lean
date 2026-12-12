module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides

@[expose] public section

/-! Completing the two real incident faces of an edge in an interior
degree-four star. All faces and labels are taken from the original cover. -/
namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
open DiskCovering.Geometry.Rod (orient orient_reverse)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
noncomputable section

theorem face_edge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) {u v : Fin n}
    (huv : u ≠ v) (hu : u ∈ f.val) (hv : v ∈ f.val) : VoronoiAdjacent c u v :=
  ⟨huv, f.witness, f.witness_mem h.no_three_collinear u hu,
    f.witness_mem h.no_three_collinear v hv⟩

theorem orient_other_face {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {u v a b : Fin n}
    (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) (hub : u ≠ b)
    (hvb : v ≠ b) (hab : a ≠ b)
    (hf : ({u, v, a} : Finset (Fin n)) ∈ voronoiFaces c)
    (hg : ({u, v, b} : Finset (Fin n)) ∈ voronoiFaces c)
    (hpos : 0 < orient (c u) (c v) (c a)) : 0 < orient (c v) (c u) (c b) := by
  let f : VoronoiFace c := ⟨_, hf⟩
  let g : VoronoiFace c := ⟨_, hg⟩
  have hfg : f ≠ g := by
    intro he
    have ha : a ∈ g.val := he ▸ (show a ∈ f.val by simp [f])
    simp [g, hua.symm, hva.symm, hab] at ha
  have hsign : orient (c u) (c v) (c a) * orient (c u) (c v) (c b) < 0 :=
    f.distinct_shared_pair_opposite h.distinct h.no_three_collinear h.no_four_cocircular
      h.no_boundary_circumcenter g hfg huv hua hva hub hvb
      (by simp [f]) (by simp [f]) (by simp [f]) (by simp [g]) (by simp [g]) (by simp [g])
  rw [orient_reverse]
  exact neg_pos.mpr ((mul_neg_iff.mp hsign).resolve_right (fun hn => (not_lt_of_gt hpos) hn.1)).2

/-- The fourth neighbor is joined to both corners in the actual link.
It cannot be joined to the opposite endpoint of the original edge, since
that would make a third face on the edge. -/
theorem exists_fourth_neighbor_faces {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (hprivate : PrivateWitnesses c r)
    {x y a b : Fin n} (hx : x ∉ unitBoundaryCells c) (hdeg : (neighbors c x).card = 4)
    (hy : VoronoiAdjacent c x y) (ha : VoronoiAdjacent c x a) (hb : VoronoiAdjacent c x b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hf : ({x, y, a} : Finset (Fin n)) ∈ voronoiFaces c)
    (hg : ({x, y, b} : Finset (Fin n)) ∈ voronoiFaces c) :
    ∃ k, VoronoiAdjacent c x k ∧ k ≠ y ∧ k ≠ a ∧ k ≠ b ∧
      ¬ VoronoiAdjacent c y k ∧
      ({x, a, k} : Finset (Fin n)) ∈ voronoiFaces c ∧
      ({x, b, k} : Finset (Fin n)) ∈ voronoiFaces c := by
  classical
  have hy' := mem_neighbors.mpr hy
  have ha' := mem_neighbors.mpr ha
  have hb' := mem_neighbors.mpr hb
  obtain ⟨k, hk, hknot⟩ : ∃ k ∈ neighbors c x, k ∉ ({y, a, b} : Finset (Fin n)) := by
    by_contra! hsub
    have hle := Finset.card_le_card (show neighbors c x ⊆ {y, a, b} from hsub)
    rw [hdeg] at hle
    simp [hya, hyb, hab] at hle
  obtain ⟨hky, hka, hkb⟩ : k ≠ y ∧ k ≠ a ∧ k ≠ b := by simpa using hknot
  have hfull : neighbors c x = {y, a, b, k} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    · rw [hdeg]
      simp [hya, hyb, hab, hky.symm, hka.symm, hkb.symm]
  let Y : Neighbor c x := ⟨y, hy⟩
  let A : Neighbor c x := ⟨a, ha⟩
  let B : Neighbor c x := ⟨b, hb⟩
  let K : Neighbor c x := ⟨k, mem_neighbors.mp hk⟩
  let G := activeLink c x
  have hYA : G.Adj Y A :=
    (activeLink_adj_iff Y A).mpr ⟨fun he => hya (congrArg Subtype.val he),
      ⟨_, hf⟩, by simp, by simp [Y], by simp [A]⟩
  have hYB : G.Adj Y B :=
    (activeLink_adj_iff Y B).mpr ⟨fun he => hyb (congrArg Subtype.val he),
      ⟨_, hg⟩, by simp, by simp [Y], by simp [B]⟩
  have hAB : A ≠ B := fun he => hab (congrArg Subtype.val he)
  have hYfin : G.neighborFinset Y = {A, B} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (G.mem_neighborFinset _ _).mpr hYA
      · rw [Finset.mem_singleton.mp hi]
        exact (G.mem_neighborFinset _ _).mpr hYB
    · rw [G.card_neighborFinset_eq_degree, activeLink_degree_two h hx Y]
      simp [hAB]
  have hYK : ¬ G.Adj Y K := by
    intro he
    have hmem := (G.mem_neighborFinset _ _).mpr he
    rw [hYfin] at hmem
    rcases Finset.mem_insert.mp hmem with he' | he'
    · exact hka (congrArg Subtype.val he')
    · exact hkb (congrArg Subtype.val (Finset.mem_singleton.mp he'))
  have hKfin : G.neighborFinset K = {A, B} := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      have hi' := mem_neighbors.mpr i.property
      rw [hfull] at hi'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with hi' | hi' | hi' | hi'
      · have he : i = Y := Subtype.ext hi'
        rw [he] at hi
        exact (hYK (((G.adj_comm _ _).mp ((G.mem_neighborFinset _ _).mp hi)))).elim
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hi'))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (show i = B from Subtype.ext hi'))
      · have he : i = K := Subtype.ext hi'
        rw [he] at hi
        exact ((((G.mem_neighborFinset _ _).mp hi).ne rfl)).elim
    · rw [G.card_neighborFinset_eq_degree, activeLink_degree_two h hx K]
      simp [hAB]
  have hKA : G.Adj K A := (G.mem_neighborFinset _ _).mp (by rw [hKfin]; simp)
  have hKB : G.Adj K B := (G.mem_neighborFinset _ _).mp (by rw [hKfin]; simp)
  obtain ⟨_, fa, hxa, hka', haa⟩ := (activeLink_adj_iff K A).mp hKA
  obtain ⟨_, fb, hxb, hkb', hbb⟩ := (activeLink_adj_iff K B).mp hKB
  have hside : ¬ VoronoiAdjacent c y k := by
    intro hyk
    obtain ⟨f, hF⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face h hprivate
      hy hyk (((siteGraph c).adj_comm _ _).mp (mem_neighbors.mp hk))
    exact hYK ((activeLink_adj_iff Y K).mpr
      ⟨fun he => hky (congrArg Subtype.val he).symm, f,
        by simp [hF], by simp [hF, Y], by simp [hF, K]⟩)
  refine ⟨k, mem_neighbors.mp hk, hky, hka, hkb, hside, ?_, ?_⟩
  · rw [← fa.eq_three_members ha.1 (mem_neighbors.mp hk).1 hka.symm hxa haa hka']
    exact fa.prop
  · rw [← fb.eq_three_members hb.1 (mem_neighbors.mp hk).1 hkb.symm hxb hbb hkb']
    exact fb.prop

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
