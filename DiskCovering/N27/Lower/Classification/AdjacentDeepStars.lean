module

public import DiskCovering.N27.Lower.Classification.FourCycleReplacement
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
public import DiskCovering.Geometry.CentralPatch.CentralBarrier

@[expose] public section

/-! Adjacent actual degree-four deep sites would admit a two-for-one
replacement. The common link and signed-turn results consume the same
six original faces. -/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi VoronoiInteriorLink VoronoiFourStar
open VoronoiEdgeScreen QuadrilateralWinding InteriorVoronoiDegree
open CentralBarrier TwoLayerBoundaryCount
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

private theorem deep_neighbor_not_owner {x y : Fin C.siteCount}
    (hx : x ∈ deepSites C.centers) (hxy : VoronoiAdjacent C.centers x y) : y ∉ C.owners := by
  classical
  intro hy
  obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
  exact hxS (Finset.mem_filter.mpr ⟨hxI, y, hy, hxy⟩)

private theorem exclude_fourCycle_of_turn {x y : Fin C.siteCount} (hxy : x ≠ y)
    (a b d e : Fin C.siteCount)
    (hkeep : ∀ i ∈ ({a, b, d, e} : Finset (Fin C.siteCount)),
      i ∉ ({x, y} : Finset (Fin C.siteCount)))
    (hnonowner : ∀ i ∈ ({a, b, d, e} : Finset (Fin C.siteCount)), i ∉ C.owners)
    (hab : VoronoiAdjacent C.centers a b) (hbd : VoronoiAdjacent C.centers b d)
    (hde : VoronoiAdjacent C.centers d e) (hea : VoronoiAdjacent C.centers e a)
    (hABD : 0 < orient (C.centers a) (C.centers b) (C.centers d))
    (hADE : 0 < orient (C.centers a) (C.centers d) (C.centers e))
    (hturn : ∀ i ∈ ({x, y} : Finset (Fin C.siteCount)),
      0 < edgeTurn (C.centers i) (C.centers a) (C.centers b) +
        edgeTurn (C.centers i) (C.centers b) (C.centers d) +
        edgeTurn (C.centers i) (C.centers d) (C.centers e) +
        edgeTurn (C.centers i) (C.centers e) (C.centers a)) : False := by
  classical
  let boundary : Fin 4 → Fin C.siteCount := ![a, b, d, e]
  have hmem (i : Fin 4) : boundary i ∈ ({a, b, d, e} : Finset (Fin C.siteCount)) := by
    fin_cases i <;> simp [boundary]
  have hedge (i : Fin 4) : (siteGraph C.centers).Adj (boundary i) (boundary (finRotate 4 i)) := by
    fin_cases i
    · exact hab
    · exact hbd
    · exact hde
    · exact hea
  have hbound := C.fourCycle_deleted_card_le_one {x, y} boundary
    (fun i => hkeep _ (hmem i)) (fun i => hnonowner _ (hmem i)) hedge hABD hADE (fun i hi => by
      by_contra h
      exact (ne_of_gt (hturn i hi)) (turn_zero_outside hABD hADE h))
  simp [hxy] at hbound

set_option maxHeartbeats 800000 in
private theorem exclude_joined_four_stars {x y a b : Fin C.siteCount}
    (hx : x ∈ deepSites C.centers) (hy : y ∈ deepSites C.centers)
    (hxy : VoronoiAdjacent C.centers x y)
    (hdegx : (neighbors C.centers x).card = 4) (hdegy : (neighbors C.centers y).card = 4)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hab : a ≠ b)
    (hf : ({x, y, a} : Finset (Fin C.siteCount)) ∈ voronoiFaces C.centers)
    (hg : ({x, y, b} : Finset (Fin C.siteCount)) ∈ voronoiFaces C.centers)
    (hpos : 0 < orient (C.centers x) (C.centers y) (C.centers a)) : False := by
  classical
  let c := C.centers
  have hn := C.prepared.normalizedCover
  have hp := C.prepared.private_points
  have hxI : x ∉ C.owners := mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1
  have hyI : y ∉ C.owners := mem_interiorSites.mp (Finset.mem_sdiff.mp hy).1
  have hyx : VoronoiAdjacent c y x := ((siteGraph c).adj_comm _ _).mp hxy
  let f : VoronoiFace c := ⟨_, hf⟩
  let g : VoronoiFace c := ⟨_, hg⟩
  have hxa := face_edge hn f hax.symm (by simp [f]) (by simp [f])
  have hya := face_edge hn f hay.symm (by simp [f]) (by simp [f])
  have hxb := face_edge hn g hbx.symm (by simp [g]) (by simp [g])
  have hyb := face_edge hn g hby.symm (by simp [g]) (by simp [g])
  obtain ⟨k, hxk, hky, hka, hkb, hnotyk, hfa, hfb⟩ :=
    exists_fourth_neighbor_faces hn hp hxI hdegx hxy hxa hxb hay.symm hby.symm hab hf hg
  obtain ⟨l, hyl, hlx, hla, hlb, _, hga, hgb⟩ :=
    exists_fourth_neighbor_faces hn hp hyI hdegy hyx hya hyb hax.symm hbx.symm hab
      (by convert hf using 1; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by convert hg using 1; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hkl : k ≠ l := fun he => hnotyk (he.symm ▸ hyl)
  have hyxb := orient_other_face hn hxy.1 hxa.1 hya.1 hxb.1 hyb.1 hab hf hg hpos
  have hyax : 0 < orient (c y) (c a) (c x) := by rwa [← orient_cyclic (c x)]
  have hbyx : 0 < orient (c b) (c y) (c x) := by rwa [orient_cyclic]
  have hxak : 0 < orient (c x) (c a) (c k) :=
    orient_other_face hn hax hya.1.symm hxy.1 hka.symm hxk.1 hky.symm
      (by convert hf using 1; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by convert hfa using 1; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by rwa [orient_cyclic])
  have hbxk : 0 < orient (c b) (c x) (c k) :=
    orient_other_face hn hxb.1 hxy.1 hby hxk.1 hkb.symm hky.symm
      (by convert hg using 1; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hfb (by rwa [← orient_cyclic (c y)])
  have hayl : 0 < orient (c a) (c y) (c l) :=
    orient_other_face hn hya.1 hyx.1 hax hyl.1 hla.symm hlx.symm
      (by convert hf using 1; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hga hyax
  have hybl : 0 < orient (c y) (c b) (c l) :=
    orient_other_face hn hby hbx hyx.1 hlb.symm hyl.1 hlx.symm
      (by convert hg using 1; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by convert hgb using 1; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hbyx
  have hakx : 0 < orient (c a) (c k) (c x) := by rwa [← orient_cyclic (c x)]
  have hkbx : 0 < orient (c k) (c b) (c x) := by rwa [orient_cyclic]
  have hturnx := turn_pos_of_joined_fans hakx hkbx hbyx hyax hayl hybl
  have hturny := turn_pos_of_joined_fans (x := c y) (y := c x)
    (a := c b) (b := c l) (c := c a) (d := c k)
    (by rwa [← orient_cyclic (c y)]) (by rwa [orient_cyclic])
    (by rwa [← orient_cyclic (c y)]) (by rwa [orient_cyclic])
    hbxk hxak
  have hak : VoronoiAdjacent c a k := face_edge hn ⟨_, hfa⟩ hka.symm (by simp) (by simp)
  have hkbEdge : VoronoiAdjacent c k b := face_edge hn ⟨_, hfb⟩ hkb (by simp) (by simp)
  have hbl : VoronoiAdjacent c b l := face_edge hn ⟨_, hgb⟩ hlb.symm (by simp) (by simp)
  have hlaEdge : VoronoiAdjacent c l a := face_edge hn ⟨_, hga⟩ hla (by simp) (by simp)
  have harea := oriented_area_of_joined_fans hakx hkbx hbyx hyax hayl hybl
  have no_cross {u v w z : Fin C.siteCount}
      (huv : VoronoiAdjacent c u v) (hwz : VoronoiAdjacent c w z)
      (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) :
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        blend s (c u) (c v) ≠ blend t (c w) (c z) := by
    intro s hs t ht he
    exact voronoiDualGraph_crossing_free c hn.no_four_cocircular huv.1 huw huz hvw hvz hwz.1
      huv hwz hs.1 hs.2 ht.1 ht.2 he
  have hdiagonal := exists_positive_diagonal harea
    (hn.no_three_collinear _ _ _ hka.symm hkb hab)
    (hn.no_three_collinear _ _ _ hab hlb.symm hla.symm)
    (hn.no_three_collinear _ _ _ hka.symm hkl hla.symm)
    (hn.no_three_collinear _ _ _ hkb hlb.symm hkl)
    (no_cross hak hbl hab hla.symm hkb hkl)
    (no_cross hkbEdge hlaEdge hkl hka hlb.symm hab.symm)
  have hao := C.deep_neighbor_not_owner hx hxa
  have hbo := C.deep_neighbor_not_owner hx hxb
  have hko := C.deep_neighbor_not_owner hx hxk
  have hlo := C.deep_neighbor_not_owner hy hyl
  have hkeep : ∀ i ∈ ({a, k, b, l} : Finset (Fin C.siteCount)),
      i ∉ ({x, y} : Finset (Fin C.siteCount)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨hax, hay⟩
    · exact ⟨hxk.1.symm, hky⟩
    · exact ⟨hbx, hby⟩
    · exact ⟨hlx, hyl.1.symm⟩
  have howner : ∀ i ∈ ({a, k, b, l} : Finset (Fin C.siteCount)), i ∉ C.owners := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  have rotate_mem {i : Fin C.siteCount} (hi : i ∈ ({k, b, l, a} : Finset (Fin C.siteCount))) :
      i ∈ ({a, k, b, l} : Finset (Fin C.siteCount)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto
  rcases hdiagonal with ⟨hABC, hACD⟩ | ⟨hBCD, hBDA⟩
  · apply C.exclude_fourCycle_of_turn hxy.1 a k b l hkeep howner
      hak hkbEdge hbl hlaEdge hABC hACD
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hturnx
    · rw [Finset.mem_singleton.mp hi]
      change 0 < edgeTurn (c y) (c a) (c k) + edgeTurn (c y) (c k) (c b) +
        edgeTurn (c y) (c b) (c l) + edgeTurn (c y) (c l) (c a)
      linarith only [hturny]
  · apply C.exclude_fourCycle_of_turn hxy.1 k b l a (fun i hi => hkeep i (rotate_mem hi))
      (fun i hi => howner i (rotate_mem hi)) hkbEdge hbl hlaEdge hak hBCD hBDA
    intro i hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · rw [hi]
      change 0 < edgeTurn (c x) (c k) (c b) + edgeTurn (c x) (c b) (c l) +
        edgeTurn (c x) (c l) (c a) + edgeTurn (c x) (c a) (c k)
      linarith only [hturnx]
    · rw [Finset.mem_singleton.mp hi]
      change 0 < edgeTurn (c y) (c k) (c b) + edgeTurn (c y) (c b) (c l) +
        edgeTurn (c y) (c l) (c a) + edgeTurn (c y) (c a) (c k)
      linarith only [hturny]

/-- Two adjacent actual deep sites of a minimum competitor cannot both
have degree four. No graph enumeration or numerical test is needed. -/
theorem no_adjacent_deep_degree_four {x y : Fin C.siteCount}
    (hx : x ∈ deepSites C.centers) (hy : y ∈ deepSites C.centers)
    (hxy : VoronoiAdjacent C.centers x y)
    (hdegx : (neighbors C.centers x).card = 4) (hdegy : (neighbors C.centers y).card = 4) :
    False := by
  classical
  have hn := C.prepared.normalizedCover
  have hxI : x ∉ C.owners := mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1
  obtain ⟨f, hxf, hyf⟩ := neighbor_has_face hn hxI (mem_neighbors.mpr hxy)
  obtain ⟨g, hgf, hxg, hyg⟩ := interior_edge_second_face hn hxI f hxf hyf hxy.1
  obtain ⟨a, haf, hax, hay⟩ := face_exists_third_label f x y
  obtain ⟨b, hbg, hbx, hby⟩ := face_exists_third_label g x y
  have hf := f.eq_three_members hxy.1 hax.symm hay.symm hxf hyf haf
  have hg := g.eq_three_members hxy.1 hbx.symm hby.symm hxg hyg hbg
  have hab : a ≠ b := by
    intro he
    exact hgf (Subtype.ext (by rw [hg, hf, he]))
  have hf' : ({x, y, a} : Finset (Fin C.siteCount)) ∈ voronoiFaces C.centers := hf ▸ f.prop
  have hg' : ({x, y, b} : Finset (Fin C.siteCount)) ∈ voronoiFaces C.centers := hg ▸ g.prop
  have hsign : orient (C.centers x) (C.centers y) (C.centers a) *
      orient (C.centers x) (C.centers y) (C.centers b) < 0 :=
    f.distinct_shared_pair_opposite hn.distinct hn.no_three_collinear hn.no_four_cocircular
      hn.no_boundary_circumcenter g hgf.symm hxy.1 hax.symm hay.symm hbx.symm hby.symm
      hxf hyf haf hxg hyg hbg
  rcases mul_neg_iff.mp hsign with ⟨ha, _⟩ | ⟨_, hb⟩
  · exact C.exclude_joined_four_stars hx hy hxy hdegx hdegy hax hay hbx hby hab hf' hg' ha
  · exact C.exclude_joined_four_stars hx hy hxy hdegx hdegy hbx hby hax hay hab.symm hg' hf' hb

end
end DiskCovering.N27.Classification.ActualCompetitor
