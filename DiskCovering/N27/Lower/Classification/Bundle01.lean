module

public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
public import DiskCovering.Geometry.CentralPatch.CentralBarrier
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
public import DiskCovering.N27.Lower.Geometry.Bundle00
public import DiskCovering.N27.Lower.Classification.CircleEight
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
public import DiskCovering.Geometry.CentralPatch.CentralPatchSupport
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink

@[expose] public section

open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one upperRadius)

section
/-!
Compatibility entry for the actual competitor.  All geometry below uses the
single prepared cover and the physical labels from `Competitor.lean`.
The owner cycle and root block are the already established baseline objects.
-/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem owner_nonowner_partition : C.owners.card + C.nonowners.card = C.siteCount :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card C.centers

theorem actual_budget : C.owners.card + C.nonowners.card ≤ 27 := by
  rw [C.owner_nonowner_partition]
  exact C.prepared.within_budget

theorem actual_block_size : 9 ≤ C.interfaceShell.card + C.blockDeep.card := by
  rw [C.interfaceShell_add_deep]
  exact C.block_card_ge_nine

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Adjacent actual degree-four deep sites would admit a two-for-one
replacement. The common link and signed-turn results consume the same
six original faces. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (blend)
open DiskCovering.Geometry.Rod (orient orient_cyclic)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen DiskCovering.Geometry.UnitDiskVoronoi.QuadrilateralWinding DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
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
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Adjacent actual degree-four NONOWNER sites admit a two-for-one
replacement, whether they are deep or shell labels. The common link and
signed-turn proof is the accepted deep-star argument; the strict pair
witness extension removes its unnecessary restriction on retained owners.
This supplies precisely the original four-parent frontier pruning rule. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (blend)
open DiskCovering.Geometry.Rod (orient orient_cyclic)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen DiskCovering.Geometry.UnitDiskVoronoi.QuadrilateralWinding DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

private theorem exclude_nonowner_fourCycle_of_turn {x y : Fin C.siteCount} (hxy : x ≠ y)
    (a b d e : Fin C.siteCount)
    (hkeep : ∀ i ∈ ({a, b, d, e} : Finset (Fin C.siteCount)),
      i ∉ ({x, y} : Finset (Fin C.siteCount)))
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
  have hbound := C.fourCycle_deleted_card_le_one_any {x, y} boundary
    (fun i => hkeep _ (hmem i)) hedge hABD hADE (fun i hi => by
      by_contra h
      exact (ne_of_gt (hturn i hi)) (turn_zero_outside hABD hADE h))
  simp [hxy] at hbound

set_option maxHeartbeats 800000 in
private theorem exclude_joined_nonowner_four_stars {x y a b : Fin C.siteCount}
    (hx : x ∉ C.owners) (hy : y ∉ C.owners)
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
  have hxI : x ∉ C.owners := hx
  have hyI : y ∉ C.owners := hy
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
  have rotate_mem {i : Fin C.siteCount} (hi : i ∈ ({k, b, l, a} : Finset (Fin C.siteCount))) :
      i ∈ ({a, k, b, l} : Finset (Fin C.siteCount)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto
  rcases hdiagonal with ⟨hABC, hACD⟩ | ⟨hBCD, hBDA⟩
  · apply C.exclude_nonowner_fourCycle_of_turn hxy.1 a k b l hkeep
      hak hkbEdge hbl hlaEdge hABC hACD
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hturnx
    · rw [Finset.mem_singleton.mp hi]
      change 0 < edgeTurn (c y) (c a) (c k) + edgeTurn (c y) (c k) (c b) +
        edgeTurn (c y) (c b) (c l) + edgeTurn (c y) (c l) (c a)
      linarith only [hturny]
  · apply C.exclude_nonowner_fourCycle_of_turn hxy.1 k b l a (fun i hi => hkeep i (rotate_mem hi))
      hkbEdge hbl hlaEdge hak hBCD hBDA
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

/-- Two adjacent actual nonowner sites of a minimum competitor cannot both
have degree four. No graph enumeration or numerical test is needed. -/
theorem no_adjacent_nonowner_degree_four {x y : Fin C.siteCount}
    (hx : x ∉ C.owners) (hy : y ∉ C.owners)
    (hxy : VoronoiAdjacent C.centers x y)
    (hdegx : (neighbors C.centers x).card = 4) (hdegy : (neighbors C.centers y).card = 4) :
    False := by
  classical
  have hn := C.prepared.normalizedCover
  have hxI : x ∉ C.owners := hx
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
  · exact C.exclude_joined_nonowner_four_stars hx hy hxy hdegx hdegy hax hay hbx hby hab hf' hg' ha
  · exact C.exclude_joined_nonowner_four_stars hx hy hxy hdegx hdegy hbx hby hax hay hab.symm hg' hf' hb

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- The common central-block theorem applies whenever the actual interior
count is less than four more than the actual root-block count. -/
theorem all_deep_in_block_of_count
    (hcount : C.nonowners.card < C.block.card + 4) :
    deepSites C.centers ⊆ C.block := by
  exact all_deep_in_originalBlock C.prepared.normalizedCover
    C.prepared.private_points C.root hcount

theorem all_deep_in_block_of_fifteen_le (hb : 15 ≤ C.owners.card) :
    deepSites C.centers ⊆ C.block := by
  apply C.all_deep_in_block_of_count
  have hsum : C.owners.card + C.nonowners.card = C.siteCount :=
    boundary_card_add_interior_card C.centers
  have hbudget := C.prepared.within_budget
  change C.siteCount ≤ 27 at hbudget
  have hblock := C.block_card_ge_nine
  omega

/-- Ten block sites suffice even when there are only fourteen owners. -/
theorem all_deep_in_block_of_ten (hblock : 10 ≤ C.block.card) :
    deepSites C.centers ⊆ C.block := by
  apply C.all_deep_in_block_of_count
  have hb := C.owners_range.1
  have hsum : C.owners.card + C.nonowners.card = C.siteCount :=
    boundary_card_add_interior_card C.centers
  have hbudget := C.prepared.within_budget
  change C.siteCount ≤ 27 at hbudget
  omega

/-- Nine actual shell sites and a deep root give the block size needed
to cover the fourteen-owner, nine-shell branch. -/
theorem all_deep_in_block_of_nine_shell (hk : 9 ≤ C.interfaceShell.card) :
    deepSites C.centers ⊆ C.block := by
  apply C.all_deep_in_block_of_ten
  have hblock := C.interfaceShell_add_deep
  have hdeep := C.blockDeep_pos
  omega

def boundary_of_fifteen_le (hb : 15 ≤ C.owners.card) :
    DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block :=
  C.centralBoundary (C.all_deep_in_block_of_fifteen_le hb)

def boundary_of_nine_shell (hk : 9 ≤ C.interfaceShell.card) :
    DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block :=
  C.centralBoundary (C.all_deep_in_block_of_nine_shell hk)

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Orientation and internal-diagonal selection for every actual simple
four-cycle. All alternatives are cyclic shifts or reversal of the same
four physical labels; none is a fresh geometry or an assumed convex frame. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Geometry.QuadrilateralOrientation
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem four_cycle_has_positive_frame {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l)
    (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k) (hjl : j≠l) :
    PositiveFrame (C.centers i) (C.centers j) (C.centers k) (C.centers l) := by
  have hnc := C.prepared.normalizedCover.no_three_collinear
  apply positiveFrame_of_noncrossing
    (hnc i j k hij.1 hjk.1 hik)
    (hnc j k l hjk.1 hkl.1 hjl)
    (hnc k l i hkl.1 hli.1 hik.symm)
    (hnc l i j hli.1 hij.1 hjl.symm)
  · rintro ⟨s,t,hs,hs1,ht,ht1,he⟩
    exact voronoiDualGraph_crossing_free C.centers
      C.prepared.normalizedCover.no_four_cocircular
      hij.1 hik hli.1.symm hjk.1 hjl hkl.1 hij hkl hs hs1 ht ht1 he
  · rintro ⟨s,t,hs,hs1,ht,ht1,he⟩
    exact voronoiDualGraph_crossing_free C.centers
      C.prepared.normalizedCover.no_four_cocircular
      hjk.1 hjl hij.1.symm hkl.1 hik.symm hli.1 hjk hli hs hs1 ht ht1 he

/-- The continuous four-cycle replacement theorem with no supplied internal
diagonal: one of these four label-preserving frames exists, has two positive
triangles, and its bounded interior has at most ONE original site. -/
theorem four_cycle_replacement {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l)
    (hli : VoronoiAdjacent C.centers l i)
    (hik : i≠k) (hjl : j≠l) :
    (0<orient (C.centers i) (C.centers j) (C.centers k) ∧
      0<orient (C.centers i) (C.centers k) (C.centers l) ∧
      (C.quadrilateralInterior i j k l).card≤1) ∨
    (0<orient (C.centers i) (C.centers l) (C.centers k) ∧
      0<orient (C.centers i) (C.centers k) (C.centers j) ∧
      (C.quadrilateralInterior i l k j).card≤1) ∨
    (0<orient (C.centers j) (C.centers k) (C.centers l) ∧
      0<orient (C.centers j) (C.centers l) (C.centers i) ∧
      (C.quadrilateralInterior j k l i).card≤1) ∨
    (0<orient (C.centers j) (C.centers i) (C.centers l) ∧
      0<orient (C.centers j) (C.centers l) (C.centers k) ∧
      (C.quadrilateralInterior j i l k).card≤1) := by
  rcases C.four_cycle_has_positive_frame hij hjk hkl hli hik hjl with
    h | h | h | h
  · exact Or.inl ⟨h.1,h.2,
      C.quadrilateral_interior_card_le_one hij hjk hkl hli h.1 h.2⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2,
      C.quadrilateral_interior_card_le_one
        (voronoiDualGraph_symmetric C.centers hli)
        (voronoiDualGraph_symmetric C.centers hkl)
        (voronoiDualGraph_symmetric C.centers hjk)
        (voronoiDualGraph_symmetric C.centers hij) h.1 h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2,
      C.quadrilateral_interior_card_le_one hjk hkl hli hij h.1 h.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2,
      C.quadrilateral_interior_card_le_one
        (voronoiDualGraph_symmetric C.centers hij)
        (voronoiDualGraph_symmetric C.centers hli)
        (voronoiDualGraph_symmetric C.centers hkl)
        (voronoiDualGraph_symmetric C.centers hjk) h.1 h.2⟩))


end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-!
Actual one-deep geometry, in the original unit-disk scale.  The center is
the original root label, not a separately selected point.  Its eccentricity
and the complete shell responsibility for its U-circle follow from the
already proved autonomous cover by the original block disks.

This file does not assert the nine joint price inequalities used to exclude
the eighteen-owner branch.  It supplies their actual continuous premises.
-/
namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale vsmul vsub)

namespace OneDeepGeometry

open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

def innerTestRadius : ℝ := 1-4*upperRadius
def eccentricityBound : ℝ := 5*upperRadius-1
def tailRadius : ℝ := 1-upperRadius

theorem innerTestRadius_pos : 0 < innerTestRadius := by
  norm_num [innerTestRadius,upperRadius,upperRadiusQ]

theorem innerTestRadius_le_centralRadius : innerTestRadius ≤ centralRadius := by
  norm_num [innerTestRadius,centralRadius,upperRadius,upperRadiusQ]

theorem eccentricityBound_pos : 0 < eccentricityBound := by
  norm_num [eccentricityBound,upperRadius,upperRadiusQ]

theorem starCircle_inside_margin : eccentricityBound+upperRadius < centralRadius := by
  norm_num [eccentricityBound,centralRadius,upperRadius,upperRadiusQ]

theorem tail_separation : 2*upperRadius+eccentricityBound < tailRadius := by
  norm_num [tailRadius,eccentricityBound,upperRadius,upperRadiusQ]

/-- A disk containing the whole centered a-disk must pay the center
eccentricity in addition to a.  The opposite radial point is an actual
test point; no numerical or convexity oracle is used. -/
theorem center_bound_of_disk_containment {c : Point} {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hcontain : ∀ p : Point, sqNorm p ≤ a^2 → sqDist p c ≤ r^2) :
    length c+a ≤ r := by
  by_cases hc : length c = 0
  · have hn : sqNorm c = 0 := by rw [← length_sq c,hc]; norm_num
    have hcz : c = (0,0) := by
      apply Prod.ext <;> dsimp [sqNorm] at hn ⊢
      · nlinarith [sq_nonneg c.2]
      · nlinarith [sq_nonneg c.1]
    have hp := hcontain (a,0) (by simp [sqNorm])
    rw [hcz] at hp
    simp [sqDist] at hp
    rw [hc,zero_add]
    nlinarith
  · have hcpos : 0 < length c := lt_of_le_of_ne (length_nonneg c) (Ne.symm hc)
    let p := vsmul (-(a/length c)) c
    have hpNorm : sqNorm p = a^2 := by
      dsimp [p]
      rw [sqNorm_scale,← length_sq c]
      field_simp [hc]

    have hpDist : sqDist p c = (length c+a)^2 := by
      calc
        _ = (-(a/length c)-1)^2*sqNorm c := by
          dsimp [p,vsmul,sqDist,sqNorm]
          ring
        _ = _ := by
          rw [← length_sq c]
          field_simp [hc]
          ring
    have hp := hcontain p hpNorm.le
    rw [hpDist] at hp
    nlinarith

end
end OneDeepGeometry

namespace ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
open DiskCovering.N27.Lower.Classification.OneDeepGeometry
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The same original disks used by autonomous_block_cover, without any
change of scale or reindexing of their physical centers. -/
theorem original_block_covers_centralDisk :
    centralDisk centralRadius ⊆ diskUnion C.centers C.coveringRadius C.block := by
  let : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  exact centralDisk_subset_original_disks C.cutData C.prepared.cover
    centralRadius_pos centralRadius_le_one C.central_margin C.shell_farther_than_radius

theorem oneDeep_blockDeep_eq (hdeep : C.blockDeep.card = 1) :
    C.blockDeep = {C.originLabel} := by
  classical
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hdeep
  have hroot := C.originLabel_mem_blockDeep
  rw [hj] at hroot
  have he := Finset.mem_singleton.mp hroot
  simpa only [← he] using hj

theorem oneDeep_block_member (hdeep : C.blockDeep.card = 1)
    {j : Fin C.siteCount} (hj : j ∈ C.block) :
    j ∈ C.interfaceShell ∨ j = C.originLabel := by
  classical
  by_cases hs : j ∈ shellSites C.centers
  · exact Or.inl (Finset.mem_inter.mpr ⟨hj,hs⟩)
  · right
    have hd : j ∈ C.blockDeep := Finset.mem_sdiff.mpr ⟨hj,hs⟩
    rw [C.oneDeep_blockDeep_eq hdeep] at hd
    exact Finset.mem_singleton.mp hd

theorem interfaceShell_radial_lower {j : Fin C.siteCount}
    (hj : j ∈ C.interfaceShell) : 1-3*C.coveringRadius ≤ length (C.centers j) :=
  shell_far C.prepared.cover (Finset.mem_inter.mp hj).2

/-- Every point of the entire closed test disk is covered by the unique
actual deep disk.  Original shell disks are too far away, including at
the test-circle endpoint because the actual radius is strictly below U. -/
theorem oneDeep_inner_disk (hdeep : C.blockDeep.card = 1)
    {p : Point} (hp : sqNorm p ≤ innerTestRadius^2) :
    sqDist p (C.centers C.originLabel) ≤ C.coveringRadius^2 := by
  have hpLen := length_le_of_sq_le innerTestRadius_pos.le hp
  have hpCentral : p ∈ centralDisk centralRadius := by
    change sqNorm p ≤ centralRadius^2
    have hL := innerTestRadius_le_centralRadius
    nlinarith [length_sq p,length_nonneg p,innerTestRadius_pos,centralRadius_pos]
  obtain ⟨j,hj,hdist⟩ := C.original_block_covers_centralDisk hpCentral
  rcases C.oneDeep_block_member hdeep hj with hs | rfl
  · exfalso
    have hfar := C.interfaceShell_radial_lower hs
    have hnear := length_le_radius_of_sqDist_le C.radius_nonneg hdist
    have htri := length_vsub_triangle (C.centers j) p (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (C.centers j) p] at htri
    dsimp [innerTestRadius] at hpLen
    linarith [C.below_upper]
  · exact hdist

/-- The original deep center has the paper's eccentricity bound.  In the
unit-disk scale e = 5U-1; strict radius slack even gives a strict bound. -/
theorem oneDeep_eccentricity_lt (hdeep : C.blockDeep.card = 1) :
    length (C.centers C.originLabel) < eccentricityBound := by
  have h := center_bound_of_disk_containment innerTestRadius_pos.le C.radius_nonneg
    (fun p hp => C.oneDeep_inner_disk hdeep hp)
  dsimp [innerTestRadius,eccentricityBound] at h ⊢
  linarith [C.below_upper]

theorem oneDeep_eccentricity (hdeep : C.blockDeep.card = 1) :
    length (C.centers C.originLabel) ≤ eccentricityBound :=
  (C.oneDeep_eccentricity_lt hdeep).le

/-- The whole U-circle around the one actual deep center is paid by the
original shell disks.  This does not assume that every shell label is a
Delaunay neighbor of that center. -/
theorem oneDeep_starCircle_covered (hdeep : C.blockDeep.card = 1)
    {p : Point} (hp : sqDist p (C.centers C.originLabel) = upperRadius^2) :
    ∃ j ∈ C.interfaceShell, sqDist p (C.centers j) ≤ C.coveringRadius^2 := by
  have hpdist : length (vsub p (C.centers C.originLabel)) ≤ upperRadius :=
    length_le_radius_of_sqDist_le upperRadius_pos.le hp.le
  have hpLen : length p < centralRadius := by
    have ht := length_vsub_triangle p (C.centers C.originLabel) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at ht
    linarith [C.oneDeep_eccentricity hdeep,starCircle_inside_margin]
  have hpCentral : p ∈ centralDisk centralRadius := by
    change sqNorm p ≤ centralRadius^2
    nlinarith [length_sq p,length_nonneg p,centralRadius_pos]
  obtain ⟨j,hj,hdist⟩ := C.original_block_covers_centralDisk hpCentral
  rcases C.oneDeep_block_member hdeep hj with hs | he
  · exact ⟨j,hs,hdist⟩
  · rw [he,hp] at hdist
    nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]

/-- A tail center has no intersection even with the enlarged U-disk
footprint on the actual deep U-circle.  Every nonnegative density therefore
has zero mass there; no separate numerical star-envelope premise is needed. -/
theorem oneDeep_starCircle_tail_disjoint (hdeep : C.blockDeep.card = 1)
    {s p : Point} (hs : tailRadius ≤ length s)
    (hp : sqDist p (C.centers C.originLabel) = upperRadius^2) :
    upperRadius^2 < sqDist p s := by
  have hfar : 2*upperRadius < length (vsub s (C.centers C.originLabel)) := by
    have ht := length_vsub_triangle s (C.centers C.originLabel) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at ht
    linarith [C.oneDeep_eccentricity hdeep,tail_separation]
  by_contra! hclose
  have hsp := length_le_radius_of_sqDist_le upperRadius_pos.le hclose
  have hpx := length_le_radius_of_sqDist_le upperRadius_pos.le hp.le
  have ht := length_vsub_triangle s p (C.centers C.originLabel)
  rw [length_vsub_swap s p] at ht
  linarith

/-- In the actual eighteen-owner branch the unique deep label follows
from the real center budget and the proved eight-shell bound. -/
theorem eighteen_oneDeep (howners : C.owners.card = 18) : C.blockDeep.card = 1 := by
  have hs := C.interfaceShell_ge_eight
  have hd := C.blockDeep_pos
  have hb := C.actual_four_part_budget
  omega

theorem eighteen_deep_eccentricity (howners : C.owners.card = 18) :
    length (C.centers C.originLabel) < eccentricityBound :=
  C.oneDeep_eccentricity_lt (C.eighteen_oneDeep howners)

theorem eighteen_starCircle_covered (howners : C.owners.card = 18)
    {p : Point} (hp : sqDist p (C.centers C.originLabel) = upperRadius^2) :
    ∃ j ∈ C.interfaceShell, sqDist p (C.centers j) ≤ C.coveringRadius^2 :=
  C.oneDeep_starCircle_covered (C.eighteen_oneDeep howners) hp

end
end ActualCompetitor





end DiskCovering.N27.Lower.Classification
end

section
/-! The same original face at each true owner-cycle edge, and full-face
F₂ fillings. Boundary coefficients are transported through the actual
clipped Voronoi segment. No abstract outer face table is assumed. -/
namespace DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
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
  exact DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique hn hne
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
    (hcycle : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin chain = 0) :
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
end DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients
end

section
/-!
The actual short-path owner-span table of global §F. Both orientations of
the unit-circle chord are retained through the two complementary phase
bounds. No combinatorial short arc is identified with a geometric short
arc. In particular, the B=14 actual owner graph has no internal chord.
-/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.N27.Lower.Classification.ShortPaths
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

/-- Actual endpoint counts rule out the complete center path, in both
possible angular directions. This is the real-geometric Farkas step. -/
theorem owner_path_impossible_of_balanced_endpoints (row : Fin 3)
    {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ pathLength row) (s t : Fin 2)
    (hab : (endpoint i s).val ≤ (endpoint j t).val)
    (hforward : (endpoint j t).val-(endpoint i s).val ≤ maxSide row)
    (hbackward : C.ownerCycle.count-((endpoint j t).val-(endpoint i s).val) ≤ maxSide row) :
    False := by
  let a := endpoint i s
  let b := endpoint j t
  let G := C.ownerPhase b-C.ownerPhase a
  have hcap0 : 0 ≤ gapCap := by norm_num [gapCap]
  have hf := C.ownerPhase_difference_bound a b hab
  have hb := C.ownerPhase_complement_bound a b hab
  have hfCount : ((b.val-a.val : ℕ) : ℝ) ≤ (maxSide row : ℝ) := by exact_mod_cast hforward
  have hbCount : ((C.ownerCycle.count-(b.val-a.val) : ℕ) : ℝ) ≤ (maxSide row : ℝ) := by
    exact_mod_cast hbackward
  have hfAngle : G ≤ (maxSide row : ℝ)*gapCap :=
    hf.trans (mul_le_mul_of_nonneg_right hfCount hcap0)
  have hbAngle : 2*Real.pi-G ≤ (maxSide row : ℝ)*gapCap :=
    hb.trans (mul_le_mul_of_nonneg_right hbCount hcap0)
  rcases scalar_gates row with ⟨hangle0,hanglepi,hsine,hbudget⟩
  have hG : angleFloor row ≤ G ∧ G ≤ 2*Real.pi-angleFloor row := by
    constructor <;> linarith
  have hA : C.ownerEndpoint i s = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint 1 (C.ownerPhase a) := by
    simp [ownerEndpoint,ownerPhase,a,boundaryPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]
  have hB : C.ownerEndpoint j t = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint 1 (C.ownerPhase b) := by
    simp [ownerEndpoint,ownerPhase,b,boundaryPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]
  let q := ((pathLength row : ℝ)+1)*upperRadius
  have hfar : 4*q^2 < sqDist (C.ownerEndpoint i s) (C.ownerEndpoint j t) := by
    apply DiskCovering.Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum
      (R := 1) (S := 1) (H := 1) (eta := G) (angleMin := angleFloor row)
      hA hB rfl (by
        exact mul_nonneg (by positivity) upperRadius_pos.le) (by norm_num) (by norm_num)
      hangle0 hanglepi hG
    dsimp [q]
    nlinarith only [hsine]
  have hnear := C.ownerEndpoint_path_bound p hlen s t
  have hnear' : length (vsub (C.ownerEndpoint i s) (C.ownerEndpoint j t)) ≤ 2*q := by
    dsimp [q]
    nlinarith only [hnear]
  have hsquare := mul_self_le_mul_self
    (length_nonneg (vsub (C.ownerEndpoint i s) (C.ownerEndpoint j t))) hnear'
  have hlength : length (vsub (C.ownerEndpoint i s) (C.ownerEndpoint j t))^2 =
      sqDist (C.ownerEndpoint i s) (C.ownerEndpoint j t) := by
    exact length_sq _
  nlinarith only [hsquare,hlength,hfar]

private theorem owner_path_span_ordered (row : Fin 3)
    (hside : C.ownerCycle.count ≤ 2*maxSide row)
    {i j : Fin C.ownerCycle.count} (hij : i.val ≤ j.val)
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ pathLength row) :
    cyclicSpan i j ≤ C.ownerCycle.count-maxSide row-2 := by
  by_cases he : i = j
  · subst j
    simp
  have hij' : i.val < j.val := by
    have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
    omega
  have hlow : 14 ≤ C.ownerCycle.count := by rw [C.ownerCycle_count]; exact C.owners_range.1
  have hM : maxSide row+2 ≤ C.ownerCycle.count := by
    fin_cases row <;> norm_num [maxSide] <;> omega
  by_contra hbad
  obtain ⟨s,t,hab,hforward,hbackward⟩ := balanced_endpoints hM hside i j hij'
    (Nat.lt_of_not_ge hbad)
  exact C.owner_path_impossible_of_balanced_endpoints row p hlen s t hab hforward hbackward

/-- General form of the actual span obstruction. The cardinal premise is
precisely the case where both chosen endpoint sides can have at most M
responsibility angles. -/
theorem owner_path_span (row : Fin 3) (hside : C.ownerCycle.count ≤ 2*maxSide row)
    {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ pathLength row) :
    cyclicSpan i j ≤ C.ownerCycle.count-maxSide row-2 := by
  by_cases hij : i.val ≤ j.val
  · exact C.owner_path_span_ordered row hside hij p hlen
  · rw [cyclicSpan_comm]
    apply C.owner_path_span_ordered row hside (le_of_not_ge hij) p.reverse
    simpa using hlen

theorem owner_one_edge_span {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ 1) : cyclicSpan i j ≤ C.owners.card-13 := by
  have hside : C.ownerCycle.count ≤ 2*maxSide (0 : Fin 3) := by
    rw [C.ownerCycle_count]
    have h := C.owners_range.2
    norm_num [maxSide]
    omega
  have h := C.owner_path_span 0 hside p (by simpa [pathLength] using hlen)
  simpa [maxSide,C.ownerCycle_count,Nat.sub_sub] using h

theorem owner_two_edge_span {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ 2) : cyclicSpan i j ≤ C.owners.card-12 := by
  have hside : C.ownerCycle.count ≤ 2*maxSide (1 : Fin 3) := by
    rw [C.ownerCycle_count]
    have h := C.owners_range.2
    norm_num [maxSide]
    omega
  have h := C.owner_path_span 1 hside p (by simpa [pathLength] using hlen)
  simpa [maxSide,C.ownerCycle_count,Nat.sub_sub] using h

theorem owner_three_edge_span (hB : C.owners.card ≤ 16) {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ 3) : cyclicSpan i j ≤ C.owners.card-10 := by
  have hside : C.ownerCycle.count ≤ 2*maxSide (2 : Fin 3) := by
    simpa [C.ownerCycle_count,maxSide] using hB
  have h := C.owner_path_span 2 hside p (by simpa [pathLength] using hlen)
  simpa [maxSide,C.ownerCycle_count,Nat.sub_sub] using h

theorem owner_common_neighbor_span {i j : Fin C.ownerCycle.count} {v : Fin C.siteCount}
    (hi : VoronoiAdjacent C.centers (C.ownerCycle.owner i) v)
    (hj : VoronoiAdjacent C.centers v (C.ownerCycle.owner j)) :
    cyclicSpan i j ≤ C.owners.card-12 := by
  let p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j) :=
    .cons hi (.cons hj .nil)
  apply C.owner_two_edge_span p
  change 2 ≤ 2
  omega

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Number the physical central block by the original shell cycle followed
by its actual deep labels. A deep site's degree in this enumeration counts
all of its original neighbors. -/
namespace DiskCovering.N27.Lower.Classification.CentralBlockLabels

open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def deep (i : Fin C.blockDeep.card) : Fin C.siteCount := (C.blockDeep.equivFin.symm i).val

theorem deep_mem (i : Fin C.blockDeep.card) : deep C i ∈ C.blockDeep :=
  (C.blockDeep.equivFin.symm i).property

theorem deep_injective : Function.Injective (deep C) :=
  fun _ _ he => C.blockDeep.equivFin.symm.injective (Subtype.ext he)

theorem deep_is_deep (i : Fin C.blockDeep.card) : deep C i ∈ deepSites C.centers := by
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp (deep_mem C i)
  exact Finset.mem_sdiff.mpr ⟨C.block_subset_nonowners hi, hn⟩

variable (D : Data C.centers C.block)

def site : Fin (D.size + C.blockDeep.card) → Fin C.siteCount :=
  Fin.addCases D.vertex (deep C)

@[simp] theorem site_shell (i : Fin D.size) :
    site C D (i.castAdd C.blockDeep.card) = D.vertex i := by
  simp only [site, Fin.addCases_left]

@[simp] theorem site_deep (i : Fin C.blockDeep.card) :
    site C D (Fin.natAdd D.size i) = deep C i := by
  simp only [site, Fin.addCases_right]

theorem site_mem (i : Fin (D.size + C.blockDeep.card)) : site C D i ∈ C.block := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [site_shell]
    exact (Finset.mem_inter.mp (D.vertex_mem j)).1
  · intro j
    rw [site_deep]
    exact (Finset.mem_sdiff.mp (deep_mem C j)).1

theorem site_injective : Function.Injective (site C D) := by
  have hdisjoint (i : Fin D.size) (j : Fin C.blockDeep.card) : D.vertex i ≠ deep C j := by
    intro he
    exact (Finset.mem_sdiff.mp (deep_mem C j)).2 (he ▸ (Finset.mem_inter.mp (D.vertex_mem i)).2)
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j he
      simp only [site_shell] at he
      exact congrArg (Fin.castAdd C.blockDeep.card) (D.vertex.injective he)
    · intro j he
      exact (hdisjoint i j (by simpa only [site_shell, site_deep] using he)).elim
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j he
      exact (hdisjoint j i (by simpa only [site_shell, site_deep] using he.symm)).elim
    · intro j he
      simp only [site_deep] at he
      exact congrArg (Fin.natAdd D.size) (deep_injective C he)

theorem exists_site {j : Fin C.siteCount} (hj : j ∈ C.block) : ∃ i, site C D i = j := by
  classical
  by_cases hs : j ∈ shellSites C.centers
  · have hm := Finset.mem_inter.mpr ⟨hj, hs⟩
    rw [← D.vertex_image] at hm
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hm
    exact ⟨i.castAdd C.blockDeep.card, (site_shell C D i).trans he⟩
  · let j' : {i // i ∈ C.blockDeep} := ⟨j, Finset.mem_sdiff.mpr ⟨hj, hs⟩⟩
    refine ⟨Fin.natAdd D.size (C.blockDeep.equivFin j'), ?_⟩
    simp [site_deep, deep, j']

def blockNeighbors (i : Fin (D.size + C.blockDeep.card)) :
    Finset (Fin (D.size + C.blockDeep.card)) := by
  classical
  exact Finset.univ.filter (fun j => VoronoiAdjacent C.centers (site C D i) (site C D j))

theorem mem_blockNeighbors {i j : Fin (D.size + C.blockDeep.card)} :
    j ∈ blockNeighbors C D i ↔ VoronoiAdjacent C.centers (site C D i) (site C D j) := by
  classical
  simp [blockNeighbors]

theorem deep_neighbors_image (i : Fin C.blockDeep.card) :
    (blockNeighbors C D (Fin.natAdd D.size i)).image (site C D) =
      neighbors C.centers (deep C i) := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact mem_neighbors.mpr (by simpa only [site_deep] using (mem_blockNeighbors C D).mp hk)
  · intro hj
    have h := mem_neighbors.mp hj
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp (deep_mem C i)
    have hjB := C.cutData.deep_neighbors (deep C i) hi hn j h
    obtain ⟨k, hk⟩ := exists_site C D hjB
    exact Finset.mem_image.mpr ⟨k, (mem_blockNeighbors C D).mpr (by rwa [site_deep, hk]), hk⟩

theorem deep_degree (i : Fin C.blockDeep.card) :
    (blockNeighbors C D (Fin.natAdd D.size i)).card = (neighbors C.centers (deep C i)).card := by
  classical
  rw [← deep_neighbors_image C D i, Finset.card_image_of_injective _ (site_injective C D)]

theorem deep_degree_ge_four (i : Fin C.blockDeep.card) :
    4 ≤ (blockNeighbors C D (Fin.natAdd D.size i)).card := by
  rw [deep_degree]
  exact interior_degree_at_least_four C.prepared.normalizedCover C.prepared.private_points _
    (mem_interiorSites.mp (Finset.mem_sdiff.mp (deep_is_deep C i)).1)

/-- The four-four obstruction applies directly to the exact degrees of
the actual central graph, independently of the choice of deep numbering. -/
theorem no_adjacent_deep_four_four {i j : Fin C.blockDeep.card}
    (hij : Fin.natAdd D.size j ∈ blockNeighbors C D (Fin.natAdd D.size i))
    (hi : (blockNeighbors C D (Fin.natAdd D.size i)).card = 4)
    (hj : (blockNeighbors C D (Fin.natAdd D.size j)).card = 4) : False := by
  rw [deep_degree] at hi hj
  exact C.no_adjacent_deep_degree_four (deep_is_deep C i) (deep_is_deep C j)
    (by simpa only [site_deep] using (mem_blockNeighbors C D).mp hij) hi hj

end
end DiskCovering.N27.Lower.Classification.CentralBlockLabels
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- A boundary supporter and the first shell endpoint share the actual
outside-face witness. -/
theorem central_support_left_adj
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (i : Fin D.size) :
    VoronoiAdjacent C.centers (D.support i) (D.vertex i) :=
  D.support_left_adj C.prepared.normalizedCover C.cutData.interior i

/-- The same outside-face witness joins the supporter to the next shell
endpoint, preserving the original center labels. -/
theorem central_support_right_adj
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (i : Fin D.size) :
    VoronoiAdjacent C.centers (D.support i) (D.vertex (finRotate D.size i)) :=
  D.support_right_adj C.prepared.normalizedCover C.cutData.interior i

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-!
The actual unique-deep star, before any canonical support word is chosen.
All statements below start with the original ActualCompetitor and use its
original labels, original adjacencies, and original incident Voronoi faces.
They do not assume a shell ordering theorem or a finite catalog hit.

-/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem oneDeep_blockDeep_eq_singleton (hd : C.blockDeep.card = 1) :
    C.blockDeep = {C.originLabel} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd
  have ho := C.originLabel_mem_blockDeep
  rw [hx, Finset.mem_singleton] at ho
  simpa only [ho] using hx

theorem noOutside_nonowner_mem_block (ha : C.outsideBlock.card = 0)
    {j : Fin C.siteCount} (hj : j ∈ C.nonowners) : j ∈ C.block := by
  by_contra hnot
  have hmem : j ∈ C.outsideBlock := Finset.mem_sdiff.mpr ⟨hj, hnot⟩
  rw [Finset.card_eq_zero.mp ha] at hmem
  simp at hmem

/-- The cut property keeps every actual neighbor in the central block.
With just one deep site, every neighbor is a shell site. -/
theorem oneDeep_neighbor_mem_interface (hd : C.blockDeep.card = 1)
    {j : Fin C.siteCount} (hj : VoronoiAdjacent C.centers C.originLabel j) :
    j ∈ C.interfaceShell := by
  have hn := (Finset.mem_sdiff.mp C.originLabel_deep).2
  have hb := C.cutData.deep_neighbors _ C.originLabel_mem_block hn j hj
  have hs : j ∈ shellSites C.centers := by
    by_contra hnot
    have hdeep : j ∈ C.blockDeep := Finset.mem_sdiff.mpr ⟨hb, hnot⟩
    rw [C.oneDeep_blockDeep_eq_singleton hd, Finset.mem_singleton] at hdeep
    exact hj.1 hdeep.symm
  exact Finset.mem_inter.mpr ⟨hb, hs⟩

theorem oneDeep_actual_neighbor_count :
    4 ≤ (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers C.originLabel).card := by
  apply DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    C.prepared.normalizedCover C.prepared.private_points
  exact mem_interiorSites.mp (Finset.mem_sdiff.mp C.originLabel_deep).1

/-- The parent equalities account for every physical center. In particular,
there is no undisclosed center that can lie inside a purported empty sector. -/
theorem oneDeep_siteCount {B k : ℕ} (hB : C.owners.card = B)
    (hk : C.interfaceShell.card = k) (hd : C.blockDeep.card = 1)
    (ha : C.outsideBlock.card = 0) : C.siteCount = B + k + 1 := by
  have hp := C.interfaceShell_add_deep
  have ho := C.block_add_outside
  have hall : C.owners.card + C.nonowners.card = C.siteCount :=
    boundary_card_add_interior_card C.centers
  omega

/-- Reindex the genuine deep neighbors by an already constructed complete
central boundary. No assertion about their cyclic order is made here. -/
def oneDeep_neighborIndices (D : Data C.centers C.block) : Finset (Fin D.size) :=
  Finset.univ.filter (fun j => VoronoiAdjacent C.centers C.originLabel (D.vertex j))

theorem oneDeep_neighborIndices_image (D : Data C.centers C.block)
    (hd : C.blockDeep.card = 1) :
    (C.oneDeep_neighborIndices D).image D.vertex =
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers C.originLabel := by
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (Finset.mem_filter.mp hi).2
  · intro hj
    have hadj := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj
    have hshell := C.oneDeep_neighbor_mem_interface hd hadj
    change j ∈ C.block ∩ shellSites C.centers at hshell
    rw [← D.vertex_image] at hshell
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hshell
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    simpa only [hi] using hadj

theorem oneDeep_neighborIndices_card (D : Data C.centers C.block)
    (hd : C.blockDeep.card = 1) :
    4 ≤ (C.oneDeep_neighborIndices D).card := by
  have h := C.oneDeep_actual_neighbor_count
  rw [← C.oneDeep_neighborIndices_image D hd,
    Finset.card_image_of_injective _ D.vertex.injective] at h
  exact h

/-- Every original face incident to the deep point has only actual shell
points as its other vertices. All rods still use C.faceWitness f. -/
theorem oneDeep_incident_face_vertices (hd : C.blockDeep.card = 1)
    (f : C.Face) (hroot : C.originLabel ∈ f.val) :
    f.val ⊆ insert C.originLabel C.interfaceShell := by
  intro j hj
  by_cases he : j = C.originLabel
  · subst j
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply C.oneDeep_neighbor_mem_interface hd
    exact ⟨Ne.symm he, f.witness,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hroot,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hj⟩

/-- A complete actual link, retaining all original incident faces. The
remaining geometric obligation is to identify its order with the induced
shell order and fill each intervening shell polygon, not to manufacture
new faces or new physical coordinates. -/
theorem oneDeep_exists_actual_link (hd : C.blockDeep.card = 1) :
    ∃ xs : List (Neighbor C.centers C.originLabel),
      xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ x, x ∈ xs) ∧
      (∀ x ∈ xs, x.val ∈ C.interfaceShell) ∧
      (∀ x y, (activeLink C.centers C.originLabel).Adj x y ↔
        s(x,y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : VoronoiFace C.centers => C.originLabel ∈ f.val)).image
        Subtype.val =
        ((DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun ab => ({C.originLabel, ab.1.val, ab.2.val} : Finset (Fin C.siteCount)))).toFinset := by
  have hroot : C.originLabel ∉ unitBoundaryCells C.centers :=
    mem_interiorSites.mp (Finset.mem_sdiff.mp C.originLabel_deep).1
  obtain ⟨xs, hn, hl, hc, he, hf⟩ :=
    exists_ordered_internal_link C.prepared.normalizedCover hroot
  exact ⟨xs, hn, hl, hc,
    fun x _ => C.oneDeep_neighbor_mem_interface hd x.property, he, hf⟩

/-- The complete actual input for either one-deep phase parent. Only the
integer parent equalities are supplied; the original central boundary,
its complete shell indexing, and all deep neighbors are constructed. -/
theorem oneDeep_actual_boundary_star {B k : ℕ}
    (hB : C.owners.card = B) (hk : C.interfaceShell.card = k)
    (hd : C.blockDeep.card = 1) (ha : C.outsideBlock.card = 0) (hlarge : 15 ≤ B) :
    ∃ D : Data C.centers C.block,
      D.size = k ∧ C.siteCount = B + k + 1 ∧
      4 ≤ (C.oneDeep_neighborIndices D).card ∧
      (C.oneDeep_neighborIndices D).image D.vertex =
        DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers C.originLabel := by
  let D := C.boundary_of_fifteen_le (by omega)
  refine ⟨D, ?_, C.oneDeep_siteCount hB hk hd ha,
    C.oneDeep_neighborIndices_card D hd,
    C.oneDeep_neighborIndices_image D hd⟩
  rw [D.size_eq_shell_card]
  exact hk

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! A sharp upper bound for the NUMBER OF ORIGINAL faces, without an
assumed outer triangulation. Count original face-edge incidences: every
edge has at most two original faces, while each of the B distinct actual
owner-circle edges has exactly one. The original Euler identity then
gives F+B+2 ≤ 2V. Equality of a selected family with all original faces
therefore follows from reaching this cardinal bound.

This is an upper bound, not an unsupported claim that Euler alone fixes F. -/
namespace DiskCovering.N27.Lower.Classification.ActualFaceBound

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients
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
end DiskCovering.N27.Lower.Classification.ActualFaceBound
end

section
/-! The numbered graph's common neighbors count exactly the original
central faces on each edge. In particular a rim edge has one third vertex
and every other central edge has two. -/
namespace DiskCovering.N27.Lower.Classification.CentralBlockLabels

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.CentralPatch.CentralBarrier
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

/-- Identify the third-label set with the actual faces on the same edge. -/
theorem common_neighbor_card_eq_pairFaces {i j : Fin (D.size + C.blockDeep.card)}
    (hij : j ∈ blockNeighbors C D i) :
    (blockNeighbors C D i ∩ blockNeighbors C D j).card =
      (pairFaces C.centers C.block (site C D i) (site C D j)).card := by
  classical
  let S := blockNeighbors C D i ∩ blockNeighbors C D j
  let a := site C D i
  let b := site C D j
  have hab : VoronoiAdjacent C.centers a b := (mem_blockNeighbors C D).mp hij
  have hleft (k : S) : VoronoiAdjacent C.centers a (site C D k.val) :=
    (mem_blockNeighbors C D).mp (Finset.mem_inter.mp k.property).1
  have hright (k : S) : VoronoiAdjacent C.centers b (site C D k.val) :=
    (mem_blockNeighbors C D).mp (Finset.mem_inter.mp k.property).2
  let face (k : S) : C.Face :=
    C.cliqueFace hab (hright k) (hleft k).symm
  have hface (k : S) : (face k).val = {a, b, site C D k.val} :=
    C.cliqueFace_labels hab (hright k) (hleft k).symm
  have hinj : Function.Injective face := by
    intro k l he
    have hm : site C D k.val ∈ (face k).val := by rw [hface]; simp
    rw [he, hface] at hm
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm :
        site C D k.val = a ∨ site C D k.val = b ∨ site C D k.val = site C D l.val) with
      ha | hb | he'
    · exact ((hleft k).1 ha.symm).elim
    · exact ((hright k).1 hb.symm).elim
    · exact Subtype.ext (site_injective C D he')
  have himage : S.attach.image face = pairFaces C.centers C.block a b := by
    ext f
    constructor
    · intro hf
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
      apply mem_pairFaces.mpr
      rw [hface]
      refine ⟨?_, by simp, by simp⟩
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> apply site_mem
    · intro hf
      obtain ⟨hfB, hfa, hfb⟩ := mem_pairFaces.mp hf
      obtain ⟨u, hfu, hua, hub⟩ := face_exists_third_label f a b
      obtain ⟨k, hk⟩ := exists_site C D (hfB hfu)
      have ha := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hua.symm hfa hfu
      have hb := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hub.symm hfb hfu
      have hkS : k ∈ S := Finset.mem_inter.mpr
        ⟨(mem_blockNeighbors C D).mpr (by rw [hk]; exact ha),
          (mem_blockNeighbors C D).mpr (by rw [hk]; exact hb)⟩
      apply Finset.mem_image.mpr
      refine ⟨⟨k, hkS⟩, by simp, Subtype.ext ?_⟩
      rw [hface]
      change ({a, b, site C D k} : Finset (Fin C.siteCount)) = f.val
      rw [hk]
      exact (f.eq_three_members hab.1 hua.symm hub.symm hfa hfb hfu).symm
  change S.card = _
  rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_attach]

theorem shell_next_mem_neighbors (s : Fin D.size) :
    (finRotate D.size s).castAdd C.blockDeep.card ∈
      blockNeighbors C D (s.castAdd C.blockDeep.card) := by
  rw [mem_blockNeighbors, site_shell, site_shell]
  obtain ⟨_, _, hs, ht, hne, _, _, _⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (D.insideFace s) (D.inside_edge s)
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover (D.insideFace s) hne hs ht

theorem rim_iff_shell_cycle (i j : Fin (D.size + C.blockDeep.card)) :
    ((site C D i, site C D j) ∈ rim C.centers C.block ∨
      (site C D j, site C D i) ∈ rim C.centers C.block) ↔
      ∃ s : Fin D.size,
        (i = s.castAdd C.blockDeep.card ∧
          j = (finRotate D.size s).castAdd C.blockDeep.card) ∨
        (j = s.castAdd C.blockDeep.card ∧
          i = (finRotate D.size s).castAdd C.blockDeep.card) := by
  rw [D.rim_pair_iff_cycle]
  simp only [← site_shell C D, (site_injective C D).eq_iff]

/-- All genuine central edges have exact incidence one on the shell
boundary and two in the interior of the patch. -/
theorem common_neighbor_card {i j : Fin (D.size + C.blockDeep.card)}
    (hdeep : deepSites C.centers ⊆ C.block) (hij : j ∈ blockNeighbors C D i) :
    (blockNeighbors C D i ∩ blockNeighbors C D j).card =
      if ∃ s : Fin D.size,
        (i = s.castAdd C.blockDeep.card ∧
          j = (finRotate D.size s).castAdd C.blockDeep.card) ∨
        (j = s.castAdd C.blockDeep.card ∧
          i = (finRotate D.size s).castAdd C.blockDeep.card)
      then 1 else 2 := by
  classical
  have hab := (mem_blockNeighbors C D).mp hij
  have hroot : C.root.val ∉ shellSites C.centers :=
    (Finset.mem_sdiff.mp C.originLabel_deep).2
  have hcard : 3 ≤ C.block.card := by
    have hs : D.size = C.interfaceShell.card := D.size_eq_shell_card
    have hsum := C.interfaceShell_add_deep
    have hsize := D.size_ge_three
    omega
  obtain ⟨f, hfi, hfj, hfB⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face
    C.prepared.normalizedCover C.root hroot hdeep hcard (site_mem C D i) (site_mem C D j) hab
  rw [common_neighbor_card_eq_pairFaces C D hij]
  have hc := C.pair_card (Q := C.block) hab.1 ⟨f, mem_pairFaces.mpr ⟨hfB, hfi, hfj⟩⟩
  simpa only [rim_iff_shell_cycle C D i j] using hc

end
end DiskCovering.N27.Lower.Classification.CentralBlockLabels
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def ownerEnumeration (j : Fin C.owners.card) : Fin C.siteCount :=
  (C.owners.equivFin.symm j).val

theorem ownerEnumeration_mem (j : Fin C.owners.card) :
    C.ownerEnumeration j ∈ C.owners :=
  (C.owners.equivFin.symm j).property

theorem ownerEnumeration_injective : Function.Injective C.ownerEnumeration := by
  intro i j hij
  exact C.owners.equivFin.symm.injective (Subtype.ext hij)

def cycleOwnerIndex (i : Fin C.ownerCycle.count) : Fin C.owners.card :=
  C.owners.equivFin ⟨C.ownerCycle.owner i, (C.ownerCycle_exact _).mpr ⟨i, rfl⟩⟩

theorem cycleOwnerIndex_bijective : Function.Bijective C.cycleOwnerIndex := by
  constructor
  · intro i j hij
    have hlabel := congrArg Subtype.val (C.owners.equivFin.injective hij)
    exact C.ownerCycle.owner_injective hlabel
  · intro j
    obtain ⟨i, hi⟩ := (C.ownerCycle_exact (C.ownerEnumeration j)).mp
      (C.ownerEnumeration_mem j)
    refine ⟨i, ?_⟩
    apply C.owners.equivFin.symm.injective
    dsimp only [cycleOwnerIndex]
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext hi

def ownerCycleEquiv : Fin C.ownerCycle.count ≃ Fin C.owners.card :=
  Equiv.ofBijective C.cycleOwnerIndex C.cycleOwnerIndex_bijective

theorem cycleOwnerIndex_label (i : Fin C.ownerCycle.count) :
    C.ownerEnumeration (C.cycleOwnerIndex i) = C.ownerCycle.owner i := by
  simp [ownerEnumeration, cycleOwnerIndex]

def ownerHalfAngle (j : Fin C.owners.card) : ℝ :=
  C.ownerCycle.halfArc (C.ownerCycleEquiv.symm j)

theorem ownerHalfAngle_sum : (∑ j : Fin C.owners.card, C.ownerHalfAngle j) = Real.pi := by
  calc
    _ = ∑ i : Fin C.ownerCycle.count, C.ownerCycle.halfArc i :=
      Equiv.sum_comp C.ownerCycleEquiv.symm C.ownerCycle.halfArc
    _ = Real.pi := C.ownerCycle.halfArc_sum

def boundarySupportOwner (D : Data C.centers C.block) (i : Fin D.size) :
    Fin C.owners.card :=
  C.owners.equivFin ⟨D.support i, D.support_outer i⟩

theorem boundarySupportOwner_label (D : Data C.centers C.block) (i : Fin D.size) :
    C.ownerEnumeration (C.boundarySupportOwner D i) = D.support i := by
  simp [ownerEnumeration, boundarySupportOwner]

/-- The three original rods use the same outside-face witness. -/
theorem boundarySupport_three_rods (D : Data C.centers C.block) (i : Fin D.size) :
    sqDist (C.faceWitness (D.outsideFace i)) (C.centers (D.support i)) ≤
        C.coveringRadius ^ 2 ∧
    sqDist (C.faceWitness (D.outsideFace i)) (C.centers (D.vertex i)) ≤
        C.coveringRadius ^ 2 ∧
    sqDist (C.faceWitness (D.outsideFace i))
        (C.centers (D.vertex (finRotate D.size i))) ≤ C.coveringRadius ^ 2 := by
  refine ⟨C.faceWitness_rods _ ?_, C.faceWitness_rods _ ?_, C.faceWitness_rods _ ?_⟩
  all_goals rw [D.outside_vertices]; simp

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! A necessary subnet used by the original `possible_chords` filter.
An actual non-rim central edge already has two ORIGINAL block faces.
Consequently no owner can be adjacent to both endpoints: its three-clique
would supply a third original face. No outer triangulation or annulus
enumeration is assumed by this argument. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.N27.Lower.Classification.CentralBlockLabels DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- Two block faces saturate the actual pair incidence. Every third label
of a true three-clique on this pair therefore lies in the same block. -/
theorem clique_third_mem_block_of_two_faces {a b o : Fin C.siteCount}
    (hab : VoronoiAdjacent C.centers a b)
    (hbo : VoronoiAdjacent C.centers b o)
    (hoa : VoronoiAdjacent C.centers o a)
    (hfaces : (pairFaces C.centers C.block a b).card = 2) : o ∈ C.block := by
  by_contra ho
  let f := C.cliqueFace hab hbo hoa
  have hf : f.val = {a,b,o} := C.cliqueFace_labels hab hbo hoa
  have hfnot : f ∉ pairFaces C.centers C.block a b := by
    intro hm
    exact ho ((mem_pairFaces.mp hm).1 (by rw [hf]; simp))
  have hsub : insert f (pairFaces C.centers C.block a b) ⊆
      pairFaces C.centers Finset.univ a b := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · apply mem_pairFaces.mpr
      exact ⟨Finset.subset_univ _, by rw [hf]; simp, by rw [hf]; simp⟩
    · obtain ⟨_,ha,hb⟩ := mem_pairFaces.mp hg
      exact mem_pairFaces.mpr ⟨Finset.subset_univ _,ha,hb⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfnot,hfaces] at hc
  have hb : (pairFaces C.centers Finset.univ a b).card ≤ 2 :=
    C.pair_card_le_two Finset.univ hab.1
  omega

/-- This is phrased on the unchanged central enumeration, not on a
necessary subnet whose degrees or incidences might have decreased. -/
theorem nonrim_common_neighbor_mem_block (D : Data C.centers C.block)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block)
    {i j : Fin (D.size+C.blockDeep.card)} {o : Fin C.siteCount}
    (hij : j ∈ blockNeighbors C D i)
    (hrim : ¬ ((site C D i,site C D j) ∈ rim C.centers C.block ∨
      (site C D j,site C D i) ∈ rim C.centers C.block))
    (hjo : VoronoiAdjacent C.centers (site C D j) o)
    (hoi : VoronoiAdjacent C.centers o (site C D i)) : o ∈ C.block := by
  have hcycle : ¬ ∃ s : Fin D.size,
      (i = s.castAdd C.blockDeep.card ∧
        j = (finRotate D.size s).castAdd C.blockDeep.card) ∨
      (j = s.castAdd C.blockDeep.card ∧
        i = (finRotate D.size s).castAdd C.blockDeep.card) :=
    fun h => hrim ((rim_iff_shell_cycle C D i j).mpr h)
  have hc := common_neighbor_card C D hdeep hij
  rw [ite_eq_right hcycle,common_neighbor_card_eq_pairFaces C D hij] at hc
  exact C.clique_third_mem_block_of_two_faces ((mem_blockNeighbors C D).mp hij) hjo hoi hc

/-- A nonconsecutive actual shell chord cannot have a shared actual
owner. This justifies the shared-owner rejection in all four original
parent generators, with closed Voronoi adjacencies throughout. -/
theorem shell_chord_no_shared_owner (D : Data C.centers C.block)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block)
    (a b : Fin D.size) (hab : VoronoiAdjacent C.centers (D.vertex a) (D.vertex b))
    (habnext : b ≠ finRotate D.size a) (hbanext : a ≠ finRotate D.size b)
    {o : Fin C.siteCount} (ho : o ∈ C.owners)
    (hao : VoronoiAdjacent C.centers (D.vertex a) o)
    (hbo : VoronoiAdjacent C.centers (D.vertex b) o) : False := by
  have hrim : ¬ ((D.vertex a,D.vertex b) ∈ rim C.centers C.block ∨
      (D.vertex b,D.vertex a) ∈ rim C.centers C.block) := by
    rw [D.rim_pair_iff_cycle]
    rintro ⟨s,⟨ha,hb⟩ | ⟨hb,ha⟩⟩
    · have ha' := D.vertex.injective ha
      have hb' := D.vertex.injective hb
      exact habnext (by simpa only [ha'] using hb')
    · have hb' := D.vertex.injective hb
      have ha' := D.vertex.injective ha
      exact hbanext (by simpa only [hb'] using ha')
  have hij : b.castAdd C.blockDeep.card ∈ blockNeighbors C D (a.castAdd C.blockDeep.card) :=
    (mem_blockNeighbors C D).mpr (by simpa only [site_shell] using hab)
  have hoB := C.nonrim_common_neighbor_mem_block D hdeep hij
    (by simpa only [site_shell] using hrim)
    (by simpa only [site_shell] using hbo)
    (by simpa only [site_shell] using hao.symm)
  exact (mem_interiorSites.mp (C.block_subset_nonowners hoB)) ho




end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Reindex the accepted actual central incidence theorem without changing
any physical site or original face. The enumeration is an arbitrary bijection
onto the SAME block, not an abstract graph assumed to be realizable. -/
namespace DiskCovering.N27.Lower.Classification.CentralEnumeration

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def common {n : ℕ} (v : Fin n → Fin C.siteCount) (a b : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j =>
    VoronoiAdjacent C.centers (v a) (v j) ∧ VoronoiAdjacent C.centers (v b) (v j)

/-- Cardinality transport to the already accepted `CentralBlockLabels`
enumeration. This is the only reindexing step used by the two-deep graph. -/
theorem common_card_rim (D : Data C.centers C.block) {n : ℕ} (v : Fin n → Fin C.siteCount)
    (hinj : Function.Injective v) (hmem : ∀ i, v i ∈ C.block)
    (hsurj : ∀ j ∈ C.block, ∃ i, v i = j)
    (hdeep : deepSites C.centers ⊆ C.block) (a b : Fin n)
    (hab : VoronoiAdjacent C.centers (v a) (v b)) :
    (common C v a b).card =
      if (v a,v b) ∈ rim C.centers C.block ∨ (v b,v a) ∈ rim C.centers C.block
      then 1 else 2 := by
  classical
  let e : Fin n → Fin (D.size + C.blockDeep.card) :=
    fun i => Classical.choose (DiskCovering.N27.Lower.Classification.CentralBlockLabels.exists_site C D (hmem i))
  have he (i : Fin n) : DiskCovering.N27.Lower.Classification.CentralBlockLabels.site C D (e i) = v i :=
    Classical.choose_spec (DiskCovering.N27.Lower.Classification.CentralBlockLabels.exists_site C D (hmem i))
  have einj : Function.Injective e := by
    intro i j h
    apply hinj
    rw [← he i, ← he j, h]
  have esurj : Function.Surjective e := by
    intro j
    obtain ⟨i, hi⟩ := hsurj _ (DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_mem C D j)
    refine ⟨i, DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_injective C D ?_⟩
    rw [he, hi]
  have himage : (common C v a b).image e =
      DiskCovering.N27.Lower.Classification.CentralBlockLabels.blockNeighbors C D (e a) ∩
        DiskCovering.N27.Lower.Classification.CentralBlockLabels.blockNeighbors C D (e b) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hia, hib⟩ := (Finset.mem_filter.mp hi).2
      apply Finset.mem_inter.mpr
      constructor <;> rw [DiskCovering.N27.Lower.Classification.CentralBlockLabels.mem_blockNeighbors, he, he]
      · exact hia
      · exact hib
    · intro hj
      obtain ⟨i, rfl⟩ := esurj j
      obtain ⟨hia, hib⟩ := Finset.mem_inter.mp hj
      rw [DiskCovering.N27.Lower.Classification.CentralBlockLabels.mem_blockNeighbors, he, he] at hia hib
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib⟩, rfl⟩
  have hab' : e b ∈ DiskCovering.N27.Lower.Classification.CentralBlockLabels.blockNeighbors C D (e a) := by
    rw [DiskCovering.N27.Lower.Classification.CentralBlockLabels.mem_blockNeighbors, he, he]
    exact hab
  have hc := DiskCovering.N27.Lower.Classification.CentralBlockLabels.common_neighbor_card C D hdeep hab'
  rw [← Finset.card_image_of_injective (common C v a b) einj, himage, hc]
  have hrim := (DiskCovering.N27.Lower.Classification.CentralBlockLabels.rim_iff_shell_cycle C D (e a) (e b)).symm
  rw [he, he] at hrim
  exact if_congr hrim rfl rfl

end
end DiskCovering.N27.Lower.Classification.CentralEnumeration
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_le_of_sq_le unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def ownerRadial (o : Fin C.owners.card) : ℝ :=
  length (C.centers (C.ownerEnumeration o))

theorem ownerRadial_mem (o : Fin C.owners.card) :
    C.ownerRadial o ∈ Set.Icc (1-upperRadius) 1 := by
  constructor
  · have hf := C.owner_far (C.ownerEnumeration_mem o)
    dsimp [ownerRadial]
    linarith [C.below_upper]
  · exact length_le_of_sq_le (by norm_num)
      (by simpa using (unitDisk_iff _).mp (C.prepared.normalized (C.ownerEnumeration o)))

theorem ownerHalfAngle_le_footprint (o : Fin C.owners.card) :
    C.ownerHalfAngle o ≤ DiskCovering.N27.Lower.Classification.SupportPrices.footprint (C.ownerRadial o) := by
  let i := C.ownerCycleEquiv.symm o
  have hi : C.cycleOwnerIndex i = o := C.ownerCycleEquiv.apply_symm_apply o
  have hlabel := C.cycleOwnerIndex_label i
  rw [hi] at hlabel
  have hends := C.ownerCycle.arc_endpoints i
  have ha := cell_distance_le C.covers_actual hends.1
  have hb := cell_distance_le C.covers_actual hends.2
  have hrad : C.coveringRadius^2 ≤ upperRadius^2 := by
    nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
  have hp (t : ℝ) : unitPoint (2*Real.pi*t) = boundaryPoint t := by
    simp only [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,boundaryPoint,one_mul]
  have hhalf0 := C.ownerCycle.halfArc_pos i
  have hhalf1 := C.ownerCycle.halfArc_lt_pi_div_six
    C.prepared.normalizedCover C.radius_lt_half i
  have he : (2*Real.pi*C.ownerCycle.turns i.succ-
      2*Real.pi*C.ownerCycle.turns i.castSucc)/2 = C.ownerCycle.halfArc i := by
    unfold DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc
    ring
  have hc : 0 < length (C.centers (C.ownerCycle.owner i)) := by
    rw [← hlabel]
    have hd := (C.ownerRadial_mem o).1
    change 1-upperRadius ≤ length (C.centers (C.ownerEnumeration o)) at hd
    linarith [upperRadius_lt_one]
  have h := DiskCovering.N27.Lower.Classification.SupportPrices.halfArc_le_footprint hc
    (a := 2*Real.pi*C.ownerCycle.turns i.castSucc)
    (b := 2*Real.pi*C.ownerCycle.turns i.succ)
    (by linarith) (by linarith [Real.pi_pos])
    (by rw [hp]; exact ha.trans hrad)
    (by rw [hp]; exact hb.trans hrad)
  rw [he,← hlabel] at h
  exact h

def singleSupportCapacity (o : Fin C.owners.card) : ℝ :=
  DiskCovering.N27.Lower.Classification.SupportPrices.singleCapacity (C.ownerRadial o)

def multipleSupportCapacity (o : Fin C.owners.card) : ℝ :=
  DiskCovering.N27.Lower.Classification.SupportPrices.multipleCapacity (C.ownerRadial o)


end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (blend length length_vsub_swap length_vsub_triangle vsmul vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

private theorem distance_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

def supportWitness (D : Data C.centers C.block) (i : Fin D.size) : Point :=
  C.faceWitness (D.outsideFace i)

theorem supportWitness_radial_lower (D : Data C.centers C.block) (i : Fin D.size) :
    C.ownerRadial (C.boundarySupportOwner D i) - upperRadius ≤
      length (C.supportWitness D i) := by
  have hrod := (C.boundarySupport_three_rods D i).1
  have hlength := length_le_radius_of_sqDist_le C.radius_nonneg hrod
  change length (vsub (C.supportWitness D i) (C.centers (D.support i))) ≤
    C.coveringRadius at hlength
  have htriangle := length_vsub_triangle
    (C.centers (C.ownerEnumeration (C.boundarySupportOwner D i)))
    (C.supportWitness D i) (0, 0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (C.centers (C.ownerEnumeration (C.boundarySupportOwner D i)))
      (C.supportWitness D i)] at htriangle
  rw [C.boundarySupportOwner_label D i] at htriangle
  change length (C.centers (D.support i)) ≤
    length (vsub (C.supportWitness D i) (C.centers (D.support i))) +
      length (C.supportWitness D i) at htriangle
  change length (C.centers (C.ownerEnumeration (C.boundarySupportOwner D i))) -
    upperRadius ≤ length (C.supportWitness D i)
  rw [C.boundarySupportOwner_label D i]
  linarith [C.below_upper]

/-- Each real supported shell segment is contained in the exact periodic
direction cap of its original face-witness disk. -/
theorem support_single_ray_cap (D : Data C.centers C.block) (i : Fin D.size)
    {t scale turn : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hscale : 0 < scale)
    (hray : blend t (C.centers (D.vertex i))
      (C.centers (D.vertex (finRotate D.size i))) = vsmul scale (boundaryPoint turn)) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (C.supportWitness D i))
      (C.singleSupportCapacity (C.boundarySupportOwner D i) / Real.pi) turn := by
  have hrod := C.boundarySupport_three_rods D i
  have hfirst : sqDist (C.centers (D.vertex i)) (C.supportWitness D i) ≤
      C.coveringRadius ^ 2 := by
    simpa [supportWitness, distance_swap] using hrod.2.1
  have hsecond : sqDist (C.centers (D.vertex (finRotate D.size i)))
      (C.supportWitness D i) ≤ C.coveringRadius ^ 2 := by
    simpa [supportWitness, distance_swap] using hrod.2.2
  have hrad : C.coveringRadius ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  have hseg : sqDist (blend t (C.centers (D.vertex i))
      (C.centers (D.vertex (finRotate D.size i)))) (C.supportWitness D i) ≤ upperRadius ^ 2 :=
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.blend_in_disk ht0 ht1 hfirst hsecond).trans hrad
  have hd := (C.ownerRadial_mem (C.boundarySupportOwner D i)).1
  have hw := C.supportWitness_radial_lower D i
  have hden : 0 < C.ownerRadial (C.boundarySupportOwner D i) - upperRadius := by
    linarith [upperRadius_lt_quarter]
  have hfar : upperRadius < length (C.supportWitness D i) := by
    linarith [upperRadius_lt_quarter]
  apply DiskCovering.Geometry.CentralPatch.DiskRayCone.periodicCap_mono ?_
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.ray_mem_of_rep upperRadius_pos.le hfar hscale hray hseg)
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arcsin_le_arcsin
  apply (div_le_div_iff₀ (upperRadius_pos.trans hfar) hden).2
  nlinarith [upperRadius_pos]

/-- Every segment assigned to one owner lies in the one common cap centered
at that original owner, even when its supported edges are nonconsecutive. -/
theorem support_multiple_ray_cap (D : Data C.centers C.block) (i : Fin D.size)
    {t scale turn : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hscale : 0 < scale)
    (hray : blend t (C.centers (D.vertex i))
      (C.centers (D.vertex (finRotate D.size i))) = vsmul scale (boundaryPoint turn)) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (C.centers (D.support i)))
      (C.multipleSupportCapacity (C.boundarySupportOwner D i) / Real.pi) turn := by
  have hrod := C.boundarySupport_three_rods D i
  have hfirst : sqDist (C.centers (D.vertex i)) (C.supportWitness D i) ≤
      C.coveringRadius ^ 2 := by
    simpa [supportWitness, distance_swap] using hrod.2.1
  have hsecond : sqDist (C.centers (D.vertex (finRotate D.size i)))
      (C.supportWitness D i) ≤ C.coveringRadius ^ 2 := by
    simpa [supportWitness, distance_swap] using hrod.2.2
  have hseg := DiskCovering.Geometry.CentralPatch.DiskRayCone.blend_in_disk ht0 ht1 hfirst hsecond
  have howner : sqDist (C.centers (D.support i)) (C.supportWitness D i) ≤
      C.coveringRadius ^ 2 := by
    rw [distance_swap]
    exact hrod.1
  have hdist := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hseg howner
  have hrad : 4 * C.coveringRadius ^ 2 ≤ (2 * upperRadius) ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  have hfar : 2 * upperRadius < length (C.centers (D.support i)) := by
    have h := (C.ownerRadial_mem (C.boundarySupportOwner D i)).1
    dsimp [ownerRadial] at h
    rw [C.boundarySupportOwner_label D i] at h
    linarith [upperRadius_lt_quarter]
  have hcap := DiskCovering.Geometry.CentralPatch.DiskRayCone.ray_mem_of_rep (by linarith [upperRadius_pos] : 0 ≤ 2 * upperRadius)
    hfar hscale hray (hdist.trans hrad)
  convert hcap using 1
  dsimp [DiskCovering.Geometry.CentralPatch.DiskRayCone.width, DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture, multipleSupportCapacity,
    DiskCovering.N27.Lower.Classification.SupportPrices.multipleCapacity, ownerRadial]
  rw [C.boundarySupportOwner_label D i]

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Real rays meet the original central rim, retaining its actual face and
owner identities. The central boundary's hypotheses remain explicit. -/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (blend length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open DiskCovering.Geometry.Rod (orient_cyclic triangle_of_halfplanes)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier DiskCovering.Geometry.Basic.VoronoiFaceFrontier DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Basic.PlaneTriangleTopology
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def closedBlockRegion : Set Point := triangleUnion (faces C.centers C.block)

theorem closedBlockRegion_compact : IsCompact C.closedBlockRegion :=
  triangleUnion_isCompact C.prepared.normalizedCover C.prepared.normalized _

theorem closedBlockRegion_frontier_subset :
    frontier C.closedBlockRegion ⊆ edgeTrace C.centers (rim C.centers C.block) :=
  triangleUnion_frontier_subset_trace C.prepared.normalizedCover C.prepared.normalized _

theorem origin_blockFace_exists :
    ∃ f : VoronoiFace C.centers, f ∈ faces C.centers C.block ∧ C.originLabel ∈ f.val := by
  have hrootI : C.originLabel ∉ unitBoundaryCells C.centers :=
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp C.root.property
  obtain ⟨j,hj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors_nonempty
    C.prepared.private_points C.originLabel hrootI
  obtain ⟨f,hrootf,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face
    C.prepared.normalizedCover hrootI hj
  refine ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,hrootf⟩
  intro i hi
  by_cases hir : i = C.originLabel
  · simpa only [hir] using C.originLabel_mem_block
  · apply C.cutData.deep_neighbors C.originLabel C.originLabel_mem_block
      (Finset.mem_sdiff.mp C.originLabel_deep).2 i
    exact ⟨Ne.symm hir, f.witness,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hrootf,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hi⟩

theorem originLabel_center_mem_closedBlockRegion :
    C.centers C.originLabel ∈ C.closedBlockRegion := by
  obtain ⟨f,hf,hroot⟩ := C.origin_blockFace_exists
  refine ⟨f,hf,?_⟩
  have hroot' : C.originLabel ∈ (positiveTriangle f).vertices := by
    rwa [positiveTriangle_vertices]
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hroot'
  have harea := positiveTriangle_positive C.prepared.normalizedCover f
  rcases hroot' with he | he | he <;> rw [he]
  · exact triangle_of_halfplanes harea (by simp)
      (by rw [← orient_cyclic]; exact harea.le) (by simp)
  · exact triangle_of_halfplanes harea (by simp) (by simp)
      (by rw [orient_cyclic]; exact harea.le)
  · exact triangle_of_halfplanes harea harea.le (by simp) (by simp)

theorem originLabel_center_near : length (C.centers C.originLabel) ≤ C.coveringRadius := by
  apply length_le_of_sq_le C.radius_nonneg
  have h := cell_distance_le C.prepared.cover C.originLabel_cell
  simpa [sqDist,sqNorm] using h

theorem actualShell_segment_far (D : Data C.centers C.block) (i : Fin D.size)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    upperRadius < length (blend t (C.centers (D.vertex i))
      (C.centers (D.vertex (finRotate D.size i)))) := by
  let x := blend t (C.centers (D.vertex i))
    (C.centers (D.vertex (finRotate D.size i)))
  let w := C.supportWitness D i
  have hrods := C.boundarySupport_three_rods D i
  have ha : sqDist (C.centers (D.vertex i)) w ≤ C.coveringRadius ^ 2 := by
    dsimp [w,supportWitness,sqDist] at *
    nlinarith [hrods.2.1]
  have hb : sqDist (C.centers (D.vertex (finRotate D.size i))) w ≤ C.coveringRadius ^ 2 := by
    dsimp [w,supportWitness,sqDist] at *
    nlinarith [hrods.2.2]
  have hdist := DiskCovering.Geometry.CentralPatch.DiskRayCone.blend_in_disk ht ht1 ha hb
  have hlen := length_le_radius_of_sqDist_le C.radius_nonneg hdist
  have htri := length_vsub_triangle w x (0,0)
  rw [length_vsub_zero, length_vsub_zero] at htri
  have hw := C.supportWitness_radial_lower D i
  have howner := (C.ownerRadial_mem (C.boundarySupportOwner D i)).1
  change length (vsub x w) ≤ C.coveringRadius at hlen
  rw [length_vsub_swap w x] at htri
  change C.ownerRadial (C.boundarySupportOwner D i) - upperRadius ≤ length w at hw
  change upperRadius < length x
  linarith [upperRadius_lt_quarter, C.below_upper]

theorem upperDisk_subset_closedBlockRegion (D : Data C.centers C.block) :
    {p : Point | sqNorm p < upperRadius^2} ⊆ C.closedBlockRegion := by
  have hfar {p : Point} (hp : p ∈ frontier C.closedBlockRegion) : upperRadius < length p := by
    obtain ⟨e,he,t,ht,ht1,hp⟩ := C.closedBlockRegion_frontier_subset hp
    rw [D.rim_complete] at he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rw [hp]
    exact C.actualShell_segment_far D i ht ht1
  have hseed : C.centers C.originLabel ∈ interior C.closedBlockRegion := by
    by_contra hn
    have hf : C.centers C.originLabel ∈ frontier C.closedBlockRegion :=
      ⟨by rw [C.closedBlockRegion_compact.isClosed.closure_eq]
          exact C.originLabel_center_mem_closedBlockRegion, hn⟩
    exact not_lt_of_ge (C.originLabel_center_near.trans C.below_upper.le) (hfar hf)
  apply disk_subset_of_frontier_barrier C.centers C.closedBlockRegion_compact.isClosed
  · refine ⟨C.centers C.originLabel,hseed,?_⟩
    have hlen := C.originLabel_center_near.trans_lt C.below_upper
    have hn := length_nonneg (C.centers C.originLabel)
    change sqNorm (C.centers C.originLabel) < upperRadius^2
    rw [← length_sq]
    nlinarith [upperRadius_pos]
  · intro p hp _
    have hp' := hfar hp
    have hn := length_nonneg p
    rw [← length_sq]
    nlinarith [upperRadius_pos]

theorem actualShell_ray_hit (D : Data C.centers C.block) (u : Point) (hu : sqNorm u = 1) :
    ∃ i : Fin D.size, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ s : ℝ, 0 < s ∧
      blend t (C.centers (D.vertex i))
        (C.centers (D.vertex (finRotate D.size i))) = vsmul s u := by
  let x : Point := vsmul (upperRadius/2) u
  have hxnorm : sqNorm x = (upperRadius/2)^2 := by
    dsimp [x]
    rw [sqNorm_scale,hu,mul_one]
  have hx : x ∈ C.closedBlockRegion := C.upperDisk_subset_closedBlockRegion D (by
    change sqNorm x < upperRadius^2
    rw [hxnorm]
    nlinarith [upperRadius_pos])
  have hxne : x ≠ (0,0) := by
    intro he
    have hz : sqNorm x = 0 := by simp [he,sqNorm]
    rw [hxnorm] at hz
    nlinarith [upperRadius_pos]
  obtain ⟨a,ha,hfront⟩ := DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray_frontier C.closedBlockRegion_compact
    (0,0) x hx hxne
  obtain ⟨e,he,t,ht,ht1,hseg⟩ := C.closedBlockRegion_frontier_subset hfront
  rw [D.rim_complete] at he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  refine ⟨i,t,ht,ht1,a*(upperRadius/2),mul_pos (by linarith) (by linarith [upperRadius_pos]),?_⟩
  rw [← hseg]
  apply Prod.ext <;> dsimp [DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray,x,vadd,vsmul,vsub] <;> ring

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end
