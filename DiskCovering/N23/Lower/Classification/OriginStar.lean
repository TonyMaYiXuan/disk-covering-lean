module

public import DiskCovering.N23.Lower.Classification.CentralCycle
public import DiskCovering.Geometry.CentralPatch.AffineCarrier
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath

@[expose] public section

/-! A deep site selected from a positive barycentric coefficient of a
true origin-containing face. The selection is independent of the site
whose Voronoi cell contains the origin. Strict affine support proves that
every other origin-containing face also contains this selected label.
Consequently its actual star has one turn even when other deep sites are
present. No radial lower bound is imposed on those other deep sites. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.Geometry.Basic.ActualFaceSupport
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover)

theorem positive_near_corner (f : D.Face)
    (H : FaceCombination D.prepared.toPreparedCover f (0,0)) :
    ∃ j : Fin 3, 0 < H.weight j ∧ length (D.center (f.labels j)) ≤ D.rho := by
  have hpos : ∃ j : Fin 3, 0 < H.weight j := by
    have hsum : (0 : ℝ) < ∑ j, H.weight j := by rw [H.sum_one]; norm_num
    obtain ⟨j,_,hj⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => H.nonnegative j)).mp hsum
    exact ⟨j,hj⟩
  by_contra hnone
  have hfar (j : Fin 3) (hj : 0 < H.weight j) :
      D.rho < length (D.center (f.labels j)) :=
    lt_of_not_ge (fun hl => hnone ⟨j,hj,hl⟩)
  have hsquare (j : Fin 3) (hj : 0 < H.weight j) :
      D.rho^2 < sqDist (0,0) (D.center (f.labels j)) := by
    have hs := length_sq (D.center (f.labels j))
    have hr := D.radius_nonneg
    have hp := hfar j hj
    have hid : sqDist (0,0) (D.center (f.labels j)) = sqNorm (D.center (f.labels j)) := by
      unfold sqDist sqNorm
      ring
    rw [hid]
    nlinarith [length_nonneg (D.center (f.labels j))]
  have henergy : D.rho^2 < H.energy := by
    have hh : (∑ j : Fin 3, H.weight j*D.rho^2) <
        ∑ j : Fin 3, H.weight j*sqDist (0,0) (D.center (f.labels j)) := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : 0 < H.weight j
        · exact (mul_lt_mul_of_pos_left (hsquare j hj) hj).le
        · have he : H.weight j = 0 := le_antisymm (le_of_not_gt hj) (H.nonnegative j)
          simp only [he,zero_mul,le_refl]
      · obtain ⟨j,hj⟩ := hpos
        exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (hsquare j hj) hj⟩
    rw [← Finset.sum_mul,H.sum_one,one_mul] at hh
    exact hh
  have he := H.own_witness_energy
  have hb := faceSquareRadius_le D.prepared.toPreparedCover f
  have hn : 0 ≤ sqDist (0,0) (D.prepared.faceWitness f) := by unfold sqDist; positivity
  linarith only [henergy,he,hb,hn]

structure OriginStar where
  face : D.Face
  combination : FaceCombination D.prepared.toPreparedCover face (0,0)
  corner : Fin 3
  positive : 0 < combination.weight corner
  near : length (D.center (face.labels corner)) ≤ D.rho
  inner : ∀ i ∈ face.val, i ∉ unitBoundaryCells D.center

theorem originStar_exists : Nonempty (OriginStar D) := by
  obtain ⟨f,⟨H⟩,hinner⟩ :=
    DiskCovering.Geometry.CentralPatch.AffineCarrier.origin_inner_face D.prepared.toPreparedCover D.rho_third
  obtain ⟨j,hj,hnear⟩ := positive_near_corner D f H
  exact ⟨⟨f,H,j,hj,hnear,hinner⟩⟩

def chosenOriginStar : OriginStar D := Classical.choice D.originStar_exists

namespace OriginStar

variable {D} (S : OriginStar D)

def site : Fin D.m := S.face.labels S.corner

theorem site_mem : S.site ∈ S.face.val := S.face.labels_mem S.corner

theorem interior : S.site ∈ interiorSites D.center :=
  mem_interiorSites.mpr (S.inner S.site S.site_mem)

theorem not_shell : S.site ∉ shellSites D.center := by
  intro hs
  have hh := shell_far D.covering hs
  have hn : length (D.center S.site) ≤ D.rho := S.near
  linarith [D.rho_quarter]

theorem deep : S.site ∈ deepSites D.center := Finset.mem_sdiff.mpr ⟨S.interior,S.not_shell⟩

theorem central_deep : S.site ∈ D.centralDeep := by
  rw [D.centralDeep_eq]
  exact S.deep

theorem central_mem : S.site ∈ D.centralBlock := (Finset.mem_sdiff.mp S.central_deep).1

theorem ne_rim (i : Fin D.centralBoundary.size) : S.site ≠ D.centralBoundary.vertex i :=
  fun he => S.not_shell (he.symm ▸ (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2)

theorem all_carriers_contain (g : D.Face)
    (G : FaceCombination D.prepared.toPreparedCover g (0,0)) :
    S.site ∈ g.val := G.positive_weight_in_common_face S.combination S.corner S.positive

theorem outside_avoids_origin (g : D.Face) (hg : S.site ∉ g.val) :
    (0,0) ∉ convexHull ℝ (↑(g.val.image D.center) : Set Point) := by
  intro hh
  obtain ⟨G⟩ := DiskCovering.Geometry.CentralPatch.AffineCarrier.combination_of_hull D.prepared.toPreparedCover g (0,0) hh
  exact hg (S.all_carriers_contain g G)

/-- Strict separation provides one actual half-plane for each outside
face. Other deep vertices need no radial lower bound. -/
theorem outside_halfPlane (g : D.Face) (hg : S.site ∉ g.val) :
    ∃ w : Point, ∀ i ∈ g.val, 0 < dot w (D.center i) := by
  obtain ⟨l,a,hzero,hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (↑(g.val.image D.center) : Set Point))
    ((g.val.image D.center).finite_toSet.isClosed_convexHull ℝ)
    (S.outside_avoids_origin g hg)
  let w : Point := (l (1,0),l (0,1))
  have hcoords (x : Point) : l x = dot w x := by
    have he : x = x.1 • ((1,0) : Point)+x.2 • ((0,1) : Point) := by ext <;> simp
    calc
      l x = l (x.1 • ((1,0) : Point)+x.2 • ((0,1) : Point)) := congrArg l he
      _ = x.1*l (1,0)+x.2*l (0,1) := by simp only [map_add,map_smul,smul_eq_mul]
      _ = dot w x := by dsimp only [w,dot]; ring
  refine ⟨w,?_⟩
  intro i hi
  have hh := hsep (D.center i) (subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  have hz : l (0,0) = 0 := by change l 0 = 0; exact map_zero l
  rw [hz] at hzero
  rw [hcoords] at hh
  linarith

abbrev Face := IncidentFace D.center S.site
def starFaces : Finset D.Face := Finset.univ.filter fun f => S.site ∈ f.val
def outsideFaces : Finset D.Face := Finset.univ.filter fun f => S.site ∉ f.val
def starBoundary : Finset (Fin D.m × Fin D.m) :=
  boundaryEdges S.starFaces (fun f => directedEdges (positiveTriangle f))

theorem outside_face_turn_zero (g : D.Face) (hg : g ∈ S.outsideFaces) :
    (∑ e ∈ directedEdges (positiveTriangle g),
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)) = 0 := by
  obtain ⟨w,hw⟩ := S.outside_halfPlane g (Finset.mem_filter.mp hg).2
  let t := positiveTriangle g
  have ht := positiveTriangle_valid D.normalizedCover g
  have ha : t.a ∈ g.val := by rw [← positiveTriangle_vertices g]; simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hb : t.b ∈ g.val := by rw [← positiveTriangle_vertices g]; simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hc : t.c ∈ g.val := by rw [← positiveTriangle_vertices g]; simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hh := DiskCovering.Geometry.Basic.SignedAngle.triangle_zero_of_halfPlane (hw _ ha) (hw _ hb) (hw _ hc)
  have hturn : DiskCovering.Geometry.Basic.SignedAngle.turn (D.center t.a) (D.center t.b)+
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center t.b) (D.center t.c)+
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center t.c) (D.center t.a) = 0 := by
    unfold DiskCovering.Geometry.Basic.SignedAngle.turn
    rw [← add_div,← add_div,hh,zero_div]
  have hAB : (t.a,t.b) ≠ (t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have hAC : (t.a,t.b) ≠ (t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have hBC : (t.b,t.c) ≠ (t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  change (∑ e ∈ directedEdges t, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)) = 0
  simpa only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hAB,hAC,hBC,or_self,not_false_eq_true,Finset.sum_singleton,Prod.fst,Prod.snd,add_assoc] using hturn

theorem outside_edge_turn_antisymm (e : Fin D.m × Fin D.m)
    (he : e ∈ allEdges S.outsideFaces (fun f => directedEdges (positiveTriangle f))) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)+
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.2) (D.center e.1) = 0 := by
  obtain ⟨g,hg,heg⟩ := Finset.mem_biUnion.mp he
  obtain ⟨_,_,ha,hb,_,_⟩ := directed_edge_owners D.normalizedCover g heg
  obtain ⟨w,hw⟩ := S.outside_halfPlane g (Finset.mem_filter.mp hg).2
  have hh := DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane (hw _ ha) (hw _ hb)
  linarith

theorem outside_boundary_turn_zero :
    (∑ e ∈ boundaryEdges S.outsideFaces (fun f => directedEdges (positiveTriangle f)),
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)) = 0 := by
  apply boundary_sum_zero
  · intro f hf g hg e hef heg
    exact directed_edge_unique D.normalizedCover f g e hef heg
  · exact S.outside_edge_turn_antisymm
  · exact S.outside_face_turn_zero

theorem neighbor_interior {a : Fin D.m} (ha : VoronoiAdjacent D.center S.site a) :
    a ∈ interiorSites D.center :=
  deep_neighbor_interior S.interior S.not_shell ha

theorem starBoundary_nonroot {e : Fin D.m × Fin D.m} (he : e ∈ S.starBoundary) :
    e.1 ≠ S.site ∧ e.2 ≠ S.site := by
  obtain ⟨heF,heR⟩ := Finset.mem_filter.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp heF
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover f hef
  have hi := mem_interiorSites.mp S.interior
  have remove (hroot : S.site = e.1 ∨ S.site = e.2) : False := by
    have hin : e.1 ∉ unitBoundaryCells D.center ∨ e.2 ∉ unitBoundaryCells D.center := by
      rcases hroot with h | h
      · exact Or.inl (h ▸ hi)
      · exact Or.inr (h ▸ hi)
    obtain ⟨g,hgf,hga,hgb⟩ : ∃ g : D.Face, g ≠ f ∧ e.1 ∈ g.val ∧ e.2 ∈ g.val := by
      rcases hin with hin | hin
      · exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover hin f ha hb hab
      · obtain ⟨g,hgf,hgb,hga⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover hin f hb ha hab.symm
        exact ⟨g,hgf,hga,hgb⟩
    have hgr : S.site ∈ g.val := by rcases hroot with h | h <;> rwa [h]
    have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
      (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
      ⟨hab,by simpa only [positiveTriangle_vertices] using hga,
        by simpa only [positiveTriangle_vertices] using hgb⟩
    rcases hor with hg | hg
    · exact hgf (directed_edge_unique D.normalizedCover g f e hg hef)
    · exact heR (Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgr⟩,hg⟩)
  exact ⟨fun h => remove (Or.inl h.symm),fun h => remove (Or.inr h.symm)⟩

theorem starBoundary_reverse_outside {e : Fin D.m × Fin D.m} (he : e ∈ S.starBoundary) :
    e.swap ∈ allEdges S.outsideFaces (fun f => directedEdges (positiveTriangle f)) := by
  obtain ⟨heF,heR⟩ := Finset.mem_filter.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp heF
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover f hef
  have hroot := (Finset.mem_filter.mp hf).2
  have hadj : VoronoiAdjacent D.center S.site e.1 :=
    ⟨(S.starBoundary_nonroot he).1.symm,f.witness,
      f.witness_mem D.prepared.general_position.no_three _ hroot,
      f.witness_mem D.prepared.general_position.no_three _ ha⟩
  obtain ⟨g,hgf,hga,hgb⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover
    (mem_interiorSites.mp (S.neighbor_interior hadj)) f ha hb hab
  have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
    (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
    ⟨hab,by simpa only [positiveTriangle_vertices] using hga,
      by simpa only [positiveTriangle_vertices] using hgb⟩
  have hrev := hor.resolve_left (fun h => hgf (directed_edge_unique D.normalizedCover g f e h hef))
  have hnot : S.site ∉ g.val := by
    intro hg
    exact heR (Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,hrev⟩)
  exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnot⟩,hrev⟩

theorem starBoundary_turn_one :
    (∑ e ∈ S.starBoundary, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)) = 1 := by
  let E : D.Face → Finset (Fin D.m × Fin D.m) := fun f => directedEdges (positiveTriangle f)
  let v : Fin D.m × Fin D.m → ℝ := fun e => DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)
  have hdis : Disjoint (allEdges S.starFaces E) (allEdges S.outsideFaces E) := by
    apply Finset.disjoint_left.mpr
    intro e he hg
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
    obtain ⟨g,hg,heg⟩ := Finset.mem_biUnion.mp hg
    have heq := directed_edge_unique D.normalizedCover f g e hef heg
    subst g
    exact (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hf).2
  have hp : S.starFaces ∪ S.outsideFaces = Finset.univ := by
    ext f
    simp only [starFaces,outsideFaces,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    exact iff_true_intro (Classical.em _)
  have hpart := boundary_partition S.starFaces S.outsideFaces E hdis
    (fun e he => S.starBoundary_reverse_outside he)
  rw [hp,DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hpart
  have hz := S.outside_boundary_turn_zero
  change (∑ e ∈ boundaryEdges S.outsideFaces E, v e) = 0 at hz
  have hrev : (∑ e ∈ S.starBoundary.image Prod.swap,v e) = -(∑ e ∈ S.starBoundary,v e) := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e he
      have hh := S.outside_edge_turn_antisymm e.swap (S.starBoundary_reverse_outside he)
      change v e.swap+v e=0 at hh
      linarith
    · exact fun _ _ _ _ he => Prod.swap_injective he
  change (∑ e ∈ (boundaryEdges S.starFaces E).image Prod.swap, v e) =
    -(∑ e ∈ boundaryEdges S.starFaces E, v e) at hrev
  have ho := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ e ∈ DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary,v e)=1 at ho
  change boundaryEdges S.outsideFaces E = _ ∧ _ at hpart
  rw [hpart.1,Finset.sum_union hpart.2,ho,hrev] at hz
  change (∑ e ∈ boundaryEdges S.starFaces E,v e)=1
  linarith

end OriginStar
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
