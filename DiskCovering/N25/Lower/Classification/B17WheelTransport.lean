module

public import DiskCovering.N25.Lower.Classification.B17CoreGeometry
public import DiskCovering.N25.Lower.Classification.BoundarySupport
public import DiskCovering.N25.Lower.Classification.CentralWinding
public import DiskCovering.N25.Lower.Classification.CapacityGeometry

@[expose] public section

/-!
The true seven-spoke B17 role.  Its seven central rim faces are exactly
the original incident faces of the deep hub.  This constructs the supported
star used by the existing seven-wheel capacity theorem and transports its
signed turn from the actual central boundary.
-/

namespace DiskCovering.N25.Lower.Classification.B17WheelTransport
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.N25.Lower.Classification.B17CoreCatalog DiskCovering.N25.Lower.Classification.CapacityGeometry
open scoped Classical BigOperators
noncomputable section

theorem hub_ne_vertex {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (i : Fin D.size) : C.originSite.val ≠ D.vertex i := by
  intro he
  have hs := (Finset.mem_inter.mp (D.vertex_mem i)).2
  rw [← he] at hs
  exact (Finset.mem_sdiff.mp C.originSite_deep).2 hs

theorem edge_mem_rim {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (i : Fin D.size) :
    (D.vertex i, D.vertex (finRotate D.size i)) ∈ rim C.center C.centralBlock := by
  rw [D.rim_complete]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- The geometric inputs needed to transport a seven-face wheel, independent
of the number of boundary sites. -/
structure WheelConditions {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) : Prop where
  size_seven : D.size = 7
  origin_neighbors_shell : ∀ {j},
    VoronoiAdjacent C.center C.originSite.val j → j ∈ C.centralShell

theorem b17_conditions {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (hB : C.boundary.count = 17) :
    WheelConditions C D where
  size_seven := DiskCovering.N25.Lower.Classification.B17CoreActual.boundary_size C D hB
  origin_neighbors_shell := DiskCovering.N25.Lower.Classification.B17CoreActual.origin_neighbors_shell C hB

theorem inside_vertices {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (_W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i))
    (i : Fin D.size) :
    (D.insideFace i).val = {C.originSite.val, D.vertex i, D.vertex (finRotate D.size i)} := by
  obtain ⟨_, _, hleft, hright, hne, _⟩ := directed_edge_owners C.normalizedCover
    (D.insideFace i) (D.inside_edge i)
  have hLR : VoronoiAdjacent C.center (D.vertex i) (D.vertex (finRotate D.size i)) :=
    (rim_endpoints C.normalizedCover (edge_mem_rim C D i)).2.2
  have hRH : VoronoiAdjacent C.center (D.vertex (finRotate D.size i)) C.originSite.val :=
    SimpleGraph.Adj.symm (G := siteGraph C.center) (hHub (finRotate D.size i))
  let g : VoronoiFace C.center :=
    ⟨{C.originSite.val, D.vertex i, D.vertex (finRotate D.size i)},
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover
        C.private_points (hHub i) hLR hRH⟩
  have hg : g ∈ pairFaces C.center C.centralBlock (D.vertex i) (D.vertex (finRotate D.size i)) := by
    apply mem_pairFaces.mpr
    refine ⟨?_, by simp [g], by simp [g]⟩
    change {C.originSite.val, D.vertex i, D.vertex (finRotate D.size i)} ⊆ C.centralBlock
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact C.central_origin_mem
    · exact (Finset.mem_inter.mp (D.vertex_mem i)).1
    · exact (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size i))).1
  have hf : D.insideFace i ∈ pairFaces C.center C.centralBlock
      (D.vertex i) (D.vertex (finRotate D.size i)) :=
    mem_pairFaces.mpr ⟨D.inside_subset i, hleft, hright⟩
  have hc := pair_card_one_of_rim C.normalizedCover (edge_mem_rim C D i)
  have hle : (pairFaces C.center C.centralBlock (D.vertex i)
      (D.vertex (finRotate D.size i))).card ≤ 1 := by omega
  have hgf : g = D.insideFace i := Finset.card_le_one.mp hle g hg (D.insideFace i) hf
  exact congrArg Subtype.val hgf.symm

def wheelFace {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i))
    (i : Fin D.size) : StarFace C C.originSite.val :=
  ⟨D.insideFace i, by rw [inside_vertices C D W hHub]; simp⟩

theorem wheelFace_vertices {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i))
    (i : Fin D.size) :
    (wheelFace C D W hHub i).val.val =
      {C.originSite.val, D.vertex i, D.vertex (finRotate D.size i)} :=
  inside_vertices C D W hHub i

theorem wheelFace_injective {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i)) :
    Function.Injective (wheelFace C D W hHub) := by
  intro i j hij
  have hh := congrArg (fun f : StarFace C C.originSite.val => f.val.val) hij
  rw [wheelFace_vertices, wheelFace_vertices] at hh
  have hp := congrArg (fun S : Finset (Fin C.m) => S.erase C.originSite.val) hh
  have hni : C.originSite.val ∉ ({D.vertex i, D.vertex (finRotate D.size i)} : Finset _) := by
    intro hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hub_ne_vertex C D i hm
    · exact hub_ne_vertex C D (finRotate D.size i) hm
  have hnj : C.originSite.val ∉ ({D.vertex j, D.vertex (finRotate D.size j)} : Finset _) := by
    intro hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hub_ne_vertex C D j hm
    · exact hub_ne_vertex C D (finRotate D.size j) hm
  rw [Finset.erase_insert hni, Finset.erase_insert hnj] at hp
  have hedge : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent
      (rim_endpoints C.normalizedCover (edge_mem_rim C D i)).2.2 =
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent
      (rim_endpoints C.normalizedCover (edge_mem_rim C D j)).2.2 := by
    apply Subtype.ext
    exact hp
  exact D.vertex.injective (rim_order_of_edge_eq C.normalizedCover
    (edge_mem_rim C D i) (edge_mem_rim C D j) hedge).1

theorem wheelFace_surjective {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i)) :
    Function.Surjective (wheelFace C D W hHub) := by
  intro f
  let a := other f 0
  have hHa : VoronoiAdjacent C.center C.originSite.val a :=
    ⟨(other_ne f 0).symm, f.val.witness,
      f.val.witness_mem C.normalizedCover.no_three_collinear _ f.property,
      f.val.witness_mem C.normalizedCover.no_three_collinear _ (other_mem f 0)⟩
  have ha := W.origin_neighbors_shell hHa
  have haimage : a ∈ Finset.univ.image D.vertex := by
    rw [D.vertex_image]
    exact ha
  obtain ⟨i, _, hia⟩ := Finset.mem_image.mp haimage
  let j := (finRotate D.size).symm i
  have hnext : finRotate D.size j = i := (finRotate D.size).apply_symm_apply i
  have hij : i ≠ j := by
    intro he
    exact DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne C.normalizedCover D j
      (congrArg D.vertex (he.symm.trans hnext.symm))
  let fi := wheelFace C D W hHub i
  let fj := wheelFace C D W hHub j
  let T : Finset (VoronoiFace C.center) := Finset.univ.filter
    (fun g => C.originSite.val ∈ g.val ∧ a ∈ g.val)
  have hfi : fi.val ∈ T := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fi.property, ?_⟩
    rw [show fi.val.val = _ from wheelFace_vertices C D W hHub i]
    simp [hia]
  have hfj : fj.val ∈ T := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fj.property, ?_⟩
    rw [show fj.val.val = _ from wheelFace_vertices C D W hHub j]
    simp [hnext, hia]
  have hfg : fi.val ≠ fj.val := by
    intro he
    exact hij (wheelFace_injective C D W hHub (Subtype.ext he))
  have hTcard : T.card = 2 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
    C.normalizedCover (mem_interiorSites.mp C.originSite.property) hHa
  have hT : T = {fi.val, fj.val} := by
    have hsub : ({fi.val, fj.val} : Finset _) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hfi
      · exact hfj
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    simpa [hfg] using hTcard.le
  have hf : f.val ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, f.property, other_mem f 0⟩
  rw [hT] at hf
  rcases Finset.mem_insert.mp hf with he | he
  · exact ⟨i, Subtype.ext he.symm⟩
  · exact ⟨j, Subtype.ext (Finset.mem_singleton.mp he).symm⟩

def wheelEquiv {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i)) :
    Fin D.size ≃ StarFace C C.originSite.val :=
  Equiv.ofBijective (wheelFace C D W hHub)
    ⟨wheelFace_injective C D W hHub, wheelFace_surjective C D W hHub⟩

theorem wheel_other_outside {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i))
    (i : Fin D.size) (t : Fin 2) :
    other (wheelFace C D W hHub i) t ∈ (D.outsideFace i).val := by
  have hm := other_mem (wheelFace C D W hHub i) t
  rw [wheelFace_vertices] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hh := hm.resolve_left (other_ne (wheelFace C D W hHub i) t)
  rw [D.outside_vertices]
  rcases hh with hh | hh <;> simp [hh]

def supportedStar {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i)) :
    SupportedStar C C.originSite.val where
  support f := ⟨D.support ((wheelEquiv C D W hHub).symm f), D.support_outer _⟩
  outside f := D.outsideFace ((wheelEquiv C D W hHub).symm f)
  support_mem f := by rw [D.outside_vertices]; simp
  left_mem f := by
    have hh := wheel_other_outside C D W hHub ((wheelEquiv C D W hHub).symm f) 0
    have he := (wheelEquiv C D W hHub).apply_symm_apply f
    change wheelFace C D W hHub ((wheelEquiv C D W hHub).symm f) = f at he
    simpa only [he] using hh
  right_mem f := by
    have hh := wheel_other_outside C D W hHub ((wheelEquiv C D W hHub).symm f) 1
    have he := (wheelEquiv C D W hHub).apply_symm_apply f
    change wheelFace C D W hHub ((wheelEquiv C D W hHub).symm f) = f at he
    simpa only [he] using hh
  support_injective := by
    intro f g hfg
    apply (wheelEquiv C D W hHub).symm.injective
    apply C.central_support_injective_of_seven D (W.size_seven)
    exact congrArg Subtype.val hfg

theorem wheel_face_turn {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i))
    (i : Fin D.size) :
    starTurn C C.originSite.val (wheelFace C D W hHub i) =
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (D.vertex i)) (C.center (D.vertex (finRotate D.size i))) := by
  let f := wheelFace C D W hHub i
  obtain ⟨d, hd, _, _, _, hrd, hld, hpos⟩ := directed_edge_owners C.normalizedCover
    (D.insideFace i) (D.inside_edge i)
  have hdH : d = C.originSite.val := by
    rw [inside_vertices C D W hHub i] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hh | hh | hh
    · exact hh
    · exact False.elim (hld hh.symm)
    · exact False.elim (hrd hh.symm)
  have hp : 0 < orient (C.center C.originSite.val) (C.center (D.vertex i))
      (C.center (D.vertex (finRotate D.size i))) := by
    rw [← orient_rotate]
    simpa only [hdH] using hpos
  have oth (t : Fin 2) : other f t = D.vertex i ∨ other f t = D.vertex (finRotate D.size i) := by
    have hm := other_mem f t
    rw [show f.val.val = _ from wheelFace_vertices C D W hHub i] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left (other_ne f t)
  obtain h0 | h0 := oth 0
  · obtain h1 | h1 := oth 1
    · exact False.elim (other_distinct f (h0.trans h1.symm))
    · have hcross : 0 ≤ cross (ray₀ f) (ray₁ f) := by
        simpa only [ray₀, ray₁, h0, h1, orient] using hp.le
      change starTurn C C.originSite.val f = _
      rw [starTurn, ite_eq_left hcross, h0, h1]
  · obtain h1 | h1 := oth 1
    · have hcross : ¬ 0 ≤ cross (ray₀ f) (ray₁ f) := by
        have he : cross (ray₀ f) (ray₁ f) =
            -orient (C.center C.originSite.val) (C.center (D.vertex i))
              (C.center (D.vertex (finRotate D.size i))) := by
          change orient (C.center C.originSite.val) (C.center (other f 0))
            (C.center (other f 1)) = _
          rw [h0, h1, orient_swap]
        rw [he]
        linarith
      change starTurn C C.originSite.val f = _
      rw [starTurn, ite_eq_right hcross, h0, h1]
    · exact False.elim (other_distinct f (h0.trans h1.symm))

theorem exclude_full_hub {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (W : WheelConditions C D)
    (hHub : ∀ i, VoronoiAdjacent C.center C.originSite.val (D.vertex i)) : False := by
  let E := wheelEquiv C D W hHub
  have hcard : Fintype.card (StarFace C C.originSite.val) = 7 := by
    calc
      _ = Fintype.card (Fin D.size) := (Fintype.card_congr E).symm
      _ = D.size := Fintype.card_fin _
      _ = 7 := W.size_seven
  have hturn : (∑ f : StarFace C C.originSite.val, starTurn C C.originSite.val f) = 1 := by
    have he := Equiv.sum_comp E (starTurn C C.originSite.val)
    change (∑ i : Fin D.size, starTurn C C.originSite.val (wheelFace C D W hHub i)) = _ at he
    simp_rw [wheel_face_turn C D W hHub] at he
    exact he.symm.trans (C.central_boundary_turn_one D)
  exact (supportedStar C D W hHub).exclude_seven hcard hturn

theorem exclude_role {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (hB : C.boundary.count = 17)
    (hrole : SameRole 2 (pullChords (DiskCovering.N25.Lower.Classification.B17CoreActual.graph C D hB))
      (pullNeighbors (DiskCovering.N25.Lower.Classification.B17CoreActual.graph C D hB))) : False := by
  obtain ⟨shift, reverse, _, hN⟩ := hrole
  have hEars : roleEars 2 = ∅ := by decide +kernel
  have hall (v : Shell) : DiskCovering.N25.Lower.Classification.B17CoreActual.graph C D hB 7 (shellVertex v) := by
    have hv : v ∈ pullNeighbors (DiskCovering.N25.Lower.Classification.B17CoreActual.graph C D hB) := by
      rw [hN]
      obtain ⟨w, hw⟩ := (turnVertex_bijective shift reverse).2 v
      exact Finset.mem_image.mpr ⟨w, by simp [roleNeighbors,hEars], hw⟩
    exact (Finset.mem_filter.mp hv).2
  apply exclude_full_hub C D (b17_conditions C D hB)
  intro i
  have hi := hall (Fin.cast (DiskCovering.N25.Lower.Classification.B17CoreActual.boundary_size C D hB) i)
  simpa only [DiskCovering.N25.Lower.Classification.B17CoreActual.graph, DiskCovering.N25.Lower.Classification.B17CoreActual.label_hub,
    DiskCovering.N25.Lower.Classification.B17CoreActual.label_shell, DiskCovering.N25.Lower.Classification.B17CoreActual.shellLabel_cast] using hi


end
end DiskCovering.N25.Lower.Classification.B17WheelTransport
