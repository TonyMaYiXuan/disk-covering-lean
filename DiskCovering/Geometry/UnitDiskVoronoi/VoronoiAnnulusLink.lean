module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink

@[expose] public section

/-!
The actual exterior star of a shell vertex.  Removing the central-block
faces leaves one path, from the previous shell vertex to the next shell
vertex.  The path and its complete original face list are constructed
from the real Voronoi links.  This also keeps possible interior branches
outside the block; no assertion that the block contains every interior
site is needed for this local result.

The proof does not assume that the complement of a path in a circle is
connected.  Exact original edge incidences give two odd endpoints.  Parity
joins them; every remaining central edge can then be collapsed to that
joined pair while transporting paths in the full, already constructed,
interior link.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.Geometry.Basic (length)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open CentralPatch.CentralRootBlock CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount CentralPatch.CentralPatchBoundary
open CentralPatch.CentralPatchIncidence FiniteComplex.FiniteLinkEuler
open scoped Classical
noncomputable section

abbrev Face {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :=
  {f : VoronoiFace c // ¬ f.val ⊆ Q}

def Adjacent {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n))
    (a b : Fin n) : Prop :=
  a ≠ b ∧ ∃ f : VoronoiFace c, ¬ f.val ⊆ Q ∧ a ∈ f.val ∧ b ∈ f.val

def graph {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj := Adjacent c Q
  symm := ⟨by
    rintro a b ⟨hab, f, hf, ha, hb⟩
    exact ⟨hab.symm, f, hf, hb, ha⟩⟩
  loopless := ⟨by intro a ha; exact ha.1 rfl⟩

theorem adjacent_original {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {a b : Fin n}
    (hab : Adjacent c Q a b) : VoronoiAdjacent c a b := by
  obtain ⟨hne, f, _, haf, hbf⟩ := hab
  exact ⟨hne, f.witness, f.witness_mem h.no_three_collinear _ haf,
    f.witness_mem h.no_three_collinear _ hbf⟩

def triangle {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)} (f : Face c Q) :
    Triangle (Fin n) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.faceTriangle f.val

@[simp] theorem triangle_vertices {n : ℕ} {c : Fin n → Point}
    {Q : Finset (Fin n)} (f : Face c Q) : (triangle f).vertices = f.val.val :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.faceTriangle_vertices f.val

theorem triangle_valid {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) (f : Face c Q) :
    (triangle f).Valid (graph c Q) := by
  have ht := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.faceTriangle_valid h f.val
  exact ⟨⟨ht.1.1, f.val, f.property, f.val.labels_mem 0, f.val.labels_mem 1⟩,
    ⟨ht.2.1.1, f.val, f.property, f.val.labels_mem 1, f.val.labels_mem 2⟩,
    ⟨ht.2.2.1, f.val, f.property, f.val.labels_mem 2, f.val.labels_mem 0⟩⟩

theorem triangle_unique {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (f g : Face c Q) (he : (triangle f).vertices = (triangle g).vertices) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  simpa only [triangle_vertices] using he

abbrev Neighbor {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) (v : Fin n) :=
  {a : Fin n // Adjacent c Q v a}

def link {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) (v : Fin n) :
    SimpleGraph (Neighbor c Q v) :=
  activeLinkGraph (triangle (c := c) (Q := Q)) (graph c Q) v

theorem link_adj_iff {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    {v : Fin n} (a b : Neighbor c Q v) :
    (link c Q v).Adj a b ↔ a ≠ b ∧
      ∃ f : VoronoiFace c, ¬ f.val ⊆ Q ∧ v ∈ f.val ∧ a.val ∈ f.val ∧ b.val ∈ f.val := by
  change (a.val ≠ b.val ∧ a.val ≠ v ∧ b.val ≠ v ∧
    ∃ f : Face c Q, v ∈ (triangle f).vertices ∧ a.val ∈ (triangle f).vertices ∧
      b.val ∈ (triangle f).vertices) ↔ _
  simp only [triangle_vertices]
  constructor
  · rintro ⟨hab, _, _, f, hvf, haf, hbf⟩
    exact ⟨fun he => hab (congrArg Subtype.val he), f.val, f.property, hvf, haf, hbf⟩
  · rintro ⟨hab, f, hf, hvf, haf, hbf⟩
    exact ⟨fun he => hab (Subtype.ext he), a.property.1.symm, b.property.1.symm,
      ⟨f, hf⟩, hvf, haf, hbf⟩

def pairFaces {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) (v a : Fin n) :
    Finset (VoronoiFace c) :=
  Finset.univ.filter (fun f => ¬ f.val ⊆ Q ∧ v ∈ f.val ∧ a ∈ f.val)

theorem mem_pairFaces {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    {v a : Fin n} {f : VoronoiFace c} :
    f ∈ pairFaces c Q v a ↔ ¬ f.val ⊆ Q ∧ v ∈ f.val ∧ a ∈ f.val := by
  simp only [pairFaces, Finset.mem_filter, Finset.mem_univ, true_and]

theorem link_degree {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) (v : Fin n)
    (a : Neighbor c Q v) : (link c Q v).degree a = (pairFaces c Q v a.val).card := by
  have hdeg : (link c Q v).degree a =
      (triangleLinkGraph (triangle (c := c) (Q := Q)) v).degree a.val :=
    activeLinkGraph_degree _ _ (triangle_valid h Q) v a
  rw [hdeg, triangleLink_degree _ _ v a.val a.property.1
    (triangle_valid h Q) triangle_unique]
  let S : Finset (Face c Q) := Finset.univ.filter
    (fun f => v ∈ (triangle f).vertices ∧ a.val ∈ (triangle f).vertices)
  have he : S.image Subtype.val = pairFaces c Q v a.val := by
    ext f
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, triangle_vertices, mem_pairFaces]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.property, hg⟩
    · rintro ⟨hf, hvf, haf⟩
      exact ⟨⟨f, hf⟩, ⟨hvf, haf⟩, rfl⟩
  change S.card = _
  rw [← he, Finset.card_image_of_injective _ Subtype.val_injective]

theorem pair_card_add_inside {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) {v a : Fin n}
    (hv : v ∉ unitBoundaryCells c) (hva : VoronoiAdjacent c v a) :
    (pairFaces c Q v a).card + (CentralPatch.CentralPatchIncidence.pairFaces c Q v a).card = 2 := by
  let S : Finset (VoronoiFace c) :=
    Finset.univ.filter (fun f => v ∈ f.val ∧ a ∈ f.val)
  have he := Finset.card_filter_add_card_filter_not (s := S) (fun f => ¬ f.val ⊆ Q)
  have hfirst : S.filter (fun f => ¬ f.val ⊆ Q) = pairFaces c Q v a := by
    ext f
    simp [S, pairFaces, and_comm]
  have hsecond : S.filter (fun f => ¬¬ f.val ⊆ Q) =
      CentralPatch.CentralPatchIncidence.pairFaces c Q v a := by
    ext f
    simp [S, CentralPatch.CentralPatchIncidence.mem_pairFaces, and_comm]
  rw [hfirst, hsecond] at he
  exact he.trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card h hv hva)

def previous {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : Data c Q) (i : Fin D.size) : Fin D.size := (finRotate D.size).symm i

@[simp] theorem next_previous {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : Data c Q) (i : Fin D.size) : finRotate D.size (previous D i) = i :=
  (finRotate D.size).apply_symm_apply i

theorem cycle_edge_mem {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : Data c Q) (i : Fin D.size) :
    (D.vertex i, D.vertex (finRotate D.size i)) ∈ rim c Q := by
  rw [D.rim_complete]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem rim_neighbor_iff {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : Data c Q) (i : Fin D.size) (a : Fin n) :
    ((D.vertex i, a) ∈ rim c Q ∨ (a, D.vertex i) ∈ rim c Q) ↔
      a = D.vertex (previous D i) ∨ a = D.vertex (finRotate D.size i) := by
  rw [D.rim_pair_iff_cycle]
  constructor
  · rintro ⟨j, (⟨hij, haj⟩ | ⟨haj, hij⟩)⟩
    · have he := D.vertex.injective hij
      subst j
      exact Or.inr haj
    · have he := D.vertex.injective hij
      have hj : j = previous D i := by
        apply (finRotate D.size).injective
        rw [next_previous, ← he]
      exact Or.inl (haj.trans (congrArg D.vertex hj))
  · rintro (ha | ha)
    · exact ⟨previous D i, Or.inr ⟨ha, by rw [next_previous]⟩⟩
    · exact ⟨i, Or.inl ⟨rfl, ha⟩⟩

theorem previous_ne_next {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : Data c Q) (i : Fin D.size) :
    D.vertex (previous D i) ≠ D.vertex (finRotate D.size i) := by
  intro he
  have hp := cycle_edge_mem D (previous D i)
  rw [next_previous, he] at hp
  exact CentralPatch.CentralPatchBoundary.rim_no_reverse (cycle_edge_mem D i) hp

section Actual

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}
variable (h : NormalizedCover c r) (root : InteriorVertex c)
variable (hroot : root.val ∉ shellSites c)
variable (hdeep : deepSites c ⊆ originalBlock root)
variable (hcard : 3 ≤ (originalBlock root).card)
variable (D : Data c (originalBlock root)) (i : Fin D.size)

theorem vertex_internal : D.vertex i ∉ unitBoundaryCells c :=
  mem_interiorSites.mp (originalBlock_subset root (Finset.mem_inter.mp (D.vertex_mem i)).1)

include h hroot hdeep hcard in
theorem inside_pair_nonempty {a : Fin n} (ha : a ∈ originalBlock root)
    (hva : VoronoiAdjacent c (D.vertex i) a) :
    (CentralPatch.CentralPatchIncidence.pairFaces c (originalBlock root) (D.vertex i) a).Nonempty := by
  obtain ⟨f, hvf, haf, hfQ⟩ := CentralPatch.CentralPatchLink.original_edge_has_face
    h root hroot hdeep hcard (Finset.mem_inter.mp (D.vertex_mem i)).1 ha hva
  exact ⟨f, CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨hfQ, hvf, haf⟩⟩

include h hroot hdeep hcard in
/-- Only the two actual rim neighbours can occur in both the central
and exterior star of a fixed shell vertex. -/
theorem inner_exterior_neighbor {a : Fin n} (ha : a ∈ originalBlock root)
    (hva : Adjacent c (originalBlock root) (D.vertex i) a) :
    a = D.vertex (previous D i) ∨ a = D.vertex (finRotate D.size i) := by
  have hadj := adjacent_original h hva
  have hin := inside_pair_nonempty h root hroot hdeep hcard D i ha hadj
  have hp := CentralPatch.CentralPatchIncidence.pair_card h hva.1 hin
  have hsum := pair_card_add_inside h (originalBlock root) (vertex_internal root D i) hadj
  have hpositive : 0 < (pairFaces c (originalBlock root) (D.vertex i) a).card := by
    obtain ⟨_, f, hf, hvf, haf⟩ := hva
    exact Finset.card_pos.mpr ⟨f, mem_pairFaces.mpr ⟨hf, hvf, haf⟩⟩
  by_cases hrim : (D.vertex i, a) ∈ rim c (originalBlock root) ∨
      (a, D.vertex i) ∈ rim c (originalBlock root)
  · exact (rim_neighbor_iff D i a).mp hrim
  · rw [ite_eq_right hrim] at hp
    omega

def previousNeighbor : Neighbor c (originalBlock root) (D.vertex i) := by
  have hne := D.consecutive_ne h (previous D i)
  rw [next_previous] at hne
  refine ⟨D.vertex (previous D i), hne.symm, D.outsideFace (previous D i),
    D.outside_not_subset (originalBlock_subset root) _, ?_, ?_⟩
  · rw [D.outside_vertices, next_previous]
    simp
  · rw [D.outside_vertices]
    simp

def nextNeighbor : Neighbor c (originalBlock root) (D.vertex i) :=
  ⟨D.vertex (finRotate D.size i), D.consecutive_ne h i, D.outsideFace i,
    D.outside_not_subset (originalBlock_subset root) i,
    by rw [D.outside_vertices]; simp, by rw [D.outside_vertices]; simp⟩

theorem endpoints_ne : previousNeighbor h root D i ≠ nextNeighbor h root D i := by
  intro he
  exact previous_ne_next D i (congrArg Subtype.val he)

theorem degree_previous :
    (link c (originalBlock root) (D.vertex i)).degree (previousNeighbor h root D i) = 1 := by
  rw [link_degree h]
  have he := cycle_edge_mem D (previous D i)
  rw [next_previous] at he
  have hc := CentralPatch.CentralPatchIncidence.pair_card_one_of_rim h he
  rw [CentralPatch.CentralPatchIncidence.pairFaces_swap] at hc
  have hs := pair_card_add_inside h (originalBlock root) (vertex_internal root D i)
    (adjacent_original h (previousNeighbor h root D i).property)
  change (pairFaces c (originalBlock root) (D.vertex i)
    (D.vertex (previous D i))).card = 1
  change (pairFaces c (originalBlock root) (D.vertex i)
    (D.vertex (previous D i))).card +
    (CentralPatch.CentralPatchIncidence.pairFaces c (originalBlock root) (D.vertex i)
      (D.vertex (previous D i))).card = 2 at hs
  omega

theorem degree_next :
    (link c (originalBlock root) (D.vertex i)).degree (nextNeighbor h root D i) = 1 := by
  rw [link_degree h]
  have hc := CentralPatch.CentralPatchIncidence.pair_card_one_of_rim h (cycle_edge_mem D i)
  have hs := pair_card_add_inside h (originalBlock root) (vertex_internal root D i)
    (adjacent_original h (nextNeighbor h root D i).property)
  change (pairFaces c (originalBlock root) (D.vertex i)
    (D.vertex (finRotate D.size i))).card = 1
  change (pairFaces c (originalBlock root) (D.vertex i)
    (D.vertex (finRotate D.size i))).card +
    (CentralPatch.CentralPatchIncidence.pairFaces c (originalBlock root) (D.vertex i)
      (D.vertex (finRotate D.size i))).card = 2 at hs
  omega

include hroot hdeep hcard in
theorem degree_other (a : Neighbor c (originalBlock root) (D.vertex i))
    (ha : a ≠ previousNeighbor h root D i) (hb : a ≠ nextNeighbor h root D i) :
    (link c (originalBlock root) (D.vertex i)).degree a = 2 := by
  rw [link_degree h]
  have haQ : a.val ∉ originalBlock root := by
    intro haQ
    rcases inner_exterior_neighbor h root hroot hdeep hcard D i haQ a.property with he | he
    · exact ha (Subtype.ext he)
    · exact hb (Subtype.ext he)
  have hz : CentralPatch.CentralPatchIncidence.pairFaces c (originalBlock root) (D.vertex i) a.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hh := CentralPatch.CentralPatchIncidence.mem_pairFaces.mp hf
    exact haQ (hh.1 hh.2.2)
  have hs := pair_card_add_inside h (originalBlock root) (vertex_internal root D i)
    (adjacent_original h a.property)
  simpa only [hz, Finset.card_empty, add_zero] using hs

include h hroot hdeep hcard in
theorem link_connected : (link c (originalBlock root) (D.vertex i)).Connected := by
  let a := previousNeighbor h root D i
  let b := nextNeighbor h root D i
  let G := link c (originalBlock root) (D.vertex i)
  have hab : G.Reachable a b := by
    apply FiniteComplex.FiniteLinkGraph.reachable_of_only_two_odd G a b
      (by rw [degree_previous h root D i]; decide)
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr hxb
    have hd := degree_other h root hroot hdeep hcard D i x hxa hxb
    change Odd ((link c (originalBlock root) (D.vertex i)).degree x) at hx
    rw [hd] at hx
    norm_num at hx
  let collapse : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c (D.vertex i) → Neighbor c (originalBlock root) (D.vertex i) :=
    fun x => if hx : Adjacent c (originalBlock root) (D.vertex i) x.val then ⟨x.val, hx⟩ else a
  have copy (x : Neighbor c (originalBlock root) (D.vertex i)) :
      collapse ⟨x.val, adjacent_original h x.property⟩ = x := by
    simp only [collapse, dite_eq_left x.property]
  have central_copy (x : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c (D.vertex i))
      (hxQ : x.val ∈ originalBlock root) : collapse x = a ∨ collapse x = b := by
    by_cases hx : Adjacent c (originalBlock root) (D.vertex i) x.val
    · rcases inner_exterior_neighbor h root hroot hdeep hcard D i hxQ hx with he | he
      · exact Or.inl (by apply Subtype.ext; simp only [collapse, dite_eq_left hx]; exact he)
      · exact Or.inr (by apply Subtype.ext; simp only [collapse, dite_eq_left hx]; exact he)
    · exact Or.inl (by simp only [collapse, dite_eq_right hx])
  have endpoint_reach {x y : Neighbor c (originalBlock root) (D.vertex i)}
      (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) : G.Reachable x y := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact hab
    · exact hab.symm
    · exact SimpleGraph.Reachable.rfl
  have step {x y : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c (D.vertex i)}
      (hxy : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink c (D.vertex i)).Adj x y) :
      G.Reachable (collapse x) (collapse y) := by
    obtain ⟨hne, f, hvf, hxf, hyf⟩ := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_adj_iff x y).mp hxy
    by_cases hfQ : f.val ⊆ originalBlock root
    · exact endpoint_reach (central_copy x (hfQ hxf)) (central_copy y (hfQ hyf))
    · have hx : Adjacent c (originalBlock root) (D.vertex i) x.val :=
        ⟨x.property.1, f, hfQ, hvf, hxf⟩
      have hy : Adjacent c (originalBlock root) (D.vertex i) y.val :=
        ⟨y.property.1, f, hfQ, hvf, hyf⟩
      have hedge : G.Adj (collapse x) (collapse y) := by
        apply (link_adj_iff _ _).mpr
        simp only [collapse, dite_eq_left hx, dite_eq_left hy]
        exact ⟨fun he => hne (Subtype.ext (congrArg (Subtype.val : Neighbor c (originalBlock root) (D.vertex i) → Fin n) he)),
          f, hfQ, hvf, hxf, hyf⟩
      exact hedge.reachable
  have transport {x y : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c (D.vertex i)}
      (p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink c (D.vertex i)).Walk x y) :
      G.Reachable (collapse x) (collapse y) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons hp p ih => exact (step hp).trans ih
  let : Nonempty (Neighbor c (originalBlock root) (D.vertex i)) := ⟨a⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨p⟩ := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_connected h
    (vertex_internal root D i)).preconnected
    ⟨x.val, adjacent_original h x.property⟩ ⟨y.val, adjacent_original h y.property⟩
  simpa only [copy] using transport p

include hroot hdeep hcard in
/-- The exterior link is a complete ordered path of original labels, and
its consecutive pairs enumerate precisely all exterior faces incident to
the selected original shell site.  All connectedness is proved above. -/
theorem exists_ordered_external_link :
    ∃ xs : List (Neighbor c (originalBlock root) (D.vertex i)),
      xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head? = some (previousNeighbor h root D i) ∧
      xs.getLast? = some (nextNeighbor h root D i) ∧ (∀ x, x ∈ xs) ∧
      (∀ x y, (link c (originalBlock root) (D.vertex i)).Adj x y ↔
        s(x,y) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : VoronoiFace c =>
        ¬ f.val ⊆ originalBlock root ∧ D.vertex i ∈ f.val)).image Subtype.val =
        ((xs.zip xs.tail).map
          (fun ab => ({D.vertex i,ab.1.val,ab.2.val} : Finset (Fin n)))).toFinset := by
  obtain ⟨xs, hn, hl, hh, ht, hf, he⟩ :=
    FiniteComplex.FiniteLinkOrder.exists_ordered_path_of_endpoint_degrees
      (link c (originalBlock root) (D.vertex i))
      (previousNeighbor h root D i) (nextNeighbor h root D i)
      (endpoints_ne h root D i) (link_connected h root hroot hdeep hcard D i)
      (degree_previous h root D i) (degree_next h root D i)
      (degree_other h root hroot hdeep hcard D i)
  refine ⟨xs, hn, hl, hh, ht, hf, he, ?_⟩
  have hfaces := incident_faces_eq_link_pairs
    (triangle (c := c) (Q := originalBlock root)) (graph c (originalBlock root))
    (D.vertex i) (triangle_valid h (originalBlock root)) (xs.zip xs.tail) he
  have heq :
      (Finset.univ.filter (fun f : Face c (originalBlock root) =>
        D.vertex i ∈ (triangle f).vertices)).image (fun f => (triangle f).vertices) =
      (Finset.univ.filter (fun f : VoronoiFace c =>
        ¬ f.val ⊆ originalBlock root ∧ D.vertex i ∈ f.val)).image Subtype.val := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, triangle_vertices]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f.val, ⟨f.property, hf⟩, rfl⟩
    · rintro ⟨f, ⟨hfQ, hf⟩, rfl⟩
      exact ⟨⟨f, hfQ⟩, hf, rfl⟩
  rw [← heq]
  exact hfaces

end Actual


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
