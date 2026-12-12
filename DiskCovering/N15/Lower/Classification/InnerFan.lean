module

public import DiskCovering.N15.Lower.Classification.DirectedBoundary
public import DiskCovering.N15.Lower.Classification.InnerFanFinite

@[expose] public section

/-!
Complete all-inner face family on a supplied actual Hamiltonian ring.
The input is a cycle of real reduced Voronoi-boundary edges using every
inner site exactly once.  Neither `RingInput` nor a proposed face table is
an input.  The finite triangle states below are derived from every actual
III face, retaining its actual positive orientation.
-/
namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (length)
open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteTriangleFan
noncomputable section

namespace ActualBoundaryData
open Geometry.Basic (length)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- The Hamiltonian conclusion required from the supported-cycle/capacity
argument.  It retains all actual inner sites and each real reduced edge. -/
structure HamiltonianInnerRing (k : ℕ) where
  vertex : Fin k → Fin D.prepared.m
  vertex_injective : Function.Injective vertex
  inner_iff : ∀ v, D.IsInner v ↔ ∃ i, vertex i = v
  edge_mem : ∀ i,
    (vertex i, vertex (finRotate k i)) ∈ D.reducedInnerEdges

abbrev InnerFace := {f : D.ActualFace // D.IsInnerFace f}

def innerFaceSites : Finset (Finset (Fin D.prepared.m)) :=
  D.innerFaces.image (fun f => f.val)

namespace HamiltonianInnerRing
variable {D} {k : ℕ} (R : D.HamiltonianInnerRing k)

/-- This equivalence is constructed from the actual Hamiltonian range.
It is not an independent relabeling of an imagined inner polygon. -/
def siteEquiv : Fin k ≃ {v : Fin D.prepared.m // D.IsInner v} :=
  Equiv.ofBijective
    (fun i => ⟨R.vertex i, (R.inner_iff _).2 ⟨i, rfl⟩⟩)
    ⟨by
      intro i j hij
      exact R.vertex_injective (congrArg Subtype.val hij), by
      rintro ⟨v, hv⟩
      obtain ⟨i, hi⟩ := (R.inner_iff v).1 hv
      exact ⟨i, Subtype.ext hi⟩⟩

def unlabel (v : Fin D.prepared.m) (hv : D.IsInner v) : Fin k :=
  R.siteEquiv.symm ⟨v, hv⟩

@[simp] theorem vertex_unlabel (v : Fin D.prepared.m) (hv : D.IsInner v) :
    R.vertex (R.unlabel v hv) = v :=
  congrArg Subtype.val (R.siteEquiv.apply_symm_apply ⟨v, hv⟩)

@[simp] theorem unlabel_vertex (i : Fin k) (hi : D.IsInner (R.vertex i)) :
    R.unlabel (R.vertex i) hi = i := by
  apply R.vertex_injective
  exact R.vertex_unlabel _ _

theorem vertex_inner (i : Fin k) : D.IsInner (R.vertex i) :=
  (R.inner_iff _).2 ⟨i, rfl⟩

/-- The positive order is the actual Voronoi face order. -/
def faceTriangle (f : D.InnerFace) : Triangle k :=
  (R.unlabel (f.val.labels 0)
      (f.property _ (Geometry.UnitDiskVoronoi.VoronoiFace.positive_labels f.val).2.2.2.1),
   R.unlabel (Geometry.UnitDiskVoronoi.VoronoiFace.positiveSecond f.val)
      (f.property _ (Geometry.UnitDiskVoronoi.VoronoiFace.positive_labels f.val).2.2.2.2.1),
   R.unlabel (Geometry.UnitDiskVoronoi.VoronoiFace.positiveThird f.val)
      (f.property _ (Geometry.UnitDiskVoronoi.VoronoiFace.positive_labels f.val).2.2.2.2.2))

def triangleEdges (t : Triangle k) : Finset (Fin k × Fin k) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)}

def pairMap (e : Fin k × Fin k) : Fin D.prepared.m × Fin D.prepared.m :=
  (R.vertex e.1, R.vertex e.2)

theorem pairMap_injective : Function.Injective R.pairMap := by
  intro a b hab
  apply Prod.ext
  · exact R.vertex_injective (congrArg Prod.fst hab)
  · exact R.vertex_injective (congrArg Prod.snd hab)

theorem image_vertex_injective :
    Function.Injective (fun s : Finset (Fin k) => s.image R.vertex) := by
  intro s t h
  change s.image R.vertex = t.image R.vertex at h
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have hm : R.vertex i ∈ t.image R.vertex := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hm
    simpa only [R.vertex_injective hji] using hj
  · intro hi
    have hm : R.vertex i ∈ s.image R.vertex := by
      rw [h]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hm
    simpa only [R.vertex_injective hji] using hj

/-- No inner face is omitted: the triangle's image is the entire original
three-owner face, not merely a selected pair or a selected subfamily. -/
theorem faceTriangle_image (f : D.InnerFace) :
    (vertices (R.faceTriangle f)).image R.vertex = f.val.val := by
  have hd := Geometry.UnitDiskVoronoi.VoronoiFace.positive_labels f.val
  have hf := Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f.val hd.1 hd.2.2.1 hd.2.1
    hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  rw [hf]
  simp [faceTriangle, vertices]

theorem faceTriangle_card (f : D.InnerFace) :
    (vertices (R.faceTriangle f)).card = 3 := by
  have h := congrArg Finset.card (R.faceTriangle_image f)
  rw [Finset.card_image_of_injective _ R.vertex_injective] at h
  exact h.trans (Geometry.UnitDiskVoronoi.VoronoiFace.card f.val)

theorem faceTriangle_edges_image (f : D.InnerFace) :
    (triangleEdges (R.faceTriangle f)).image R.pairMap =
      Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f.val := by
  simp [triangleEdges, faceTriangle, pairMap, Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges]

theorem faceTriangle_edges (f : D.InnerFace) (u v : Fin k) :
    (u, v) ∈ triangleEdges (R.faceTriangle f) ↔
      (R.vertex u, R.vertex v) ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f.val := by
  rw [← R.faceTriangle_edges_image f]
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨(u, v), h, rfl⟩
  · intro h
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
    have h : e = (u, v) := R.pairMap_injective heq
    simpa only [h] using he

/-- The nonzero states will inherit genuine directed-edge uniqueness. -/
theorem faceTriangle_positive_unique (f g : D.InnerFace) (u v : Fin k)
    (hf : (u, v) ∈ triangleEdges (R.faceTriangle f))
    (hg : (u, v) ∈ triangleEdges (R.faceTriangle g)) : f = g := by
  apply Subtype.ext
  exact Geometry.UnitDiskVoronoi.positive_actual_edge_unique
    D.prepared.general_position.injective D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
    f.val g.val (R.vertex u, R.vertex v)
    ((R.faceTriangle_edges f u v).1 hf) ((R.faceTriangle_edges g u v).1 hg)

/-- Complete three-element slots, not a list proposed by a candidate. -/
def faceSlot {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (f : D.InnerFace) : Fin s :=
  Classical.choose (hs (vertices (R.faceTriangle f)) (R.faceTriangle_card f))

theorem faceSlot_spec {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (f : D.InnerFace) :
    vertices (ts (R.faceSlot ts hs f)) = vertices (R.faceTriangle f) :=
  (Classical.choose_spec (hs (vertices (R.faceTriangle f)) (R.faceTriangle_card f))).1

theorem faceSlot_injective {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f) :
    Function.Injective (R.faceSlot ts hs) := by
  intro f g hfg
  apply Subtype.ext
  apply Subtype.ext
  rw [← R.faceTriangle_image f, ← R.faceTriangle_image g,
    ← R.faceSlot_spec ts hs f, ← R.faceSlot_spec ts hs g, hfg]

/-- Actual present/absent state, with orientation chosen from the actual
positive face order.  Quantification is over *all* real III faces. -/
def state {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (j : Fin s) : Fin 3 := by
  classical
  exact if h : ∃ f : D.InnerFace, R.faceSlot ts hs f = j then
    let t := R.faceTriangle (Classical.choose h)
    if edgeSign (ts j) t.1 t.2.1 = 1 then 1 else 2
  else 0

theorem state_ne_zero_iff {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (j : Fin s) :
    R.state ts hs j ≠ 0 ↔ ∃ f : D.InnerFace, R.faceSlot ts hs f = j := by
  classical
  by_cases h : ∃ f : D.InnerFace, R.faceSlot ts hs f = j
  · simp only [state, dite_eq_left h]
    split_ifs <;> simp [h]
  · simp [state, h]

def coefficient {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (j : Fin s) (u v : Fin k) : ℤ :=
  orientation (R.state ts hs j) * edgeSign (ts j) u v

/-- The only finite orientation fact used by the geometric adapter.  It
is proved for the complete 4- and 5-vertex tables below, not postulated. -/
def OrientationTable {s : ℕ} (ts : Fin s → Triangle k) : Prop :=
  ∀ (j : Fin s) (t : Triangle k), (vertices t).card = 3 →
    vertices (ts j) = vertices t → ∀ u v,
      orientation (if edgeSign (ts j) t.1 t.2.1 = 1 then (1 : Fin 3) else 2) *
        edgeSign (ts j) u v = edgeSign t u v

private theorem edgeSign_one_iff (t : Triangle k) (u v : Fin k) :
    edgeSign t u v = 1 ↔ (u, v) ∈ triangleEdges t := by
  classical
  simp only [triangleEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  unfold edgeSign
  split_ifs <;> simp_all

theorem coefficient_of_present {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (ho : OrientationTable ts) (j : Fin s)
    (h : ∃ f : D.InnerFace, R.faceSlot ts hs f = j) (u v : Fin k) :
    R.coefficient ts hs j u v = edgeSign (R.faceTriangle (Classical.choose h)) u v := by
  have hslot := Classical.choose_spec h
  have hv : vertices (ts j) = vertices (R.faceTriangle (Classical.choose h)) := by
    exact (congrArg (fun l => vertices (ts l)) hslot).symm.trans
      (R.faceSlot_spec ts hs _)
  simpa only [coefficient, state, dite_eq_left h] using
    ho j (R.faceTriangle (Classical.choose h)) (R.faceTriangle_card _) hv u v

/-- A +1 coefficient is one actual positively directed face occurrence.
This is the semantic binding used for both multiplicities and cancellation. -/
theorem coefficient_one_iff {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (ho : OrientationTable ts) (j : Fin s) (u v : Fin k) :
    R.coefficient ts hs j u v = 1 ↔
      ∃ f : D.InnerFace, R.faceSlot ts hs f = j ∧
        (R.vertex u, R.vertex v) ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f.val := by
  classical
  constructor
  · intro hc
    have hn : R.state ts hs j ≠ 0 := by
      intro hz
      simp [coefficient, hz, orientation] at hc
    have h := (R.state_ne_zero_iff ts hs j).1 hn
    refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
    rw [R.coefficient_of_present ts hs ho j h u v] at hc
    exact (R.faceTriangle_edges _ u v).1 ((edgeSign_one_iff _ u v).1 hc)
  · rintro ⟨f, hf, he⟩
    have h : ∃ f : D.InnerFace, R.faceSlot ts hs f = j := ⟨f, hf⟩
    have hg : Classical.choose h = f :=
      R.faceSlot_injective ts hs ((Classical.choose_spec h).trans hf.symm)
    rw [R.coefficient_of_present ts hs ho j h u v, hg]
    exact (edgeSign_one_iff _ u v).2 ((R.faceTriangle_edges f u v).2 he)

theorem coefficient_one_unique {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (ho : OrientationTable ts) (u v : Fin k) (j l : Fin s)
    (hj : R.coefficient ts hs j u v = 1)
    (hl : R.coefficient ts hs l u v = 1) : j = l := by
  obtain ⟨f, hf, hef⟩ := (R.coefficient_one_iff ts hs ho j u v).1 hj
  obtain ⟨g, hg, heg⟩ := (R.coefficient_one_iff ts hs ho l u v).1 hl
  have hfg : f.val = g.val := Geometry.UnitDiskVoronoi.positive_actual_edge_unique
    D.prepared.general_position.injective D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
    f.val g.val (R.vertex u, R.vertex v) hef heg
  have hfg' : f = g := Subtype.ext hfg
  exact hf.symm.trans ((congrArg (R.faceSlot ts hs) hfg').trans hg)

theorem ring_positive_coefficient {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (ho : OrientationTable ts) (i : Fin k) :
    ∃ j : Fin s, R.coefficient ts hs j i (finRotate k i) = 1 := by
  obtain ⟨f, hf, he⟩ := D.reducedInnerEdge_face (R.edge_mem i)
  let g : D.InnerFace := ⟨f, hf⟩
  exact ⟨R.faceSlot ts hs g,
    (R.coefficient_one_iff ts hs ho _ i _).2 ⟨g, rfl, he⟩⟩

theorem coefficient_reverse {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (hr : ∀ j u v, edgeSign (ts j) v u = -edgeSign (ts j) u v)
    (j : Fin s) (u v : Fin k) :
    R.coefficient ts hs j v u = -R.coefficient ts hs j u v := by
  unfold coefficient
  rw [hr]
  ring

/-- Reverse occurrences are absent because the edge is on the actual
*reduced* III boundary; opposite faces were canceled before cycle choice. -/
theorem ring_no_negative_coefficient {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (ho : OrientationTable ts)
    (hr : ∀ j u v, edgeSign (ts j) v u = -edgeSign (ts j) u v)
    (i : Fin k) (j : Fin s) : R.coefficient ts hs j i (finRotate k i) ≠ -1 := by
  intro hn
  have hp : R.coefficient ts hs j (finRotate k i) i = 1 := by
    rw [R.coefficient_reverse ts hs hr, hn]
    norm_num
  obtain ⟨f, hf, he⟩ := (R.coefficient_one_iff ts hs ho j _ _).1 hp
  have hm : f.val ∈ D.innerFaces := (D.mem_innerFaces f.val).2 f.property
  have hrev : (R.vertex (finRotate k i), R.vertex i) ∈
      Geometry.UnitDiskVoronoi.actualDirectedEdges D.innerFaces :=
    Finset.mem_biUnion.mpr ⟨f.val, hm, he⟩
  exact (Finset.mem_filter.mp (R.edge_mem i)).2 hrev

def positiveSlots {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (u v : Fin k) : Finset (Fin s) :=
  Finset.univ.filter (fun j => R.coefficient ts hs j u v = 1)

def negativeSlots {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (u v : Fin k) : Finset (Fin s) :=
  Finset.univ.filter (fun j => R.coefficient ts hs j u v = -1)

theorem positiveSlots_card_le_one {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (ho : OrientationTable ts) (u v : Fin k) :
    (R.positiveSlots ts hs u v).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro j hj l hl
  exact R.coefficient_one_unique ts hs ho u v j l
    (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2

theorem negativeSlots_card_le_one {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (ho : OrientationTable ts)
    (hr : ∀ j u v, edgeSign (ts j) v u = -edgeSign (ts j) u v) (u v : Fin k) :
    (R.negativeSlots ts hs u v).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro j hj l hl
  have hj' := (Finset.mem_filter.mp hj).2
  have hl' := (Finset.mem_filter.mp hl).2
  apply R.coefficient_one_unique ts hs ho v u j l
  · rw [R.coefficient_reverse ts hs hr, hj']
    norm_num
  · rw [R.coefficient_reverse ts hs hr, hl']
    norm_num

theorem boundaryCoefficient_eq_counts {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (u v : Fin k) :
    boundaryCoefficient ts (R.state ts hs) u v =
      ((R.positiveSlots ts hs u v).card : ℤ) - (R.negativeSlots ts hs u v).card := by
  classical
  calc
    _ = ∑ j : Fin s, ((if R.coefficient ts hs j u v = 1 then (1 : ℤ) else 0) -
        (if R.coefficient ts hs j u v = -1 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact DiskCovering.N15.Lower.Classification.InnerFanFinite.coefficient_indicator_identity (ts j) (R.state ts hs j) u v
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp [positiveSlots, negativeSlots]

/-- The slot checker records the total of the two orientations, so shared
edges count twice even though their signed boundary cancels. -/
theorem edgeMultiplicity_eq_counts {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (hi : ∀ (j : Fin s) (a : Fin 3) (u v : Fin k), u ≠ v →
      (if a ≠ 0 ∧ u ∈ vertices (ts j) ∧ v ∈ vertices (ts j) then (1 : ℕ) else 0) =
      (if orientation a * edgeSign (ts j) u v = 1 then 1 else 0) +
        (if orientation a * edgeSign (ts j) u v = -1 then 1 else 0))
    (u v : Fin k) (huv : u ≠ v) :
    edgeMultiplicity ts (R.state ts hs) u v =
      (R.positiveSlots ts hs u v).card + (R.negativeSlots ts hs u v).card := by
  classical
  calc
    _ = ∑ j : Fin s, ((if R.coefficient ts hs j u v = 1 then (1 : ℕ) else 0) +
        (if R.coefficient ts hs j u v = -1 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hi j (R.state ts hs j) u v huv
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [positiveSlots, negativeSlots]

/-- Actual face uniqueness and cancellation establish every `RingInput`
field.  No numerical face-count or oriented-boundary premise is supplied
by the caller. -/
theorem state_ringInput {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (ho : OrientationTable ts)
    (hr : ∀ j u v, edgeSign (ts j) v u = -edgeSign (ts j) u v)
    (hi : ∀ (j : Fin s) (a : Fin 3) (u v : Fin k), u ≠ v →
      (if a ≠ 0 ∧ u ∈ vertices (ts j) ∧ v ∈ vertices (ts j) then (1 : ℕ) else 0) =
      (if orientation a * edgeSign (ts j) u v = 1 then 1 else 0) +
        (if orientation a * edgeSign (ts j) u v = -1 then 1 else 0)) :
    RingInput ts (R.state ts hs) := by
  classical
  constructor
  · intro i
    have hplus := R.positiveSlots_card_le_one ts hs ho i (finRotate k i)
    have hpos : (R.positiveSlots ts hs i (finRotate k i)).Nonempty := by
      obtain ⟨j, hj⟩ := R.ring_positive_coefficient ts hs ho i
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hpcard : (R.positiveSlots ts hs i (finRotate k i)).card = 1 := by
      have hgt := Finset.card_pos.mpr hpos
      omega
    have hnempty : R.negativeSlots ts hs i (finRotate k i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact R.ring_no_negative_coefficient ts hs ho hr i j (Finset.mem_filter.mp hj).2
    rw [R.boundaryCoefficient_eq_counts ts hs, hpcard, hnempty]
    norm_num
  · intro u v huv
    rw [R.boundaryCoefficient_eq_counts ts hs, R.edgeMultiplicity_eq_counts ts hs hi u v huv]
    exact DiskCovering.N15.Lower.Classification.InnerFanFinite.signed_incidence_bounds
      (R.positiveSlots_card_le_one ts hs ho u v)
      (R.negativeSlots_card_le_one ts hs ho hr u v)

/-- The complete fan face sets in the original site labels. -/
def fanSites (pivot : Fin k) : Finset (Finset (Fin D.prepared.m)) :=
  Finset.univ.image (fun j : Fin (k - 2) =>
    (DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices pivot j).image R.vertex)

theorem complete_family_of_isFan {s : ℕ} (ts : Fin s → Triangle k)
    (hs : ∀ f : Finset (Fin k), f.card = 3 → ∃! j, vertices (ts j) = f)
    (hcard : ∀ (p : Fin k) (j : Fin (k - 2)),
      (DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices p j).card = 3)
    (pivot : Fin k)
    (hfan : ∀ j : Fin s, R.state ts hs j ≠ 0 ↔ ∃ l : Fin (k - 2),
      vertices (ts j) = DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices pivot l) :
    D.innerFaceSites = R.fanSites pivot := by
  classical
  apply Finset.ext
  intro F
  constructor
  · intro hF
    obtain ⟨f, hf, hfF⟩ := Finset.mem_image.mp hF
    let g : D.InnerFace := ⟨f, (D.mem_innerFaces f).1 hf⟩
    have hpresent : R.state ts hs (R.faceSlot ts hs g) ≠ 0 :=
      (R.state_ne_zero_iff ts hs _).2 ⟨g, rfl⟩
    obtain ⟨l, hl⟩ := (hfan _).1 hpresent
    have hface : f.val = (DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices pivot l).image R.vertex := by
      rw [← R.faceTriangle_image g, ← R.faceSlot_spec ts hs g, hl]
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hface.symm.trans hfF⟩
  · intro hF
    obtain ⟨l, hl, hlF⟩ := Finset.mem_image.mp hF
    obtain ⟨j, hj, hu⟩ := hs (DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices pivot l) (hcard pivot l)
    have hpresent : R.state ts hs j ≠ 0 := (hfan j).2 ⟨l, hj⟩
    obtain ⟨f, hf⟩ := (R.state_ne_zero_iff ts hs j).1 hpresent
    have hface : f.val.val = (DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices pivot l).image R.vertex := by
      rw [← R.faceTriangle_image f, ← R.faceSlot_spec ts hs f, hf, hj]
    exact Finset.mem_image.mpr
      ⟨f.val, (D.mem_innerFaces f.val).2 f.property, hface.trans hlF⟩

theorem innerFaces_card_of_complete_fan (pivot : Fin k)
    (hfamily : D.innerFaceSites = R.fanSites pivot)
    (hinj : Function.Injective (fun j : Fin (k - 2) =>
      DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices pivot j)) : D.innerFaces.card = k - 2 := by
  classical
  have hsites : D.innerFaceSites.card = D.innerFaces.card := by
    unfold innerFaceSites
    exact Finset.card_image_of_injective _ Subtype.val_injective
  rw [← hsites, hfamily, fanSites]
  have hi : Function.Injective (fun j : Fin (k - 2) =>
      (DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices pivot j).image R.vertex) := by
    intro i j hij
    exact hinj (R.image_vertex_injective hij)
  rw [Finset.card_image_of_injective _ hi]
  simp

end HamiltonianInnerRing

/-- When the supported simple cycle is Hamiltonian by the actual cardinal
budget, its range is exactly the inner sites.  There is no padding. -/
def HamiltonianInnerRing.ofCycle
    (c : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle D.reducedInnerEdges)
    (hcount : c.length = D.innerCount) : D.HamiltonianInnerRing c.length := by
  classical
  let S : Finset (Fin D.prepared.m) := Finset.univ.image c.vertex
  let T : Finset (Fin D.prepared.m) :=
    Finset.univ \ D.prepared.toPreparedCover.boundaryOwners
  have hsub : S ⊆ T := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, (D.reducedInnerEdge_inner (c.edge_mem i)).1⟩
  have hS : S.card = c.length := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ c.vertex_injective]
    simp
  have hT : T.card = D.innerCount := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [innerCount, D.boundaryCount_eq_actual_owners]
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨c.vertex, c.vertex_injective, ?_, c.edge_mem⟩
  intro v
  constructor
  · intro hv
    have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
    rw [← hST] at hvT
    obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp hvT
    exact ⟨i, hiv⟩
  · rintro ⟨i, rfl⟩
    exact (D.reducedInnerEdge_inner (c.edge_mem i)).1

/-- All actual III faces of a four-site Hamiltonian core are exactly the
two triangles of one fan in that same directed ring order. -/
theorem actual_innerFaces_four_fan (R : D.HamiltonianInnerRing 4) :
    ∃ pivot : Fin 4, D.innerFaceSites = R.fanSites pivot ∧ D.innerFaces.card = 2 := by
  have ho : HamiltonianInnerRing.OrientationTable triangles4 := by
    intro j t ht hv u v
    simpa only [DiskCovering.N15.Lower.Classification.InnerFanFinite.orientationState] using
      DiskCovering.N15.Lower.Classification.InnerFanFinite.triangles4_orientation_match j t u v ht hv
  have hc : ∀ j : Fin 4, (vertices (triangles4 j)).card = 3 := by decide
  have hr : ∀ j u v, edgeSign (triangles4 j) v u = -edgeSign (triangles4 j) u v :=
    fun j u v => DiskCovering.N15.Lower.Classification.InnerFanFinite.edgeSign_reverse _ (hc j) u v
  have hinput := R.state_ringInput triangles4 triangles4_slots ho hr
    DiskCovering.N15.Lower.Classification.InnerFanFinite.triangles4_incidence_identity
  obtain ⟨pivot, hfan⟩ := ringInput4_isFan (R.state triangles4 triangles4_slots) hinput
  have hfamily : D.innerFaceSites = R.fanSites pivot :=
    R.complete_family_of_isFan triangles4 triangles4_slots
      DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices4_card pivot hfan
  exact ⟨pivot, hfamily, by
    simpa using R.innerFaces_card_of_complete_fan pivot hfamily
      (DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices4_injective pivot)⟩

/-- The five-site result uses every one of the ten possible triangle slots,
including absent and both oriented states, before applying the finite gate. -/
theorem actual_innerFaces_five_fan (R : D.HamiltonianInnerRing 5) :
    ∃ pivot : Fin 5, D.innerFaceSites = R.fanSites pivot ∧ D.innerFaces.card = 3 := by
  have ho : HamiltonianInnerRing.OrientationTable triangles5 := by
    intro j t ht hv u v
    simpa only [DiskCovering.N15.Lower.Classification.InnerFanFinite.orientationState] using
      DiskCovering.N15.Lower.Classification.InnerFanFinite.triangles5_orientation_match j t u v ht hv
  have hc : ∀ j : Fin 10, (vertices (triangles5 j)).card = 3 := by decide
  have hr : ∀ j u v, edgeSign (triangles5 j) v u = -edgeSign (triangles5 j) u v :=
    fun j u v => DiskCovering.N15.Lower.Classification.InnerFanFinite.edgeSign_reverse _ (hc j) u v
  have hinput := R.state_ringInput triangles5 triangles5_slots ho hr
    DiskCovering.N15.Lower.Classification.InnerFanFinite.triangles5_incidence_identity
  obtain ⟨pivot, hfan⟩ := ringInput5_isFan (R.state triangles5 triangles5_slots) hinput
  have hfamily : D.innerFaceSites = R.fanSites pivot :=
    R.complete_family_of_isFan triangles5 triangles5_slots
      DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices5_card pivot hfan
  exact ⟨pivot, hfamily, by
    simpa using R.innerFaces_card_of_complete_fan pivot hfamily
      (DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices5_injective pivot)⟩

end ActualBoundaryData
end
end DiskCovering.N15.Lower.Classification
