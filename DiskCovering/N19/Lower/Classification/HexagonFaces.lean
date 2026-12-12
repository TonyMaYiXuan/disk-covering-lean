module

public import DiskCovering.N19.Lower.Classification.InnerTopology
public import DiskCovering.N19.Lower.Classification.HexagonTurns
public import DiskCovering.N19.Lower.Geometry.HexagonFourFaces

@[expose] public section

/-!
The six-label four-face classifier is applied to the SAME actual III faces
and original cyclic order.  Every relabeled face is an original ordered
nearest triple.  Reflection changes the edge index, retaining the original
support owner and witness instead of silently reversing its responsibility.
-/

namespace DiskCovering.N19.Lower.Classification.HexagonFaces
open Root (radius)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.N19.Lower.Classification.Model
open scoped Classical BigOperators
noncomputable section

def cycleCast {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) : Fin 6 ≃ Fin raw.k where
  toFun j := ⟨j.val, by have := j.isLt; omega⟩
  invFun j := ⟨j.val, by have := j.isLt; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def label {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) (j : Fin 6) :
    Fin (raw.B + raw.I) := raw.cycleSiteIndex (cycleCast raw hk j)

theorem label_injective {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) :
    Function.Injective (label raw hk) :=
  (DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_injective raw).comp (cycleCast raw hk).injective

theorem cast_next {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) (j : Fin 6) :
    cycleCast raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j) = raw.next (cycleCast raw hk j) := by
  apply Fin.ext
  change (j + (1 : Fin 6)).val = (j.val + 1) % raw.k
  rw [Fin.val_add, hk]
  norm_num

theorem label_next {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) (j : Fin 6) :
    label raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j) =
      raw.cycleSiteIndex (raw.next (cycleCast raw hk j)) := by
  rw [label, cast_next]

def faceLabels {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (f : Face (raw.B + raw.I)) : Finset (Fin 6) :=
  Finset.univ.filter (fun j => label raw hk j ∈ faceVertices f)

theorem mem_faceLabels {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (f : Face (raw.B + raw.I)) (j : Fin 6) :
    j ∈ faceLabels raw hk f ↔ label raw hk j ∈ faceVertices f := by
  simp only [faceLabels, Finset.mem_filter, Finset.mem_univ, true_and]

theorem faceLabels_image {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (hall : raw.k = raw.I) {f : Face (raw.B + raw.I)} (hf : f ∈ innerFaces raw.faces) :
    (faceLabels raw hk f).image (label raw hk) = faceVertices f := by
  apply Finset.Subset.antisymm
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (mem_faceLabels raw hk f j).mp hj
  · intro i hi
    have hin : raw.B ≤ i.val := by
      have hh := (Finset.mem_filter.mp hf).2
      change raw.B ≤ f.1.val ∧ raw.B ≤ f.2.1.val ∧ raw.B ≤ f.2.2.val at hh
      simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2
    obtain ⟨j, hj⟩ := DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_surjective raw hall i
      ((DiskCovering.N19.Lower.Classification.RawGeometry.interior_iff raw i).mpr hin)
    have hl : label raw hk ((cycleCast raw hk).symm j) = i := by
      simpa only [label, Equiv.apply_symm_apply] using hj
    exact Finset.mem_image.mpr ⟨(cycleCast raw hk).symm j,
      (mem_faceLabels raw hk f _).mpr (hl.symm ▸ hi), hl⟩

theorem faceLabels_injOn {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (hall : raw.k = raw.I) : Set.InjOn (faceLabels raw hk) (innerFaces raw.faces) := by
  intro f hf g hg he
  apply DiskCovering.N19.Lower.Classification.FaceTable.ordered_eq_of_vertices
    (raw.faces_ordered f (Finset.mem_filter.mp hf).1)
    (raw.faces_ordered g (Finset.mem_filter.mp hg).1)
  rw [← faceLabels_image raw hk hall hf, ← faceLabels_image raw hk hall hg, he]

theorem faceLabels_card {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (hall : raw.k = raw.I) {f : Face (raw.B + raw.I)} (hf : f ∈ innerFaces raw.faces) :
    (faceLabels raw hk f).card = 3 := by
  have hord := raw.faces_ordered f (Finset.mem_filter.mp hf).1
  have hcard : (faceVertices f).card = 3 := by
    simp [faceVertices, ne_of_lt hord.1, ne_of_lt hord.2, ne_of_lt (hord.1.trans hord.2)]
  rw [← faceLabels_image raw hk hall hf,
    Finset.card_image_of_injective _ (label_injective raw hk)] at hcard
  exact hcard

def indexedFaces {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Faces :=
  (innerFaces raw.faces).image (faceLabels raw hk)

theorem indexedFaces_card {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hk : raw.k = 6) : (indexedFaces raw hk).card = 4 := by
  rw [indexedFaces, Finset.card_image_of_injOn (faceLabels_injOn raw hk filled.uses_all),
    filled.inner_face_count, hk]

theorem indexedFaces_three {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hk : raw.k = 6) : ∀ f ∈ indexedFaces raw hk, f.card = 3 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
  exact faceLabels_card raw hk filled.uses_all hg

theorem indexed_incidence {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hk : raw.k = 6) (i j : Fin 6) (hij : i ≠ j) :
    DiskCovering.N19.Lower.Geometry.HexagonFourFaces.incidence (indexedFaces raw hk) i j =
      edgeCount (innerFaces raw.faces) (canonicalEdge (label raw hk i) (label raw hk j)) := by
  unfold DiskCovering.N19.Lower.Geometry.HexagonFourFaces.incidence indexedFaces
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, hi, hj⟩
      exact ⟨hf, (DiskCovering.N19.Lower.Classification.FaceTable.canonicalEdge_mem_faceEdges
        (raw.faces_ordered f (Finset.mem_filter.mp hf).1)
        ((label_injective raw hk).ne hij)).mpr
        ⟨(mem_faceLabels raw hk f i).mp hi, (mem_faceLabels raw hk f j).mp hj⟩⟩
    · rintro ⟨hf, he⟩
      have hp := (DiskCovering.N19.Lower.Classification.FaceTable.canonicalEdge_mem_faceEdges
        (raw.faces_ordered f (Finset.mem_filter.mp hf).1)
        ((label_injective raw hk).ne hij)).mp he
      exact ⟨hf, (mem_faceLabels raw hk f i).mpr hp.1,
        (mem_faceLabels raw hk f j).mpr hp.2⟩
  · intro f hf g hg he
    exact faceLabels_injOn raw hk filled.uses_all
      (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hg).1 he

theorem cycleEdges_image {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) :
    raw.cycleEdges = Finset.univ.image (fun j : Fin 6 =>
      canonicalEdge (label raw hk j) (label raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j))) := by
  ext e
  constructor
  · intro he
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image.mpr ⟨(cycleCast raw hk).symm j, Finset.mem_univ _, ?_⟩
    rw [label_next]
    simp only [label, Equiv.apply_symm_apply]
  · intro he
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image.mpr ⟨cycleCast raw hk j, Finset.mem_univ _, ?_⟩
    rw [label_next]
    rfl

theorem cycleEdge_iff {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) (i j : Fin 6) :
    canonicalEdge (label raw hk i) (label raw hk j) ∈ raw.cycleEdges ↔
      DiskCovering.N19.Lower.Geometry.HexagonFourFaces.boundaryAdjacent i j := by
  rw [cycleEdges_image raw hk]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, DiskCovering.N19.Lower.Classification.FaceTable.canonicalEdge_eq_iff,
    (label_injective raw hk).eq_iff, DiskCovering.N19.Lower.Geometry.HexagonFourFaces.boundaryAdjacent]
  constructor
  · rintro ⟨t, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact ⟨i, Or.inl ⟨rfl, h.symm⟩⟩
    · exact ⟨j, Or.inr ⟨rfl, h.symm⟩⟩

theorem indexed_incidence_facts {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hk : raw.k = 6) : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Incidences (indexedFaces raw hk) := by
  intro i j hij
  rw [indexed_incidence raw filled hk i j hij]
  split_ifs with hboundary
  · exact filled.inner_boundary_counts _ ((cycleEdge_iff raw hk i j).mpr hboundary)
  · exact filled.inner_other_counts _ (fun he => hboundary ((cycleEdge_iff raw hk i j).mp he))

def roleLabel {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : Fin (raw.B + raw.I) :=
  label raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.relabel start reverse j)

def cycleIndex {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) : Fin 6 ≃ Fin raw.k :=
  (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.relabelEquiv start reverse).trans (cycleCast raw hk)

theorem roleLabel_injective {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) : Function.Injective (roleLabel raw hk start reverse) :=
  (label_injective raw hk).comp (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.relabel_bijective start reverse).1

def actualFace {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (kind : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Shape) (start : Fin 6) (reverse : Bool) (i : Fin 4) :
    Face (raw.B + raw.I) :=
  canonicalFace (roleLabel raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.corners kind i 0))
    (roleLabel raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.corners kind i 1))
    (roleLabel raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.corners kind i 2))

theorem actualFace_ordered {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (kind : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Shape) (start : Fin 6) (reverse : Bool) (i : Fin 4) :
    orderedFace (actualFace raw hk kind start reverse i) := by
  have hinj := (roleLabel_injective raw hk start reverse).comp
    (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.corners_injective kind i)
  exact DiskCovering.N19.Lower.Classification.FaceTable.canonicalFace_ordered _ _ _
    (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
    (hinj.ne (by decide : (1 : Fin 3) ≠ 2))
    (hinj.ne (by decide : (0 : Fin 3) ≠ 2))

theorem actualFace_vertices {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (kind : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Shape) (start : Fin 6) (reverse : Bool) (i : Fin 4) :
    faceVertices (actualFace raw hk kind start reverse i) =
      (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.roleFace kind start reverse i).image (label raw hk) := by
  rw [actualFace, DiskCovering.N19.Lower.Classification.FaceTable.canonicalFace_vertices, DiskCovering.N19.Lower.Geometry.HexagonFourFaces.roleFace,
    DiskCovering.N19.Lower.Geometry.HexagonFourFaces.corners_face]
  simp only [Finset.image_insert, Finset.image_singleton, roleLabel]

theorem actualFace_vertices_model {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (kind : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Shape) (start : Fin 6) (reverse : Bool) (i : Fin 4) :
    faceVertices (actualFace raw hk kind start reverse i) =
      (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face kind i).image (roleLabel raw hk start reverse) := by
  rw [actualFace_vertices, DiskCovering.N19.Lower.Geometry.HexagonFourFaces.roleFace, Finset.image_image]
  rfl

/-- A realization of the geometric face pattern, with its cut and orientation. -/
structure FaceRole {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6) where
  kind : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Shape
  start : Fin 6
  reverse : Bool
  faces_eq : innerFaces raw.faces =
    Finset.univ.image (actualFace raw hk kind start reverse)

theorem classify {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hk : raw.k = 6) : Nonempty (FaceRole raw hk) := by
  obtain ⟨kind, start, reverse, he⟩ := DiskCovering.N19.Lower.Geometry.HexagonFourFaces.classify (indexedFaces raw hk)
    (indexedFaces_card raw filled hk) (indexedFaces_three raw filled hk)
    (indexed_incidence_facts raw filled hk)
  rw [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.roleFaces_eq_image] at he
  refine ⟨⟨kind, start, reverse, ?_⟩⟩
  ext f
  constructor
  · intro hf
    have hl : faceLabels raw hk f ∈ indexedFaces raw hk :=
      Finset.mem_image.mpr ⟨f, hf, rfl⟩
    rw [he] at hl
    obtain ⟨i, _hi, hi⟩ := Finset.mem_image.mp hl
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply DiskCovering.N19.Lower.Classification.FaceTable.ordered_eq_of_vertices (actualFace_ordered raw hk kind start reverse i)
      (raw.faces_ordered f (Finset.mem_filter.mp hf).1)
    rw [actualFace_vertices, hi, faceLabels_image raw hk filled.uses_all hf]
  · intro hf
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hf
    have hl : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.roleFace kind start reverse i ∈ indexedFaces raw hk := by
      rw [he]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨f, hf, hi⟩ := Finset.mem_image.mp hl
    have heq : actualFace raw hk kind start reverse i = f := by
      apply DiskCovering.N19.Lower.Classification.FaceTable.ordered_eq_of_vertices (actualFace_ordered raw hk kind start reverse i)
        (raw.faces_ordered f (Finset.mem_filter.mp hf).1)
      rw [actualFace_vertices, ← hi, faceLabels_image raw hk filled.uses_all hf]
    exact heq.symm ▸ hf

theorem FaceRole.face_mem {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (i : Fin 4) :
    actualFace raw hk role.kind role.start role.reverse i ∈ innerFaces raw.faces := by
  rw [role.faces_eq]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem actualFace_other {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (kind : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Shape) (start : Fin 6) (reverse : Bool)
    (hkind : kind ≠ .central) (i : Fin 4) :
    actualFace raw hk kind (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.otherStart kind start reverse)
      (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.otherReverse kind reverse) i =
        actualFace raw hk kind start reverse (Fin.rev i) := by
  apply DiskCovering.N19.Lower.Classification.FaceTable.ordered_eq_of_vertices (actualFace_ordered raw hk kind _ _ i)
    (actualFace_ordered raw hk kind start reverse (Fin.rev i))
  rw [actualFace_vertices, actualFace_vertices, DiskCovering.N19.Lower.Geometry.HexagonFourFaces.other_face kind start reverse hkind]

def FaceRole.other {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) : FaceRole raw hk where
  kind := role.kind
  start := DiskCovering.N19.Lower.Geometry.HexagonFourFaces.otherStart role.kind role.start role.reverse
  reverse := DiskCovering.N19.Lower.Geometry.HexagonFourFaces.otherReverse role.kind role.reverse
  faces_eq := by
    rw [role.faces_eq]
    apply Finset.Subset.antisymm
    · intro f hf
      obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_image.mpr ⟨Fin.rev i, Finset.mem_univ _, ?_⟩
      rw [actualFace_other raw hk role.kind role.start role.reverse hkind, Fin.rev_rev]
    · intro f hf
      obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_image.mpr ⟨Fin.rev i, Finset.mem_univ _, ?_⟩
      rw [actualFace_other raw hk role.kind role.start role.reverse hkind]

theorem actualFace_injective {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (kind : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.Shape) (start : Fin 6) (reverse : Bool) :
    Function.Injective (actualFace raw hk kind start reverse) := by
  intro i j hij
  have hv := congrArg faceVertices hij
  rw [actualFace_vertices, actualFace_vertices] at hv
  exact DiskCovering.N19.Lower.Geometry.HexagonFourFaces.roleFace_injective kind start reverse
    (Finset.image_injective (label_injective raw hk) hv)

/-- Exact weak-dual adjacency on the actual four nearest triples. -/
theorem FaceRole.weak_dual {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (i j : Fin 4) :
    (i ≠ j ∧ (faceVertices (actualFace raw hk role.kind role.start role.reverse i) ∩
      faceVertices (actualFace raw hk role.kind role.start role.reverse j)).card = 2) ↔
      if role.kind = .central then DiskCovering.N19.Lower.Geometry.HexagonFourFaces.starAdjacent i j
      else DiskCovering.N19.Lower.Geometry.HexagonFourFaces.pathAdjacent i j := by
  rw [actualFace_vertices, actualFace_vertices,
    ← Finset.image_inter _ _ (label_injective raw hk),
    Finset.card_image_of_injective _ (label_injective raw hk)]
  exact DiskCovering.N19.Lower.Geometry.HexagonFourFaces.roleFace_dual role.kind role.start role.reverse i j

def edgeIndex {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : Fin raw.k :=
  cycleCast raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.edgeLabel start reverse j)

theorem edgeIndex_bijective {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) : Function.Bijective (edgeIndex raw hk start reverse) :=
  (cycleCast raw hk).bijective.comp (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.edgeLabel_bijective start reverse)

theorem edgeIndex_endpoints {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    {raw.cycleSiteIndex (edgeIndex raw hk start reverse j),
      raw.cycleSiteIndex (raw.next (edgeIndex raw hk start reverse j))} =
      ({roleLabel raw hk start reverse j,
        roleLabel raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)} : Finset _) := by
  have h := congrArg (Finset.image (label raw hk))
    (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.edgeLabel_endpoints start reverse j)
  simpa only [Finset.image_insert, Finset.image_singleton, label_next, cast_next,
    roleLabel, label, edgeIndex] using h

theorem edge_resource {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) :
    (∑ j : Fin 6, raw.arc (raw.supportOwner (edgeIndex raw hk start reverse j))) =
      ∑ j : Fin raw.k, raw.arc (raw.supportOwner j) := by
  exact Equiv.sum_comp (Equiv.ofBijective _ (edgeIndex_bijective raw hk start reverse))
    (fun j => raw.arc (raw.supportOwner j))

def PositiveOrigin {m : ℕ} (sites : Fin m → Point) (f : Face m) : Prop :=
  ∃ l₁ l₂ l₃ : ℝ, 0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
    l₁ * (sites f.1).1 + l₂ * (sites f.2.1).1 + l₃ * (sites f.2.2).1 = 0 ∧
    l₁ * (sites f.1).2 + l₂ * (sites f.2.1).2 + l₃ * (sites f.2.2).2 = 0

theorem FaceRole.ear_no_origin (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ}
    {hk : raw.k = 6} (role : FaceRole raw hk) (i : Fin 4)
    (hi : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.EarIndex role.kind i) :
    ¬ PositiveOrigin raw.sites (actualFace raw hk role.kind role.start role.reverse i) := by
  obtain ⟨j, hj⟩ := DiskCovering.N19.Lower.Geometry.HexagonFourFaces.role_ear role.kind role.start role.reverse i hi
  apply DiskCovering.N19.Lower.Classification.HexagonTurns.ear_no_origin base raw (cycleCast raw hk j)
  rw [actualFace_vertices, hj]
  simp only [Finset.image_insert, Finset.image_singleton, cast_next, label]

theorem FaceRole.origin_non_ear (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ}
    {hk : raw.k = 6} (filled : FilledCircle raw) (role : FaceRole raw hk) :
    ∃ i : Fin 4, ¬ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.EarIndex role.kind i ∧
      PositiveOrigin raw.sites (actualFace raw hk role.kind role.start role.reverse i) := by
  obtain ⟨f, hf, hweights⟩ := filled.origin_face
  rw [role.faces_eq] at hf
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hf
  exact ⟨i, fun he => role.ear_no_origin base i he hweights, hweights⟩

theorem FaceRole.central_origin (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ}
    {hk : raw.k = 6} (filled : FilledCircle raw) (role : FaceRole raw hk)
    (hkind : role.kind = .central) :
    PositiveOrigin raw.sites (actualFace raw hk role.kind role.start role.reverse 0) := by
  obtain ⟨i, hi, hweights⟩ := role.origin_non_ear base filled
  have hi0 : i = 0 := by
    simpa only [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.EarIndex, hkind, ite_true, not_not] using hi
  simpa only [hi0] using hweights

/-- For a path dual, the origin lies in one of the two original central
faces; no origin-mark enumeration or replacement triangle is used. -/
theorem FaceRole.twoEar_origin (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ}
    {hk : raw.k = 6} (filled : FilledCircle raw) (role : FaceRole raw hk)
    (hkind : role.kind ≠ .central) :
    PositiveOrigin raw.sites (actualFace raw hk role.kind role.start role.reverse 1) ∨
    PositiveOrigin raw.sites (actualFace raw hk role.kind role.start role.reverse 2) := by
  obtain ⟨i, hi, hweights⟩ := role.origin_non_ear base filled
  have hi' : ¬ (i = 0 ∨ i = 3) := by
    simpa only [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.EarIndex, ite_eq_right hkind] using hi
  have hcases : i = 1 ∨ i = 2 := by
    have := i.isLt
    omega
  rcases hcases with rfl | rfl
  · exact Or.inl hweights
  · exact Or.inr hweights

theorem FaceRole.true_face {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (i : Fin 4) :
    nearestTripleAt raw.sites ρ (actualFace raw hk role.kind role.start role.reverse i)
      (raw.faceWitness (actualFace raw hk role.kind role.start role.reverse i)) :=
  raw.face_witness _ (Finset.mem_filter.mp (role.face_mem i)).1

theorem face_witness_distance {ρ : ℝ} (raw : RawCircle ρ)
    {f : Face (raw.B + raw.I)} (hf : f ∈ raw.faces)
    {i : Fin (raw.B + raw.I)} (hi : i ∈ faceVertices f) :
    sqDist (raw.faceWitness f) (raw.sites i) =
      sqDist (raw.faceWitness f) (raw.sites f.1) := by
  have hw := raw.face_witness f hf
  simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rfl
  · exact hw.2.1.symm
  · exact hw.2.2.1.symm

/-- A true III face incident to an extracted rim edge lies on that
edge's positive side.  The negative direction is excluded by the actual
definition of the complete III rim, not by an assumed polygon picture. -/
theorem boundary_face_positive {ρ : ℝ} (raw : RawCircle ρ) (e : Fin raw.k)
    {f : Face (raw.B + raw.I)} (hf : f ∈ innerFaces raw.faces)
    {c : Fin (raw.B + raw.I)}
    (hv : faceVertices f = {raw.cycleSiteIndex e,
      raw.cycleSiteIndex (raw.next e), c}) :
    0 < orient (raw.cycleNode e) (raw.cycleNode (raw.next e)) (raw.sites c) := by
  rw [DiskCovering.N19.Lower.Classification.RawGeometry.faces_eq raw, DiskCovering.N19.Lower.Classification.FaceTable.innerFaces_image (DiskCovering.N19.Lower.Classification.RawGeometry.interior_iff raw)] at hf
  obtain ⟨g, hg, hgf⟩ := Finset.mem_image.mp hf
  have hQ := (Finset.mem_filter.mp hg).2
  have hval : g.val = {raw.cycleSiteIndex e, raw.cycleSiteIndex (raw.next e), c} := by
    rw [← DiskCovering.N19.Lower.Classification.FaceTable.triple_vertices g, hgf, hv]
  have hga : raw.cycleSiteIndex e ∈ g.val := by rw [hval]; simp
  have hgb : raw.cycleSiteIndex (raw.next e) ∈ g.val := by rw [hval]; simp
  have hrim := DiskCovering.N19.Lower.Classification.RawGeometry.cycle_edge_rim raw e
  have hab := (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim_endpoints (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) hrim).2.2.1
  have hdir : (raw.cycleSiteIndex e, raw.cycleSiteIndex (raw.next e)) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle g) := by
    rcases (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph raw.sites)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle g)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) g)
      _ _).mpr ⟨hab,
        by simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices] using hga,
        by simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices] using hgb⟩ with h | h
    · exact h
    · exact False.elim ((Finset.mem_filter.mp hrim).2
        (Finset.mem_biUnion.mpr ⟨g, hg, h⟩))
  obtain ⟨d, hd, _ha, _hb, _hab, hbd, had, hpos⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) g hdir
  rw [hval] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have hdc : d = c := by
    rcases hd with h | h | h
    · exact False.elim (had h.symm)
    · exact False.elim (hbd h.symm)
    · exact h
  simpa only [hdc, Model.RawCircle.cycleNode] using hpos

def node {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : Point :=
  raw.sites (roleLabel raw hk start reverse j)

def edgeWitness {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : Point :=
  DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw (edgeIndex raw hk start reverse j)

theorem edge_node_ordered {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    if reverse then
      raw.cycleNode (edgeIndex raw hk start reverse j) = node raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j) ∧
      raw.cycleNode (raw.next (edgeIndex raw hk start reverse j)) = node raw hk start reverse j
    else
      raw.cycleNode (edgeIndex raw hk start reverse j) = node raw hk start reverse j ∧
      raw.cycleNode (raw.next (edgeIndex raw hk start reverse j)) =
        node raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j) := by
  have hh := DiskCovering.N19.Lower.Geometry.HexagonFourFaces.edgeLabel_ordered start reverse j
  have hl (t : Fin 6) : raw.cycleNode (raw.next (cycleCast raw hk t)) =
      raw.sites (label raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next t)) := by
    rw [label_next]
    rfl
  cases reverse <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hh ⊢
  all_goals constructor
  all_goals first
    | (change raw.sites (label raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.edgeLabel start _ j)) = _;
        rw [hh.1]; rfl)
    | (change raw.cycleNode (raw.next (cycleCast raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.edgeLabel start _ j))) = _;
        rw [hl, hh.2]; rfl)

/-- The witness is the original support-face witness at the original
edgeIndex.  Its two rods and equidistance both survive a reflection. -/
theorem edgeWitness_rods {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    sqDist (edgeWitness raw hk start reverse j) (node raw hk start reverse j) ≤ radius ^ 2 ∧
    sqDist (edgeWitness raw hk start reverse j)
      (node raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) ≤ radius ^ 2 := by
  let e := edgeIndex raw hk start reverse j
  have hr := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw e
  have hb (i : Fin (raw.B + raw.I))
      (hi : i ∈ ({raw.cycleSiteIndex e, raw.cycleSiteIndex (raw.next e)} : Finset _)) :
      sqDist (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw e) (raw.sites i) ≤ radius ^ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hr.2.1
    · exact hr.2.2
  constructor
  · apply hb
    rw [edgeIndex_endpoints]
    simp
  · apply hb
    rw [edgeIndex_endpoints]
    simp

theorem edgeWitness_equidistant {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    sqDist (edgeWitness raw hk start reverse j) (node raw hk start reverse j) =
      sqDist (edgeWitness raw hk start reverse j)
        (node raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) := by
  let e := edgeIndex raw hk start reverse j
  let f := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.supportFace raw e
  have hm : ({raw.cycleSiteIndex e, raw.cycleSiteIndex (raw.next e)} : Finset _) ⊆
      faceVertices f := by
    change ({raw.cycleSiteIndex e, raw.cycleSiteIndex (raw.next e)} : Finset _) ⊆
      faceVertices (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.supportFace raw e)
    rw [DiskCovering.N19.Lower.Energy.Scalar.RawSupport.supportFace, DiskCovering.N19.Lower.Classification.FaceTable.canonicalFace_vertices]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h₁ : roleLabel raw hk start reverse j ∈ faceVertices f := by
    apply hm
    rw [edgeIndex_endpoints]
    simp
  have h₂ : roleLabel raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j) ∈ faceVertices f := by
    apply hm
    rw [edgeIndex_endpoints]
    simp
  exact (face_witness_distance raw (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.supportFace_mem raw e) h₁).trans
    (face_witness_distance raw (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.supportFace_mem raw e) h₂).symm

end
end DiskCovering.N19.Lower.Classification.HexagonFaces
