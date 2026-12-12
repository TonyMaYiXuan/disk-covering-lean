module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut

@[expose] public section

/-!
The actual cut along a chosen outer-to-shell Voronoi edge.  The two
endpoint stars and their cut positions are constructed from the original
normalized cover.  Each original exterior face gets a concrete face of
the cut complex.  Collapsing the two additional endpoint copies returns
exactly the original face family, and noncut original edges continue to
be shared by exactly the same faces.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut
open DiskCovering.Geometry.Basic (length)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Radial.UnitDiskVoronoi.RadialBoundaryCycle Radial.UnitDiskVoronoi.RadialBoundaryVertices
open CentralPatch.CentralRootBlock CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount CentralPatch.CentralPatchBoundary
open scoped Classical
noncomputable section

structure Data {n : ℕ} (c : Fin n → Point) (allowed : VoronoiFace c → Prop) where
  outer : Fin n
  inner : Fin n
  distinct : outer ≠ inner
  outerFirst : Fin n
  outerLast : Fin n
  innerFirst : Fin n
  innerLast : Fin n
  outerStar : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.Data c (fun _ => True) outer outerFirst outerLast
  innerStar : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.Data c allowed inner innerFirst innerLast
  outerCut : Fin outerStar.length
  innerCut : Fin innerStar.length
  outerCut_vertex : outerStar.vertex outerCut = inner
  innerCut_vertex : innerStar.vertex innerCut = outer
  outerCut_internal : 0 < outerCut.val ∧ outerCut.val+1 < outerStar.length
  innerCut_internal : 0 < innerCut.val ∧ innerCut.val+1 < innerStar.length
  outer_incident_allowed : ∀ f : VoronoiFace c, outer ∈ f.val → allowed f

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin 2

namespace Data

variable {n : ℕ} {c : Fin n → Point} {allowed : VoronoiFace c → Prop}
variable (D : Data c allowed)

def collapse : Vertex n → Fin n
  | Sum.inl a => a
  | Sum.inr k => if k = 0 then D.outer else D.inner

def outerAfter (f : VoronoiFace c) : Prop :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.after D.outerStar D.outerCut f

def innerAfter (f : VoronoiFace c) : Prop :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.after D.innerStar D.innerCut f

def copy (f : VoronoiFace c) (a : Fin n) : Vertex n :=
  if a = D.outer then
    if D.outerAfter f then Sum.inr 0 else Sum.inl a
  else if a = D.inner then
    if D.innerAfter f then Sum.inr 1 else Sum.inl a
  else Sum.inl a

@[simp] theorem copy_outer (f : VoronoiFace c) :
    D.copy f D.outer = if D.outerAfter f then Sum.inr 0 else Sum.inl D.outer := by
  unfold copy
  rw [ite_eq_left rfl]

@[simp] theorem copy_inner (f : VoronoiFace c) :
    D.copy f D.inner = if D.innerAfter f then Sum.inr 1 else Sum.inl D.inner := by
  unfold copy
  rw [ite_eq_right D.distinct.symm, ite_eq_left rfl]

theorem copy_other (f : VoronoiFace c) {a : Fin n}
    (ha : a ≠ D.outer) (hb : a ≠ D.inner) : D.copy f a = Sum.inl a := by
  simp only [copy, ite_eq_right ha, ite_eq_right hb]

@[simp] theorem collapse_copy (f : VoronoiFace c) (a : Fin n) :
    D.collapse (D.copy f a) = a := by
  by_cases ha : a = D.outer
  · subst a
    by_cases hf : D.outerAfter f <;> simp [copy, hf, collapse]
  · by_cases hb : a = D.inner
    · subst a
      by_cases hf : D.innerAfter f <;> simp [copy, ha, hf, collapse]
    · simp [copy, ha, hb, collapse]

theorem copy_injective (f : VoronoiFace c) : Function.Injective (D.copy f) := by
  intro a b he
  have hh := congrArg D.collapse he
  simpa only [collapse_copy] using hh

def CutPair (a b : Fin n) : Prop :=
  (a = D.outer ∧ b = D.inner) ∨ (a = D.inner ∧ b = D.outer)

theorem cutPair_swap (a b : Fin n) : D.CutPair a b ↔ D.CutPair b a := by
  unfold CutPair
  tauto

/-- A shared endpoint of a noncut original edge gets the same copy in
both incident faces, including faces meeting a cut endpoint. -/
theorem copy_eq_of_common_neighbor (f g : VoronoiFace c)
    (hf : allowed f) (hg : allowed g) {a b : Fin n}
    (hab : a ≠ b) (hcut : ¬ D.CutPair a b)
    (haf : a ∈ f.val) (hbf : b ∈ f.val) (hag : a ∈ g.val) (hbg : b ∈ g.val) :
    D.copy f a = D.copy g a := by
  by_cases ha : a = D.outer
  · subst a
    have hb : b ≠ D.inner := by
      intro hb
      exact hcut (Or.inl ⟨rfl,hb⟩)
    have hs : D.outerAfter f ↔ D.outerAfter g :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.after_same_neighbor D.outerStar D.outerCut f g trivial trivial
        haf hag hbf hbg hab.symm (by simpa only [D.outerCut_vertex] using hb)
    simp only [copy_outer]
    rw [propext hs]
  · by_cases ha' : a = D.inner
    · subst a
      have hb : b ≠ D.outer := by
        intro hb
        exact hcut (Or.inr ⟨rfl,hb⟩)
      have hs : D.innerAfter f ↔ D.innerAfter g :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.after_same_neighbor D.innerStar D.innerCut f g hf hg
          haf hag hbf hbg hab.symm (by simpa only [D.innerCut_vertex] using hb)
      simp only [copy_inner]
      rw [propext hs]
    · rw [D.copy_other f ha ha', D.copy_other g ha ha']

theorem copy_pair_eq (f g : VoronoiFace c) (hf : allowed f) (hg : allowed g)
    {a b : Fin n} (hab : a ≠ b) (hcut : ¬ D.CutPair a b)
    (haf : a ∈ f.val) (hbf : b ∈ f.val) (hag : a ∈ g.val) (hbg : b ∈ g.val) :
    (D.copy f a,D.copy f b) = (D.copy g a,D.copy g b) := by
  apply Prod.ext
  · exact D.copy_eq_of_common_neighbor f g hf hg hab hcut haf hbf hag hbg
  · exact D.copy_eq_of_common_neighbor f g hf hg hab.symm
      (fun hh => hcut ((D.cutPair_swap b a).mp hh)) hbf haf hbg hag

/-- At the cut edge the two endpoint decisions are complementary because
they refer to opposite directions of the very same original face edge. -/
theorem cut_sides_complement {r : ℝ} (h : NormalizedCover c r)
    (f : VoronoiFace c) (hf : allowed f)
    (ho : D.outer ∈ f.val) (hi : D.inner ∈ f.val) :
    D.innerAfter f ↔ ¬ D.outerAfter f := by
  have hout : D.outerAfter f ↔
      (D.outer,D.inner) ∈ directedEdges (positiveTriangle f) := by
    simpa only [outerAfter, D.outerCut_vertex] using
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.after_iff_direction D.outerStar h D.outerCut f trivial ho
        (by simpa only [D.outerCut_vertex] using hi)
  have hin : D.innerAfter f ↔
      (D.inner,D.outer) ∈ directedEdges (positiveTriangle f) := by
    simpa only [innerAfter, D.innerCut_vertex] using
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.after_iff_direction D.innerStar h D.innerCut f hf hi
        (by simpa only [D.innerCut_vertex] using ho)
  rw [hout, hin]
  have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c)
    (positiveTriangle f) (positiveTriangle_valid h f) D.outer D.inner).mpr
      ⟨D.distinct, by simpa only [positiveTriangle_vertices] using ho,
        by simpa only [positiveTriangle_vertices] using hi⟩
  constructor
  · exact fun hi ho => CentralPatch.CentralPatchIncidence.positive_no_reverse h f ho hi
  · exact fun ho => hor.resolve_left ho

theorem cut_copy_pair {r : ℝ} (h : NormalizedCover c r)
    (f : VoronoiFace c) (hf : allowed f)
    (ho : D.outer ∈ f.val) (hi : D.inner ∈ f.val) :
    (D.copy f D.outer,D.copy f D.inner) =
      if D.outerAfter f then (Sum.inr 0,Sum.inl D.inner)
      else (Sum.inl D.outer,Sum.inr 1) := by
  rw [copy_outer, copy_inner, propext (D.cut_sides_complement h f hf ho hi)]
  by_cases hp : D.outerAfter f <;> simp only [hp, not_true_eq_false,
    not_false_eq_true, ite_true, ite_false]

def face (f : VoronoiFace c) : Finset (Vertex n) := f.val.image (D.copy f)

@[simp] theorem collapse_face (f : VoronoiFace c) :
    (D.face f).image D.collapse = f.val := by
  rw [face, Finset.image_image]
  simp only [Function.comp_def, collapse_copy, Finset.image_id']

theorem face_injective : Function.Injective D.face := by
  intro f g he
  apply Subtype.ext
  have hh := congrArg (fun s : Finset (Vertex n) => s.image D.collapse) he
  simpa only [collapse_face] using hh

theorem face_card (f : VoronoiFace c) : (D.face f).card = 3 := by
  rw [face, Finset.card_image_of_injective _ (D.copy_injective f)]
  exact f.card

def faces : Finset (Finset (Vertex n)) :=
  (Finset.univ.filter allowed).image D.face

/-- The complete copied face family collapses to the complete original
exterior family.  This is an equality of the actual face sets. -/
theorem faces_complete : D.faces.image (fun s => s.image D.collapse) =
    (Finset.univ.filter allowed).image Subtype.val := by
  rw [faces, Finset.image_image]
  simp only [Function.comp_def, collapse_face]

theorem faces_card : D.faces.card = (Finset.univ.filter allowed).card := by
  rw [faces, Finset.card_image_of_injective _ D.face_injective]

end Data

def ownerIndex {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (C : BoundaryCycle c) (D : CentralPatch.CentralPatchBoundary.Data c Q) (i : Fin D.size) : Fin C.count :=
  Classical.choose ((C.owner_range (D.support i)).mp (D.support_outer i))

theorem ownerIndex_eq {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (C : BoundaryCycle c) (D : CentralPatch.CentralPatchBoundary.Data c Q) (i : Fin D.size) :
    C.owner (ownerIndex C D i) = D.support i :=
  Classical.choose_spec ((C.owner_range (D.support i)).mp (D.support_outer i))

def outerStar {n : ℕ} {c : Fin n → Point} {r : ℝ} {Q : Finset (Fin n)}
    (h : NormalizedCover c r) (C : BoundaryCycle c) (hr : r < 1/2)
    (D : CentralPatch.CentralPatchBoundary.Data c Q) (i : Fin D.size) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outer C h hr (ownerIndex C D i)

theorem cut_face_outer {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (C : BoundaryCycle c) (D : CentralPatch.CentralPatchBoundary.Data c Q) (i : Fin D.size) :
    C.owner (ownerIndex C D i) ∈ (D.outsideFace i).val := by
  rw [D.outside_vertices, ownerIndex_eq]
  simp

theorem cut_face_inner {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : CentralPatch.CentralPatchBoundary.Data c Q) (i : Fin D.size) :
    D.vertex i ∈ (D.outsideFace i).val := by
  rw [D.outside_vertices]
  simp

section Actual

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}
variable (h : NormalizedCover c r) (root : InteriorVertex c)
variable (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
variable (hcard : 3 ≤ (originalBlock root).card)
variable (C : BoundaryCycle c) (hr : r < 1/2)
variable (D : CentralPatch.CentralPatchBoundary.Data c (originalBlock root)) (i : Fin D.size)

theorem cut_distinct : C.owner (ownerIndex C D i) ≠ D.vertex i := by
  intro he
  have hi := mem_interiorSites.mp (originalBlock_subset root (Finset.mem_inter.mp (D.vertex_mem i)).1)
  exact hi (he ▸ C.owner_boundary (ownerIndex C D i))

def innerStar := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.inner h root hroot hdeep hcard D i

def outerIndex : Fin (outerStar h C hr D i).length := Classical.choose
  (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.vertex_index (outerStar h C hr D i) (D.outsideFace i) trivial
    (cut_face_outer C D i) (cut_face_inner D i) (cut_distinct root C D i).symm)

theorem outerIndex_eq :
    (outerStar h C hr D i).vertex (outerIndex h root C hr D i) = D.vertex i :=
  Classical.choose_spec
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.vertex_index (outerStar h C hr D i) (D.outsideFace i) trivial
      (cut_face_outer C D i) (cut_face_inner D i) (cut_distinct root C D i).symm)

def innerIndex : Fin (innerStar h root hroot hdeep hcard D i).length := Classical.choose
  (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.vertex_index (innerStar h root hroot hdeep hcard D i) (D.outsideFace i)
    (D.outside_not_subset (originalBlock_subset root) i) (cut_face_inner D i)
    (cut_face_outer C D i) (cut_distinct root C D i))

theorem innerIndex_eq :
    (innerStar h root hroot hdeep hcard D i).vertex
      (innerIndex h root hroot hdeep hcard C D i) = C.owner (ownerIndex C D i) :=
  Classical.choose_spec
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.vertex_index (innerStar h root hroot hdeep hcard D i) (D.outsideFace i)
      (D.outside_not_subset (originalBlock_subset root) i) (cut_face_inner D i)
      (cut_face_outer C D i) (cut_distinct root C D i))

theorem outerIndex_internal :
    0 < (outerIndex h root C hr D i).val ∧
      (outerIndex h root C hr D i).val+1 < (outerStar h C hr D i).length := by
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.index_internal (outerStar h C hr D i)
  · rw [outerIndex_eq]
    intro he
    have hi := mem_interiorSites.mp (originalBlock_subset root (Finset.mem_inter.mp (D.vertex_mem i)).1)
    exact hi (he.symm ▸ C.owner_boundary (C.next (ownerIndex C D i)))
  · rw [outerIndex_eq]
    intro he
    have hi := mem_interiorSites.mp (originalBlock_subset root (Finset.mem_inter.mp (D.vertex_mem i)).1)
    exact hi (he.symm ▸ C.owner_boundary (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev C (ownerIndex C D i)))

theorem innerIndex_internal :
    0 < (innerIndex h root hroot hdeep hcard C D i).val ∧
      (innerIndex h root hroot hdeep hcard C D i).val+1 <
        (innerStar h root hroot hdeep hcard D i).length := by
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.index_internal (innerStar h root hroot hdeep hcard D i)
  · rw [innerIndex_eq]
    intro he
    have hi := mem_interiorSites.mp (originalBlock_subset root
      (Finset.mem_inter.mp (D.vertex_mem (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i))).1)
    exact hi (he ▸ C.owner_boundary (ownerIndex C D i))
  · rw [innerIndex_eq]
    intro he
    have hi := mem_interiorSites.mp (originalBlock_subset root
      (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size i))).1)
    exact hi (he ▸ C.owner_boundary (ownerIndex C D i))

/-- The cut is constructed from a selected genuine rim-supporting face.
Neither endpoint path, position, side assignment nor face order is an
assumption of this constructor. -/
def of_actual : Data c (fun f => ¬ f.val ⊆ originalBlock root) where
  outer := C.owner (ownerIndex C D i)
  inner := D.vertex i
  distinct := cut_distinct root C D i
  outerFirst := C.owner (C.next (ownerIndex C D i))
  outerLast := C.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev C (ownerIndex C D i))
  innerFirst := D.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i)
  innerLast := D.vertex (finRotate D.size i)
  outerStar := outerStar h C hr D i
  innerStar := innerStar h root hroot hdeep hcard D i
  outerCut := outerIndex h root C hr D i
  innerCut := innerIndex h root hroot hdeep hcard C D i
  outerCut_vertex := outerIndex_eq h root C hr D i
  innerCut_vertex := innerIndex_eq h root hroot hdeep hcard C D i
  outerCut_internal := outerIndex_internal h root C hr D i
  innerCut_internal := innerIndex_internal h root hroot hdeep hcard C D i
  outer_incident_allowed := by
    intro f hf hsub
    have hi := mem_interiorSites.mp (originalBlock_subset root (hsub hf))
    exact hi (C.owner_boundary (ownerIndex C D i))

end Actual


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut
