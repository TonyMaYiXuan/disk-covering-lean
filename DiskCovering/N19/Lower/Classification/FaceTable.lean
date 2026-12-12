module

public import DiskCovering.N19.Lower.Classification.PreparedGeometry
public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence
public import DiskCovering.Geometry.CentralPatch.CentralPatchRim
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
The `Model` face table is the image of the complete actual Voronoi
face family under its increasing three-label representative.  The total
witness function is the actual circumcenter formula.  Membership, completeness
and radii are proved against the same centers and original covering predicate.
-/

namespace DiskCovering.N19.Lower.Classification.FaceTable
open Geometry.Basic (SiteGeneralPosition circumcenter sqNorm)
open Geometry.Rod (orient)

open DiskCovering.N19.Lower.Classification.Model Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

def triple {m : ℕ} {centers : Fin m → Point} (f : VoronoiFace centers) : Face m :=
  (f.labels 0, f.labels 1, f.labels 2)

def actualFaces {m : ℕ} (centers : Fin m → Point) : Finset (Face m) :=
  Finset.univ.image (triple (centers := centers))

def witness {m : ℕ} (centers : Fin m → Point) (f : Face m) : Point :=
  circumcenter (centers f.1) (centers f.2.1) (centers f.2.2)

theorem witness_triple {m : ℕ} {centers : Fin m → Point} (f : VoronoiFace centers) :
    witness centers (triple f) = f.witness := rfl

theorem triple_ordered {m : ℕ} {centers : Fin m → Point} (f : VoronoiFace centers) :
    orderedFace (triple f) :=
  ⟨f.labels.strictMono (by decide), f.labels.strictMono (by decide)⟩

theorem triple_vertices {m : ℕ} {centers : Fin m → Point} (f : VoronoiFace centers) :
    faceVertices (triple f) = f.val := by
  ext i
  simpa only [faceVertices, triple, Finset.mem_insert, Finset.mem_singleton] using
    (f.mem_iff_labels i).symm

theorem triple_injective {m : ℕ} {centers : Fin m → Point} :
    Function.Injective (triple (centers := centers)) := by
  intro f g h
  apply Subtype.ext
  rw [← triple_vertices f, ← triple_vertices g, h]

theorem ordered_eq_of_vertices {m : ℕ} {f g : Face m}
    (hf : orderedFace f) (hg : orderedFace g) (hv : faceVertices f = faceVertices g) :
    f = g := by
  have h0 : f.1 = g.1 ∨ f.1 = g.2.1 ∨ f.1 = g.2.2 := by
    have hh : f.1 ∈ faceVertices g := by rw [← hv]; simp [faceVertices]
    simpa [faceVertices] using hh
  have h1 : f.2.1 = g.1 ∨ f.2.1 = g.2.1 ∨ f.2.1 = g.2.2 := by
    have hh : f.2.1 ∈ faceVertices g := by rw [← hv]; simp [faceVertices]
    simpa [faceVertices] using hh
  have h2 : f.2.2 = g.1 ∨ f.2.2 = g.2.1 ∨ f.2.2 = g.2.2 := by
    have hh : f.2.2 ∈ faceVertices g := by rw [← hv]; simp [faceVertices]
    simpa [faceVertices] using hh
  apply Prod.ext
  · apply Fin.ext
    rcases hf with ⟨hf₁, hf₂⟩
    rcases hg with ⟨hg₁, hg₂⟩
    omega
  · apply Prod.ext
    · apply Fin.ext
      rcases hf with ⟨hf₁, hf₂⟩
      rcases hg with ⟨hg₁, hg₂⟩
      omega
    · apply Fin.ext
      rcases hf with ⟨hf₁, hf₂⟩
      rcases hg with ⟨hg₁, hg₂⟩
      omega

theorem triple_eq_of_vertices {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) {t : Face m} (ht : orderedFace t)
    (hv : f.val = faceVertices t) : triple f = t :=
  ordered_eq_of_vertices (triple_ordered f) ht ((triple_vertices f).trans hv)

theorem actualFaces_ordered {m : ℕ} {centers : Fin m → Point}
    {t : Face m} (ht : t ∈ actualFaces centers) : orderedFace t := by
  obtain ⟨f, _hf, rfl⟩ := Finset.mem_image.mp ht
  exact triple_ordered f

theorem triple_nearest {m : ℕ} {centers : Fin m → Point} {ρ : ℝ}
    (hc : covers m centers ρ) (hgp : SiteGeneralPosition centers)
    (f : VoronoiFace centers) :
    nearestTripleAt centers ρ (triple f) (witness centers (triple f)) := by
  have hi := f.witness_mem hgp.no_three _ (f.labels_mem 0)
  have hj := f.witness_mem hgp.no_three _ (f.labels_mem 1)
  have hk := f.witness_mem hgp.no_three _ (f.labels_mem 2)
  have hw := (triple_voronoi_tie_is_trivalent_interior centers hgp.no_three
    hgp.no_four hgp.no_boundary_three
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)) hi hj hk).1
  refine ⟨?_, le_antisymm (hi.2 _) (hj.2 _),
    le_antisymm (hi.2 _) (hk.2 _), (Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) hc hgp.no_three (f.labels_mem 0), hi.2⟩
  simpa only [witness_triple, sqDist, sqNorm, sub_zero] using hw

theorem actualFaces_witness {m : ℕ} {centers : Fin m → Point} {ρ : ℝ}
    (hc : covers m centers ρ) (hgp : SiteGeneralPosition centers)
    {t : Face m} (ht : t ∈ actualFaces centers) :
    nearestTripleAt centers ρ t (witness centers t) := by
  obtain ⟨f, _hf, rfl⟩ := Finset.mem_image.mp ht
  exact triple_nearest hc hgp f

theorem actualFaces_complete {m : ℕ} {centers : Fin m → Point} {ρ : ℝ}
    (hc : covers m centers ρ) (hgp : SiteGeneralPosition centers)
    (t : Face m) (ht : orderedFace t) :
    t ∈ actualFaces centers ↔ ∃ w, nearestTripleAt centers ρ t w := by
  classical
  constructor
  · intro h
    exact ⟨witness centers t, actualFaces_witness hc hgp h⟩
  · rintro ⟨w, hnearest⟩
    have hab' : t.1 ≠ t.2.1 := ne_of_lt ht.1
    have hbc' : t.2.1 ≠ t.2.2 := ne_of_lt ht.2
    have hac' : t.1 ≠ t.2.2 := ne_of_lt (ht.1.trans ht.2)
    have hcard : (faceVertices t).card = 3 := by
      simp [faceVertices, hab', hbc', hac']
    let f : VoronoiFace centers := ⟨faceVertices t,
      (mem_voronoiFaces_iff centers _).mpr ⟨hcard, w, fun _ hi => hnearest.cell hi⟩⟩
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, triple_eq_of_vertices f ht rfl⟩

theorem canonicalFace_vertices {m : ℕ} (a b c : Fin m) :
    faceVertices (canonicalFace a b c) = {a, b, c} :=
  DiskCovering.N19.Lower.Classification.Model.canonicalFace_vertices a b c

theorem canonicalFace_ordered {m : ℕ} (a b c : Fin m)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    orderedFace (canonicalFace a b c) := by
  unfold orderedFace canonicalFace
  rcases lt_or_gt_of_ne hab with hab | hba <;>
    rcases lt_or_gt_of_ne hbc with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac with hac | hca
  all_goals simp only [min_def, max_def]
  all_goals split_ifs <;> omega

theorem canonicalFace_mem_of_actual {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) {a b c : Fin m}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hf : f.val = {a, b, c}) : canonicalFace a b c ∈ actualFaces centers := by
  apply Finset.mem_image.mpr
  refine ⟨f, Finset.mem_univ _, ?_⟩
  exact triple_eq_of_vertices f (canonicalFace_ordered a b c hab hbc hac)
    (hf.trans (canonicalFace_vertices a b c).symm)

/-- Sum transport along the injective increasing-label representation. -/
theorem sum_actualFaces {m : ℕ} {centers : Fin m → Point}
    {M : Type*} [AddCommMonoid M] (w : Face m → M) :
    (∑ t ∈ actualFaces centers, w t) = ∑ f : VoronoiFace centers, w (triple f) := by
  classical
  exact Finset.sum_image triple_injective.injOn

private theorem stepCoefficient_delta {m : ℕ} (a b u v : Fin m) (hab : a ≠ b) :
    stepCoefficient a b u v =
      (if (a, b) = (u, v) then (1 : ℤ) else 0) -
      (if (a, b) = (v, u) then (1 : ℤ) else 0) := by
  by_cases h₁ : a = u ∧ b = v
  · have h₂ : ¬ (a = v ∧ b = u) := by
      intro h
      exact hab (h₁.1.trans h.2.symm)
    simp only [stepCoefficient, Prod.mk.injEq, ite_eq_left h₁, ite_eq_right h₂]
    norm_num
  · by_cases h₂ : a = v ∧ b = u
    · simp only [stepCoefficient, Prod.mk.injEq, ite_eq_right h₁, ite_eq_left h₂]
      norm_num
    · simp only [stepCoefficient, Prod.mk.injEq, ite_eq_right h₁, ite_eq_right h₂]
      norm_num

private theorem stepCoefficient_swap {m : ℕ} (a b u v : Fin m) (hab : a ≠ b) :
    stepCoefficient b a u v = -stepCoefficient a b u v := by
  rw [stepCoefficient_delta b a u v hab.symm, stepCoefficient_delta a b u v hab]
  simp only [Prod.mk.injEq, and_comm]
  ring

private theorem triangle_steps {m : ℕ} (a b c u v : Fin m)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    stepCoefficient a b u v + stepCoefficient b c u v + stepCoefficient c a u v =
      (if (u, v) ∈ directedEdges (⟨a, b, c⟩ : Geometry.FiniteComplex.FiniteLinkEuler.Triangle (Fin m))
        then (1 : ℤ) else 0) -
      (if (v, u) ∈ directedEdges (⟨a, b, c⟩ : Geometry.FiniteComplex.FiniteLinkEuler.Triangle (Fin m))
        then (1 : ℤ) else 0) := by
  classical
  let s := directedEdges (⟨a, b, c⟩ : Geometry.FiniteComplex.FiniteLinkEuler.Triangle (Fin m))
  have hs : (∑ e ∈ s, stepCoefficient e.1 e.2 u v) =
      stepCoefficient a b u v + stepCoefficient b c u v + stepCoefficient c a u v := by
    simp [s, directedEdges, Prod.mk.injEq, hab, hbc, hca,
      Ne.symm hab, Ne.symm hca, add_assoc]
  rw [← hs]
  calc
    _ = ∑ e ∈ s, ((if e = (u, v) then (1 : ℤ) else 0) -
        (if e = (v, u) then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro e he
      have hne : e.1 ≠ e.2 := by
        simp only [s, directedEdges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hab
        · exact hbc
        · exact hca
      exact stepCoefficient_delta e.1 e.2 u v hne
    _ = _ := by rw [Finset.sum_sub_distrib]; simp [s]

/-- Exact sign transport: increasing label order is distinct from physical
orientation, and the two definitions account for the same transposition. -/
theorem ccw_triple {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (u v : Fin m) :
    ccwFaceCoefficient centers (triple f) u v =
      (if (u, v) ∈ directedEdges (positiveTriangle f) then (1 : ℤ) else 0) -
      (if (v, u) ∈ directedEdges (positiveTriangle f) then (1 : ℤ) else 0) := by
  have h01 : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
  have h12 : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have h20 : f.labels 2 ≠ f.labels 0 := f.labels.injective.ne (by decide)
  have hsame : orientation (centers (f.labels 0)) (centers (f.labels 1))
      (centers (f.labels 2)) =
      orient (centers (f.labels 0)) (centers (f.labels 1)) (centers (f.labels 2)) := rfl
  by_cases hpos : 0 < orient (centers (f.labels 0))
      (centers (f.labels 1)) (centers (f.labels 2))
  · simpa only [ccwFaceCoefficient, triple, hsame, positiveTriangle, ite_eq_left hpos] using
      triangle_steps (f.labels 0) (f.labels 1) (f.labels 2) u v h01 h12 h20
  · have h := triangle_steps (f.labels 0) (f.labels 2) (f.labels 1) u v
      h20.symm h12.symm h01.symm
    rw [stepCoefficient_swap (f.labels 2) (f.labels 0) u v h20,
      stepCoefficient_swap (f.labels 1) (f.labels 2) u v h12,
      stepCoefficient_swap (f.labels 0) (f.labels 1) u v h01] at h
    simp only [ccwFaceCoefficient, triple, hsame, positiveTriangle, ite_eq_right hpos]
    linarith

theorem allInternal_triple_iff {B I : ℕ} {centers : Fin (B + I) → Point}
    (hinterior : ∀ i, i ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers ↔ B ≤ i.val)
    (f : VoronoiFace centers) :
    allInternal (triple f) ↔ f.val ⊆ Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers := by
  constructor
  · rintro ⟨ha, hb, hc⟩ i hi
    rcases (f.mem_iff_labels i).mp hi with rfl | rfl | rfl
    · exact (hinterior _).mpr ha
    · exact (hinterior _).mpr hb
    · exact (hinterior _).mpr hc
  · intro hf
    exact ⟨(hinterior _).mp (hf (f.labels_mem 0)),
      (hinterior _).mp (hf (f.labels_mem 1)),
      (hinterior _).mp (hf (f.labels_mem 2))⟩

theorem innerFaces_image {B I : ℕ} {centers : Fin (B + I) → Point}
    (hinterior : ∀ i, i ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers ↔ B ≤ i.val) :
    innerFaces (actualFaces centers) =
      (Geometry.CentralPatch.CentralPatchBoundary.faces centers (Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers)).image
        triple := by
  classical
  unfold innerFaces actualFaces
  rw [Finset.filter_image]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Geometry.CentralPatch.CentralPatchBoundary.faces, allInternal_triple_iff hinterior f]

theorem sum_innerFaces {B I : ℕ} {centers : Fin (B + I) → Point}
    (hinterior : ∀ i, i ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers ↔ B ≤ i.val)
    {M : Type*} [AddCommMonoid M] (w : Face (B + I) → M) :
    (∑ t ∈ innerFaces (actualFaces centers), w t) =
      ∑ f ∈ Geometry.CentralPatch.CentralPatchBoundary.faces centers (Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers),
        w (triple f) := by
  rw [innerFaces_image hinterior]
  exact Finset.sum_image triple_injective.injOn

/-- A surviving actual III rim edge has integer incidence +1 in the
interface's full actual III table.  The actual directed face identity is
preserved all the way to `ccwFaceCoefficient`. -/
theorem inner_rim_coefficient {B I : ℕ} {centers : Fin (B + I) → Point} {ρ : ℝ}
    (h : Geometry.Radial.RadialNormalization.NormalizedCover centers ρ)
    (hinterior : ∀ i, i ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers ↔ B ≤ i.val)
    {u v : Fin (B + I)}
    (he : (u, v) ∈ Geometry.CentralPatch.CentralPatchBoundary.rim centers
      (Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers)) :
    (∑ t ∈ innerFaces (actualFaces centers), ccwFaceCoefficient centers t u v) = 1 := by
  classical
  rw [sum_innerFaces hinterior]
  simp_rw [ccw_triple]
  let fs := Geometry.CentralPatch.CentralPatchBoundary.faces centers (Geometry.Rod.TwoLayerBoundaryCount.interiorSites centers)
  let pos := fs.filter (fun f => (u, v) ∈ directedEdges (positiveTriangle f))
  let neg := fs.filter (fun f => (v, u) ∈ directedEdges (positiveTriangle f))
  have he' := Finset.mem_filter.mp he
  obtain ⟨f, hf, hfe⟩ := Finset.mem_biUnion.mp he'.1
  have hpos : pos = {f} := by
    ext g
    simp only [pos, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hg
      exact directed_edge_unique h g f (u, v) hg.2 hfe
    · intro hg
      subst g
      exact ⟨hf, hfe⟩
  have hneg : neg = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    exact he'.2 (Finset.mem_biUnion.mpr ⟨g, hg'.1, hg'.2⟩)
  have hp : (∑ f ∈ fs, if (u, v) ∈ directedEdges (positiveTriangle f)
      then (1 : ℤ) else 0) = pos.card := by simp [pos]
  have hn : (∑ f ∈ fs, if (v, u) ∈ directedEdges (positiveTriangle f)
      then (1 : ℤ) else 0) = neg.card := by simp [neg]
  change (∑ f ∈ fs, ((if (u, v) ∈ directedEdges (positiveTriangle f) then (1 : ℤ) else 0) -
    (if (v, u) ∈ directedEdges (positiveTriangle f) then (1 : ℤ) else 0))) = 1
  rw [Finset.sum_sub_distrib, hp, hn, hpos, hneg]
  norm_num

theorem canonicalEdge_eq_iff {m : ℕ} (a b u v : Fin m) :
    canonicalEdge a b = canonicalEdge u v ↔
      (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  unfold canonicalEdge
  split_ifs <;> simp only [Prod.mk.injEq]
  all_goals constructor <;> intro h <;> omega

theorem canonicalEdge_mem_faceEdges {m : ℕ} {t : Face m}
    (ht : orderedFace t) {a b : Fin m} (hab : a ≠ b) :
    canonicalEdge a b ∈ faceEdges t ↔ a ∈ faceVertices t ∧ b ∈ faceVertices t := by
  simp only [faceEdges, Finset.mem_insert, Finset.mem_singleton,
    canonicalEdge_eq_iff, faceVertices]
  aesop

/-- The numbered table's multiplicity is the cardinal of the SAME original
Voronoi pair-face family. -/
theorem edgeCount_canonical {m : ℕ} (centers : Fin m → Point)
    {a b : Fin m} (hab : a ≠ b) :
    edgeCount (actualFaces centers) (canonicalEdge a b) =
      (voronoiPairFaces centers a b).card := by
  classical
  let fs := (Finset.univ : Finset (VoronoiFace centers)).filter
    (fun f => a ∈ f.val ∧ b ∈ f.val)
  have hfilter : (Finset.univ : Finset (VoronoiFace centers)).filter
      (fun f => canonicalEdge a b ∈ faceEdges (triple f)) = fs := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fs,
      canonicalEdge_mem_faceEdges (triple_ordered f) hab, triple_vertices]
  have himage : fs.image Subtype.val = voronoiPairFaces centers a b := by
    ext s
    constructor
    · intro hs
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨f.property, (Finset.mem_filter.mp hf).2⟩
    · intro hs
      have hh := Finset.mem_filter.mp hs
      exact Finset.mem_image.mpr ⟨⟨s, hh.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩, rfl⟩
  unfold edgeCount actualFaces
  rw [Finset.filter_image, Finset.card_image_of_injective _ triple_injective, hfilter,
    ← himage, Finset.card_image_of_injective _ Subtype.val_injective]

theorem edgeCount_canonical_of_adjacent {m : ℕ} {centers : Fin m → Point} {ρ : ℝ}
    (P : Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle centers)
    (h : Geometry.Radial.RadialNormalization.NormalizedCover centers ρ) (hρ : ρ < 1 / 2)
    {a b : Fin m} (hadj : VoronoiAdjacent centers a b) :
    edgeCount (actualFaces centers) (canonicalEdge a b) =
      if ({a, b} : Finset (Fin m)) ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges P) then 1 else 2 := by
  rw [edgeCount_canonical centers hadj.1]
  have he : ({a, b} : Finset (Fin m)) ∈ voronoiEdges centers :=
    (pair_mem_voronoiEdges_iff centers a b).mpr hadj
  have hc := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_incidence P) h hρ {a, b} he
  simpa [voronoiPairFaces, Finset.insert_subset_iff, Finset.singleton_subset_iff] using hc

theorem edgeCount_canonical_of_not_adjacent {m : ℕ} {centers : Fin m → Point}
    {a b : Fin m} (hab : a ≠ b) (hadj : ¬ VoronoiAdjacent centers a b) :
    edgeCount (actualFaces centers) (canonicalEdge a b) = 0 := by
  rw [edgeCount_canonical centers hab, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have hh := Finset.mem_filter.mp hs
  obtain ⟨_hcard, w, hw⟩ := (mem_voronoiFaces_iff centers s).mp hh.1
  exact hadj ⟨hab, w, hw a hh.2.1, hw b hh.2.2⟩

theorem edgeCount_canonical_boundary {m : ℕ} {centers : Fin m → Point} {ρ : ℝ}
    (P : Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle centers)
    (h : Geometry.Radial.RadialNormalization.NormalizedCover centers ρ) (hρ : ρ < 1 / 2)
    {a b : Fin m} (_hab : a ≠ b)
    (he : ({a, b} : Finset (Fin m)) ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges P)) :
    edgeCount (actualFaces centers) (canonicalEdge a b) = 1 := by
  have hedges := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_subset P) (by have := P.seven_le_count h hρ; omega) he
  have hadj := (pair_mem_voronoiEdges_iff centers a b).mp hedges
  rw [edgeCount_canonical_of_adjacent P h hρ hadj, ite_eq_left he]

theorem edgeCount_canonical_other {m : ℕ} {centers : Fin m → Point} {ρ : ℝ}
    (P : Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle centers)
    (h : Geometry.Radial.RadialNormalization.NormalizedCover centers ρ) (hρ : ρ < 1 / 2)
    {a b : Fin m} (hab : a ≠ b)
    (he : ({a, b} : Finset (Fin m)) ∉ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges P)) :
    edgeCount (actualFaces centers) (canonicalEdge a b) = 0 ∨
      edgeCount (actualFaces centers) (canonicalEdge a b) = 2 := by
  by_cases hadj : VoronoiAdjacent centers a b
  · exact Or.inr (by rw [edgeCount_canonical_of_adjacent P h hρ hadj, ite_eq_right he])
  · exact Or.inl (edgeCount_canonical_of_not_adjacent hab hadj)

/-- A zero supporting slice of a convex hull is generated by the zero
vertices.  The proof uses convexity itself, including zero-weight endpoints,
and therefore does not require a chosen list of barycentric coordinates. -/
private theorem affine_zero_face (s : Set Point) (L : Point → ℝ)
    (hcomb : ∀ (x y : Point) (a b : ℝ), a + b = 1 →
      L (a • x + b • y) = a * L x + b * L y)
    (hS : ∀ x ∈ s, 0 ≤ L x) :
    ∀ x ∈ convexHull ℝ s,
      0 ≤ L x ∧ (L x = 0 → x ∈ convexHull ℝ (s ∩ {p | L p = 0})) := by
  let Z := convexHull ℝ (s ∩ {p | L p = 0})
  let T : Set Point := {x | 0 ≤ L x ∧ (L x = 0 → x ∈ Z)}
  have hsub : s ⊆ T := by
    intro x hx
    refine ⟨hS x hx, ?_⟩
    intro hz
    exact subset_convexHull ℝ _ ⟨hx, hz⟩
  have hconvex : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [hcomb x y a b hab]
      exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · intro hz
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        have hy0 : L y = 0 := by simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hz
        simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hy.2 hy0
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        have hx0 : L x = 0 := by simpa only [ha1, hb0, zero_smul, one_smul, add_zero] using hz
        simpa only [ha1, hb0, zero_smul, one_smul, add_zero] using hx.2 hx0
      have hsum : a * L x + b * L y = 0 := by rwa [hcomb x y a b hab] at hz
      have hax : a * L x = 0 := by
        linarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      have hby : b * L y = 0 := by
        linarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      have hx0 : L x = 0 := (mul_eq_zero.mp hax).resolve_left ha0
      have hy0 : L y = 0 := (mul_eq_zero.mp hby).resolve_left hb0
      exact (convex_convexHull ℝ _) (hx.2 hx0) (hy.2 hy0) ha hb hab
  exact convexHull_min hsub hconvex

private def power {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (p : Point) : ℝ :=
  sqDist f.witness p - sqDist f.witness (centers (f.labels 0))

private theorem power_nonneg {m : ℕ} {centers : Fin m → Point}
    (hgp : SiteGeneralPosition centers) (f : VoronoiFace centers) (i : Fin m) :
    0 ≤ power f (centers i) :=
  sub_nonneg.mpr ((f.witness_mem hgp.no_three _ (f.labels_mem 0)).2 i)

private theorem power_zero_iff {m : ℕ} {centers : Fin m → Point}
    (hgp : SiteGeneralPosition centers) (f : VoronoiFace centers) (i : Fin m) :
    power f (centers i) = 0 ↔ i ∈ f.val := by
  have hfirst := f.witness_mem hgp.no_three _ (f.labels_mem 0)
  constructor
  · intro hi
    have heq : sqDist f.witness (centers i) =
        sqDist f.witness (centers (f.labels 0)) := sub_eq_zero.mp hi
    apply (f.owners_iff hgp.no_three hgp.no_four hgp.no_boundary_three i).mp
    refine ⟨hfirst.1, ?_⟩
    intro j
    rw [heq]
    exact hfirst.2 j
  · intro hi
    have hcell := f.witness_mem hgp.no_three i hi
    exact sub_eq_zero.mpr (le_antisymm (hcell.2 _) (hfirst.2 _))

/-- Empty circumcircle powers differ by an affine function.  Its zero
slice is exactly the shared labels, because actual owners are trivalent. -/
theorem actual_hull_intersection {m : ℕ} {centers : Fin m → Point}
    (hgp : SiteGeneralPosition centers) (f g : VoronoiFace centers) :
    convexHull ℝ (centers '' (f.val : Set (Fin m))) ∩
        convexHull ℝ (centers '' (g.val : Set (Fin m))) =
      convexHull ℝ (centers '' ((f.val ∩ g.val : Finset (Fin m)) : Set (Fin m))) := by
  let L : Point → ℝ := fun p => power g p - power f p
  let α := 2 * (f.witness.1 - g.witness.1)
  let β := 2 * (f.witness.2 - g.witness.2)
  let γ := L (0, 0)
  have hformula (p : Point) : L p = α * p.1 + β * p.2 + γ := by
    dsimp [L, α, β, γ, power, sqDist]
    ring
  have hcomb (x y : Point) (a b : ℝ) (hab : a + b = 1) :
      L (a • x + b • y) = a * L x + b * L y := by
    rw [hformula (a • x + b • y), hformula x, hformula y]
    change α * (a * x.1 + b * y.1) + β * (a * x.2 + b * y.2) + γ =
      a * (α * x.1 + β * x.2 + γ) + b * (α * y.1 + β * y.2 + γ)
    linear_combination -γ * hab
  have hF : ∀ p ∈ centers '' (f.val : Set (Fin m)), 0 ≤ L p := by
    rintro p ⟨i, hi, rfl⟩
    change 0 ≤ power g (centers i) - power f (centers i)
    rw [(power_zero_iff hgp f i).mpr hi, sub_zero]
    exact power_nonneg hgp g i
  have hG : ∀ p ∈ centers '' (g.val : Set (Fin m)), 0 ≤ -L p := by
    rintro p ⟨i, hi, rfl⟩
    change 0 ≤ -(power g (centers i) - power f (centers i))
    rw [(power_zero_iff hgp g i).mpr hi]
    simpa only [zero_sub, neg_neg] using power_nonneg hgp f i
  have hcombNeg (x y : Point) (a b : ℝ) (hab : a + b = 1) :
      -L (a • x + b • y) = a * -L x + b * -L y := by
    rw [hcomb x y a b hab]
    ring
  have hslice : (centers '' (f.val : Set (Fin m))) ∩ {p | L p = 0} =
      centers '' ((f.val ∩ g.val : Finset (Fin m)) : Set (Fin m)) := by
    ext p
    constructor
    · rintro ⟨⟨i, hif, rfl⟩, hL⟩
      have hpf := (power_zero_iff hgp f i).mpr hif
      have hpg : power g (centers i) = 0 := by
        change power g (centers i) - power f (centers i) = 0 at hL
        rw [hpf, sub_zero] at hL
        exact hL
      exact ⟨i, Finset.mem_inter.mpr ⟨hif, (power_zero_iff hgp g i).mp hpg⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have his := Finset.mem_inter.mp hi
      refine ⟨⟨i, his.1, rfl⟩, ?_⟩
      change power g (centers i) - power f (centers i) = 0
      rw [(power_zero_iff hgp f i).mpr his.1, (power_zero_iff hgp g i).mpr his.2]
      ring
  ext p
  constructor
  · rintro ⟨hpf, hpg⟩
    have hf := affine_zero_face _ L hcomb hF p hpf
    have hg := affine_zero_face _ (fun q => -L q) hcombNeg hG p hpg
    have hz : L p = 0 := by linarith [hf.1, hg.1]
    have hp := hf.2 hz
    rwa [hslice] at hp
  · intro hp
    constructor
    · apply convexHull_mono (s := centers '' ((f.val ∩ g.val : Finset (Fin m)) : Set (Fin m)))
        (t := centers '' (f.val : Set (Fin m))) ?_ hp
      rintro q ⟨i, hi, rfl⟩
      exact ⟨i, (Finset.mem_inter.mp hi).1, rfl⟩
    · apply convexHull_mono (s := centers '' ((f.val ∩ g.val : Finset (Fin m)) : Set (Fin m)))
        (t := centers '' (g.val : Set (Fin m))) ?_ hp
      rintro q ⟨i, hi, rfl⟩
      exact ⟨i, (Finset.mem_inter.mp hi).2, rfl⟩

theorem actualFaces_intersections {m : ℕ} {centers : Fin m → Point}
    (hgp : SiteGeneralPosition centers) {f g : Face m}
    (hf : f ∈ actualFaces centers) (hg : g ∈ actualFaces centers) :
    faceHull centers f ∩ faceHull centers g =
      vertexHull centers (faceVertices f ∩ faceVertices g) := by
  obtain ⟨f, _hf, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨g, _hg, rfl⟩ := Finset.mem_image.mp hg
  simpa only [faceHull, vertexHull, triple_vertices] using actual_hull_intersection hgp f g

end
end DiskCovering.N19.Lower.Classification.FaceTable
