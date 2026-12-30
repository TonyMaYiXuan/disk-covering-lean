module

public import DiskCovering.N11.Lower.Classification.WeakCensusInput
public import DiskCovering.N11.Lower.Classification.VoronoiReduction
public import DiskCovering.Geometry.UnitDiskVoronoi.Faces

@[expose] public section

/-!
The finite face table used by the geometry exit is extracted from the actual clipped
Voronoi diagram.  Rows are the increasing labels of genuine triple-owner
points; no supplied census table or topology checker is used here.
-/
namespace DiskCovering.N11.Lower.Classification.GeometryFaces11
open Geometry.Basic (length sqNorm vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.WeakCensus11
open DiskCovering.N11.Lower.Classification.Classification11

noncomputable section

abbrev GeometricFace11 (centers : Fin 11 → Point) :=
  Geometry.UnitDiskVoronoi.VoronoiFace centers

noncomputable def faceEnumeration11 (centers : Fin 11 → Point) :
    Fin (Geometry.UnitDiskVoronoi.voronoiFaces centers).card ≃
      GeometricFace11 centers :=
  (Finset.equivFinOfCardEq (s := Geometry.UnitDiskVoronoi.voronoiFaces centers)
    rfl).symm

def faceRow11 {centers : Fin 11 → Point} (f : GeometricFace11 centers) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.Face :=
  ((f.labels 0).val, (f.labels 1).val, (f.labels 2).val)

theorem faceRow11_valid {centers : Fin 11 → Point}
    (f : GeometricFace11 centers) :
    (faceRow11 f).1 < (faceRow11 f).2.1 ∧
      (faceRow11 f).2.1 < (faceRow11 f).2.2 ∧
      (faceRow11 f).2.2 < 11 := by
  exact ⟨f.labels.lt_iff_lt.mpr (by decide),
    f.labels.lt_iff_lt.mpr (by decide), (f.labels 2).isLt⟩

private def faceLexLE (f g : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) : Prop :=
  f.1 < g.1 ∨
    (f.1 = g.1 ∧ (f.2.1 < g.2.1 ∨
      (f.2.1 = g.2.1 ∧ f.2.2 ≤ g.2.2)))

private instance (f g : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) : Decidable (faceLexLE f g) := by
  unfold faceLexLE
  infer_instance

private theorem faceLE_eq_decide_lex (f g : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) :
    faceLE f g = decide (faceLexLE f g) := by
  apply Bool.eq_iff_iff.mpr
  simp only [faceLE, compareFace, Nat.compare_eq_ite_lt,
    decide_eq_true_eq]
  split_ifs <;> simp_all [faceLexLE] <;> omega

private theorem orderedFace_eq_self_of_strict
    {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    orderedFace a b c = (a, b, c) := by
  have hpair : ([a, b, c] : List ℕ).Pairwise (· ≤ ·) := by
    simp [hab.le, hbc.le, hab.le.trans hbc.le]
  simp [orderedFace, List.mergeSort_eq_self (· ≤ ·) hpair]

private theorem orderedFace_eq_self_of_valid
    (f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (h : f.1 < f.2.1 ∧ f.2.1 < f.2.2) :
    orderedFace f.1 f.2.1 f.2.2 = f := by
  rcases f with ⟨a, b, c⟩
  exact orderedFace_eq_self_of_strict h.1 h.2

private theorem faceLexLE_trans {f g h : DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    (hfg : faceLexLE f g) (hgh : faceLexLE g h) : faceLexLE f h := by
  unfold faceLexLE at *
  omega

private theorem faceLexLE_total (f g : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) :
    faceLexLE f g ∨ faceLexLE g f := by
  unfold faceLexLE
  omega

private theorem faceLE_trans (f g h : DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (hfg : faceLE f g = true) (hgh : faceLE g h = true) :
    faceLE f h = true := by
  have hfg' : faceLexLE f g := by
    apply of_decide_eq_true
    rw [← faceLE_eq_decide_lex]
    exact hfg
  have hgh' : faceLexLE g h := by
    apply of_decide_eq_true
    rw [← faceLE_eq_decide_lex]
    exact hgh
  rw [faceLE_eq_decide_lex, decide_eq_true_eq]
  exact faceLexLE_trans hfg' hgh'

private theorem faceLE_total (f g : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) :
    (faceLE f g || faceLE g f) = true := by
  rcases faceLexLE_total f g with hfg | hgf
  · have hfg' : faceLE f g = true := by
      rw [faceLE_eq_decide_lex, decide_eq_true_eq]
      exact hfg
    simp [hfg']
  · have hgf' : faceLE g f = true := by
      rw [faceLE_eq_decide_lex, decide_eq_true_eq]
      exact hgf
    simp [hgf']

theorem faceRow11_injective {centers : Fin 11 → Point} :
    Function.Injective (faceRow11 (centers := centers)) := by
  intro f g hfg
  have h0 : f.labels 0 = g.labels 0 := Fin.ext
    (congrArg (fun t : DiskCovering.N11.Lower.Classification.WeakCensus11.Face => t.1) hfg)
  have h1 : f.labels 1 = g.labels 1 := Fin.ext
    (congrArg (fun t : DiskCovering.N11.Lower.Classification.WeakCensus11.Face => t.2.1) hfg)
  have h2 : f.labels 2 = g.labels 2 := Fin.ext
    (congrArg (fun t : DiskCovering.N11.Lower.Classification.WeakCensus11.Face => t.2.2) hfg)
  apply Subtype.ext
  ext i
  rw [f.mem_iff_labels, g.mem_iff_labels, h0, h1, h2]

def faceRowAt11 (centers : Fin 11 → Point)
    (k : Fin (Geometry.UnitDiskVoronoi.voronoiFaces centers).card) :
      DiskCovering.N11.Lower.Classification.WeakCensus11.Face :=
  faceRow11 (faceEnumeration11 centers k)

def faceRows11 (centers : Fin 11 → Point) : List DiskCovering.N11.Lower.Classification.WeakCensus11.Face :=
  List.ofFn (faceRowAt11 centers)

@[simp] theorem faceRows11_length (centers : Fin 11 → Point) :
    (faceRows11 centers).length =
      (Geometry.UnitDiskVoronoi.voronoiFaces centers).card := by
  simp [faceRows11]

theorem faceRows11_nodup (centers : Fin 11 → Point) :
    (faceRows11 centers).Nodup := by
  apply List.nodup_ofFn_ofInjective
  exact faceRow11_injective.comp (faceEnumeration11 centers).injective

theorem faceRows11_valid (centers : Fin 11 → Point) :
    ∀ f ∈ faceRows11 centers,
      f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11 := by
  intro f hf
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hf
  rw [← hk]
  exact faceRow11_valid (faceEnumeration11 centers k)

private theorem faceRows11_map_ordered (centers : Fin 11 → Point) :
    (faceRows11 centers).map
        (fun f => orderedFace f.1 f.2.1 f.2.2) = faceRows11 centers := by
  calc
    (faceRows11 centers).map
        (fun f => orderedFace f.1 f.2.1 f.2.2) =
        (faceRows11 centers).map id := by
      apply List.map_congr_left
      intro f hf
      simpa using orderedFace_eq_self_of_valid f
        ⟨(faceRows11_valid centers f hf).1,
          (faceRows11_valid centers f hf).2.1⟩
    _ = faceRows11 centers := by simp

/-- Canonical row order used by the public weak-record contract. -/
def canonicalFaceRows11 (centers : Fin 11 → Point) : List DiskCovering.N11.Lower.Classification.WeakCensus11.Face :=
  canonicalFaces (faceRows11 centers)

theorem canonicalFaceRows11_eq_sort (centers : Fin 11 → Point) :
    canonicalFaceRows11 centers = (faceRows11 centers).mergeSort faceLE := by
  simp only [canonicalFaceRows11, canonicalFaces, faceRows11_map_ordered]

theorem canonicalFaceRows11_canonical (centers : Fin 11 → Point) :
    canonicalFaceRows11 centers = canonicalFaces (canonicalFaceRows11 centers) := by
  rw [canonicalFaceRows11_eq_sort]
  let sorted := (faceRows11 centers).mergeSort faceLE
  have hvalid : ∀ f ∈ sorted,
      f.1 < f.2.1 ∧ f.2.1 < f.2.2 := by
    intro f hf
    have hf' : f ∈ faceRows11 centers := by
      simpa [sorted] using hf
    exact ⟨(faceRows11_valid centers f hf').1,
      (faceRows11_valid centers f hf').2.1⟩
  have hmap : sorted.map (fun f => orderedFace f.1 f.2.1 f.2.2) = sorted := by
    calc
      sorted.map (fun f => orderedFace f.1 f.2.1 f.2.2) = sorted.map id := by
        apply List.map_congr_left
        intro f hf
        simpa using orderedFace_eq_self_of_valid f (hvalid f hf)
      _ = sorted := by simp
  have hsorted : sorted.Pairwise (fun f g => faceLE f g = true) := by
    dsimp [sorted]
    exact List.pairwise_mergeSort faceLE_trans faceLE_total _
  change sorted = canonicalFaces sorted
  rw [canonicalFaces, hmap, List.mergeSort_of_pairwise hsorted]

theorem canonicalFaceRows11_nodup (centers : Fin 11 → Point) :
    (canonicalFaceRows11 centers).Nodup := by
  rw [canonicalFaceRows11_eq_sort]
  exact List.nodup_mergeSort.mpr (faceRows11_nodup centers)

theorem canonicalFaceRows11_valid (centers : Fin 11 → Point) :
    ∀ f ∈ canonicalFaceRows11 centers,
      f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11 := by
  intro f hf
  rw [canonicalFaceRows11_eq_sort] at hf
  exact faceRows11_valid centers f (by simpa using hf)

@[simp] theorem canonicalFaceRows11_length (centers : Fin 11 → Point) :
    (canonicalFaceRows11 centers).length =
      (Geometry.UnitDiskVoronoi.voronoiFaces centers).card := by
  rw [canonicalFaceRows11_eq_sort]
  simp

theorem canonicalFaceRow_has_geometricFace11
    (centers : Fin 11 → Point)
    (k : Fin (canonicalFaceRows11 centers).length) :
    ∃ f : GeometricFace11 centers,
      faceRow11 f = (canonicalFaceRows11 centers).get k := by
  let row : DiskCovering.N11.Lower.Classification.WeakCensus11.Face := (canonicalFaceRows11 centers).get k
  have hk : row ∈ canonicalFaceRows11 centers := by
    dsimp [row]
    exact List.get_mem _ _
  have hkSort : row ∈ (faceRows11 centers).mergeSort faceLE := by
    simpa only [canonicalFaceRows11_eq_sort] using hk
  have hkRaw : row ∈ faceRows11 centers := by simpa using hkSort
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hkRaw
  exact ⟨faceEnumeration11 centers j, by
    simpa [row, faceRowAt11] using hj⟩

noncomputable def canonicalGeometricFaceAt11
    (centers : Fin 11 → Point)
    (k : Fin (canonicalFaceRows11 centers).length) : GeometricFace11 centers :=
  Classical.choose (canonicalFaceRow_has_geometricFace11 centers k)

theorem canonicalGeometricFaceAt11_row
    (centers : Fin 11 → Point)
    (k : Fin (canonicalFaceRows11 centers).length) :
    faceRow11 (canonicalGeometricFaceAt11 centers k) =
      (canonicalFaceRows11 centers).get k :=
  Classical.choose_spec (canonicalFaceRow_has_geometricFace11 centers k)

noncomputable def canonicalFaceWitnessAt11
    (centers : Fin 11 → Point)
    (k : Fin (canonicalFaceRows11 centers).length) : Point :=
  (canonicalGeometricFaceAt11 centers k).witness

theorem canonicalFaceWitnessAt11_cells
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    (k : Fin (canonicalFaceRows11 centers).length) :
    ∀ i ∈ (canonicalGeometricFaceAt11 centers k).val,
      VoronoiCell centers i (canonicalFaceWitnessAt11 centers k) := by
  intro i hi
  exact (canonicalGeometricFaceAt11 centers k).witness_mem hgp.2.1 i hi

theorem canonicalFaceWitnessAt11_rods
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ)
    (hgp : GeneralPosition11 centers)
    (k : Fin (canonicalFaceRows11 centers).length) :
    sqNorm (canonicalFaceWitnessAt11 centers k) < 1 ∧
      ∀ i ∈ (canonicalGeometricFaceAt11 centers k).val,
        length (vsub (canonicalFaceWitnessAt11 centers k) (centers i)) ≤ ρ := by
  exact (canonicalGeometricFaceAt11 centers k).witness_rods hcover
    hgp.2.1 hgp.2.2.1 hgp.2.2.2

theorem canonicalFaceRow_mem_iff
    (centers : Fin 11 → Point)
    (k : Fin (canonicalFaceRows11 centers).length)
    (i : Fin 11) :
    i.val ∈ faceVertices ((canonicalFaceRows11 centers).get k) ↔
      i ∈ (canonicalGeometricFaceAt11 centers k).val := by
  rw [← canonicalGeometricFaceAt11_row centers k,
    (canonicalGeometricFaceAt11 centers k).mem_iff_labels]
  simp [faceRow11, faceVertices, Fin.ext_iff]

theorem mem_canonicalFaceRows11_iff
    (centers : Fin 11 → Point) (row : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) :
    row ∈ canonicalFaceRows11 centers ↔
      ∃ f : GeometricFace11 centers, faceRow11 f = row := by
  constructor
  · intro hrow
    have hsort : row ∈ (faceRows11 centers).mergeSort faceLE := by
      simpa only [canonicalFaceRows11_eq_sort] using hrow
    have hraw : row ∈ faceRows11 centers := by simpa using hsort
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hraw
    exact ⟨faceEnumeration11 centers k, by
      simpa [faceRowAt11] using hk⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨k, hk⟩ := (faceEnumeration11 centers).surjective f
    have hraw : faceRow11 f ∈ faceRows11 centers := by
      apply List.mem_ofFn.mpr
      exact ⟨k, by simp [faceRowAt11, hk]⟩
    rw [canonicalFaceRows11_eq_sort]
    simpa using hraw

/-- CaseData shell whose faces are exactly the canonical actual Voronoi
triple rows.  The boundary and interior counts are supplied by the boundary
cycle construction; orbit metadata is irrelevant to the geometry exit. -/
def geometricCaseData11 (centers : Fin 11 → Point) (B I : ℕ) :
    Residual.ResidualGeometry.CaseData :=
  ⟨B, I, 0, canonicalFaceRows11 centers⟩

@[simp] theorem geometricCaseData11_boundaryCount
    (centers : Fin 11 → Point) (B I : ℕ) :
    (geometricCaseData11 centers B I).boundaryCount = B := rfl

@[simp] theorem geometricCaseData11_interiorCount
    (centers : Fin 11 → Point) (B I : ℕ) :
    (geometricCaseData11 centers B I).interiorCount = I := rfl

@[simp] theorem geometricCaseData11_faces
    (centers : Fin 11 → Point) (B I : ℕ) :
    (geometricCaseData11 centers B I).faces = canonicalFaceRows11 centers := rfl

theorem geometricCaseData11_faces_canonical
    (centers : Fin 11 → Point) (B I : ℕ) :
    (geometricCaseData11 centers B I).faces =
      canonicalFaces (geometricCaseData11 centers B I).faces :=
  canonicalFaceRows11_canonical centers

theorem geometricCaseData11_faces_nodup
    (centers : Fin 11 → Point) (B I : ℕ) :
    (geometricCaseData11 centers B I).faces.Nodup :=
  canonicalFaceRows11_nodup centers

theorem geometricCaseData11_faces_valid
    (centers : Fin 11 → Point) (B I : ℕ) :
    ∀ f ∈ (geometricCaseData11 centers B I).faces,
      f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11 :=
  canonicalFaceRows11_valid centers

noncomputable def faceWitnessAt11 (centers : Fin 11 → Point)
    (k : Fin (Geometry.UnitDiskVoronoi.voronoiFaces centers).card) : Point :=
  (faceEnumeration11 centers k).witness

theorem faceRowAt11_vertices
    (centers : Fin 11 → Point)
    (k : Fin (Geometry.UnitDiskVoronoi.voronoiFaces centers).card) :
    faceVertices (faceRowAt11 centers k) =
      [(faceEnumeration11 centers k).labels 0,
       (faceEnumeration11 centers k).labels 1,
       (faceEnumeration11 centers k).labels 2] := by
  rfl

theorem faceWitnessAt11_cells
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    (k : Fin (Geometry.UnitDiskVoronoi.voronoiFaces centers).card) :
    ∀ i ∈ (faceEnumeration11 centers k).val,
      VoronoiCell centers i (faceWitnessAt11 centers k) := by
  intro i hi
  exact (faceEnumeration11 centers k).witness_mem hgp.2.1 i hi

theorem faceWitnessAt11_rods
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ)
    (hgp : GeneralPosition11 centers)
    (k : Fin (Geometry.UnitDiskVoronoi.voronoiFaces centers).card) :
    sqNorm (faceWitnessAt11 centers k) < 1 ∧
      ∀ i ∈ (faceEnumeration11 centers k).val,
        length (vsub (faceWitnessAt11 centers k) (centers i)) ≤ ρ := by
  exact (faceEnumeration11 centers k).witness_rods hcover
    hgp.2.1 hgp.2.2.1 hgp.2.2.2

theorem faceRowAt11_mem_iff
    (centers : Fin 11 → Point)
    (k : Fin (Geometry.UnitDiskVoronoi.voronoiFaces centers).card)
    (i : Fin 11) :
    i.val ∈ faceVertices (faceRowAt11 centers k) ↔
      i ∈ (faceEnumeration11 centers k).val := by
  rw [(faceEnumeration11 centers k).mem_iff_labels]
  simp [faceRowAt11, faceRow11, faceVertices, Fin.ext_iff]

end
end DiskCovering.N11.Lower.Classification.GeometryFaces11
