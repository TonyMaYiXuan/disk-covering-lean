module

public import DiskCovering.N16.Lower.Classification.Model

@[expose] public section

/-! The canonical sorted list of actual 16-center Voronoi faces.  This is a
semantic enumeration: membership is the actual geometric face predicate. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Decode the three four-bit fields in a face code. -/
def decodeFace (n : ℕ) : Face := (n / 256, (n % 256) / 16, n % 16)

theorem faceCode_decodeFace (n : ℕ) : faceCode (decodeFace n) = n := by
  dsimp [faceCode, decodeFace]
  omega

theorem decodeFace_faceCode (f : Face) (h1 : f.2.1 < 16) (h2 : f.2.2 < 16) :
    decodeFace (faceCode f) = f := by
  rcases f with ⟨a,b,c⟩
  dsimp [decodeFace, faceCode] at *
  apply Prod.ext
  · omega
  · apply Prod.ext
    · change (a * 256 + b * 16 + c) % 256 / 16 = b
      omega
    · change (a * 256 + b * 16 + c) % 16 = c
      omega

theorem actualFace_bounds {centers : Fin 16 → Point} {f : Face}
    (hf : ActualFace centers f) : f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 16 := by
  obtain ⟨i, j, k, rfl, hij, hjk, _⟩ := hf
  exact ⟨hij, hjk, k.isLt⟩

/-- Ordered by `faceCode`, with each canonical actual face appearing once. -/
def canonicalFaces (centers : Fin 16 → Point) : List Face := by
  classical
  exact ((List.range 4096).filter fun n => decide (ActualFace centers (decodeFace n))).map decodeFace

theorem canonicalFaces_complete (centers : Fin 16 → Point) (f : Face) :
    f ∈ canonicalFaces centers ↔ ActualFace centers f := by
  classical
  constructor
  · intro hf
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hf
    exact of_decide_eq_true (List.mem_filter.mp hn).2
  · intro hf
    have hb := actualFace_bounds hf
    have hcode : faceCode f < 4096 := by
      dsimp [faceCode]
      omega
    have hdecode := decodeFace_faceCode f (by omega) hb.2.2
    apply List.mem_map.mpr
    refine ⟨faceCode f, ?_, hdecode⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hcode, decide_eq_true (by rw [hdecode]; exact hf)⟩

theorem canonicalFaces_sorted (centers : Fin 16 → Point) :
    (canonicalFaces centers).Pairwise (fun f g => faceCode f < faceCode g) := by
  classical
  unfold canonicalFaces
  rw [List.pairwise_map]
  apply (List.pairwise_lt_range.filter _).imp
  intro a b hab
  simpa [faceCode_decodeFace] using hab

theorem canonicalFaces_nodup (centers : Fin 16 → Point) :
    (canonicalFaces centers).Nodup := by
  apply (canonicalFaces_sorted centers).imp
  intro f g hlt heq
  subst g
  exact (Nat.lt_irrefl _ hlt)

/-- A canonical row carries a real common Voronoi witness for exactly its
three entries. -/
theorem actualFace_common_witness {centers : Fin 16 → Point} {f : Face}
    (hf : ActualFace centers f) :
    ∃ p : Point, inUnitDisk p ∧ ∀ i : Fin 16,
      i.val ∈ faceVertices f → VoronoiCell centers i p := by
  obtain ⟨a,b,c,rfl,hab,hbc,p,hp,habdist,hacdist,hnearest⟩ := hf
  refine ⟨p, hp, ?_⟩
  intro i hi
  have hi' : i.val = a.val ∨ i.val = b.val ∨ i.val = c.val := by
    simpa [faceVertices] using hi
  rcases hi' with hi' | hi' | hi'
  · have : i = a := Fin.ext hi'
    subst i
    exact ⟨hp, hnearest⟩
  · have : i = b := Fin.ext hi'
    subst i
    refine ⟨hp, ?_⟩
    intro j
    rw [←habdist]
    exact hnearest j
  · have : i = c := Fin.ext hi'
    subst i
    refine ⟨hp, ?_⟩
    intro j
    rw [←hacdist]
    exact hnearest j

/-- Actual geometric witnesses in the same order as the sorted face list. -/
def canonicalFaceWitness (centers : Fin 16 → Point)
    (h : Fin (canonicalFaces centers).length) : Point :=
  Classical.choose (actualFace_common_witness
    ((canonicalFaces_complete centers _).mp (List.get_mem _ h)))

theorem canonicalFaceWitness_properties (centers : Fin 16 → Point)
    (h : Fin (canonicalFaces centers).length) :
    inUnitDisk (canonicalFaceWitness centers h) ∧
      ∀ i : Fin 16, i.val ∈ faceVertices ((canonicalFaces centers).get h) →
        VoronoiCell centers i (canonicalFaceWitness centers h) :=
  Classical.choose_spec (actualFace_common_witness
    ((canonicalFaces_complete centers _).mp (List.get_mem _ h)))

theorem canonicalFaceWitness_equidistant (centers : Fin 16 → Point)
    (h : Fin (canonicalFaces centers).length) (i j : Fin 16)
    (hi : i.val ∈ faceVertices ((canonicalFaces centers).get h))
    (hj : j.val ∈ faceVertices ((canonicalFaces centers).get h)) :
    sqDist (canonicalFaceWitness centers h) (centers i) =
      sqDist (canonicalFaceWitness centers h) (centers j) := by
  have hw := canonicalFaceWitness_properties centers h
  exact le_antisymm ((hw.2 i hi).2 j) ((hw.2 j hj).2 i)

theorem canonicalFaceWitness_rods {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (h : Fin (canonicalFaces centers).length)
    (i : Fin 16) (hi : i.val ∈ faceVertices ((canonicalFaces centers).get h)) :
    length (vsub (canonicalFaceWitness centers h) (centers i)) ≤ r := by
  have hcell := (canonicalFaceWitness_properties centers h).2 i hi
  have hsq := cell_distance_le hcover hcell
  have hlen : length (vsub (canonicalFaceWitness centers h) (centers i))^2 =
      sqDist (canonicalFaceWitness centers h) (centers i) := by
    rw [length_sq]
    dsimp [sqDist, sqNorm, vsub]
  nlinarith [length_nonneg (vsub (canonicalFaceWitness centers h) (centers i)), hcover.1]

end
end DiskCovering.N16.Lower.Classification
