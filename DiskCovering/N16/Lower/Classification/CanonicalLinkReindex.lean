module

public import DiskCovering.N16.Lower.Classification.CanonicalIncidentReindex
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists

@[expose] public section

/-! Map the actual ordered neighbor link through the same anchor-aligned
site equivalence and bind its consecutive pairs to the canonical face rows. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Mapping a path or cyclic neighbor list commutes with the literal pair
construction used by `TwoCoreInput.link_faces`. -/
theorem linkPairs_map {α : Type*} [Fintype α] [DecidableEq α]
    (B : ℕ) (v : Fin 16) (xs : List α) (f : α → Fin 16) :
    linkPairs B v (xs.map f) =
      (if B ≤ v.val then Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs else xs.zip xs.tail).map (Prod.map f f) := by
  classical
  have htail : (xs.map f).tail = xs.tail.map f := by cases xs <;> rfl
  have hpath : (xs.map f).zip (xs.map f).tail = (xs.zip xs.tail).map (Prod.map f f) := by
    rw [htail, List.zip_map]
  have hclose : closingPair (xs.map f) =
      (Geometry.FiniteComplex.FiniteLinkOrder.closingPair xs).map (Prod.map f f) := by
    unfold closingPair Geometry.FiniteComplex.FiniteLinkOrder.closingPair
    simp only [List.head?_map, List.getLast?_map]
    cases xs.head? <;> cases xs.getLast? <;> simp [Prod.map]
  by_cases hv : B ≤ v.val
  · simp only [linkPairs, Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs, hv, ite_true, List.map_append]
    rw [hpath, hclose]
  · simp only [linkPairs, hv, ite_false, List.append_nil]
    exact hpath

/-- An actual raw incident-face/link equality transports directly to the
canonical `link_faces` equality for the aligned centers. -/
theorem CyclicBoundaryOwnerWalk.canonical_link_faces_reindex
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v : Fin 16) {α : Type*} [Fintype α] [DecidableEq α]
    (xs : List α) (raw : α → Fin 16)
    (hraw : ((voronoiFaces centers).filter (fun s => e v ∈ s)) =
      ((if model.ownerEntrySequence.length ≤ v.val then Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs
        else xs.zip xs.tail).map (fun ab => ({e v, raw ab.1, raw ab.2} : Finset (Fin 16)))).toFinset) :
    (((canonicalFaces (fun i => normalizedCoverCenters model (e i))).filter
        (fun f => decide (v.val ∈ faceVertices f))).map faceVertices).toFinset =
      ((linkPairs model.ownerEntrySequence.length v (xs.map (fun x => e.symm (raw x)))).map
        (fun ab => ({v.val,ab.1.val,ab.2.val} : Finset ℕ))).toFinset := by
  classical
  rw [model.canonical_incident_faces_reindex e hnoThree hnoFour hnoBoundary, hraw,
    linkPairs_map]
  simp only [List.map_map, Function.comp_def, Prod.map]
  ext s
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ab, hab, rfl⟩, heq⟩
    refine ⟨ab, hab, ?_⟩
    simpa [Prod.map] using heq
  · rintro ⟨ab, hab, heq⟩
    refine ⟨{e v, raw ab.1, raw ab.2}, ⟨ab, hab, rfl⟩, ?_⟩
    simpa [Prod.map] using heq

end
end DiskCovering.N16.Lower.Classification
