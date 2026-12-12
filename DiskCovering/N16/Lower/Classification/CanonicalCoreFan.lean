module

public import DiskCovering.N16.Lower.Classification.CanonicalInnerFaces
public import DiskCovering.N16.Lower.Classification.AlignedInnerCycle

@[expose] public section

/-! Consume the actual raw fan, including existence of each fan face, as
the literal `TwoCoreInput.core_fan` equality in aligned center slots. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

private theorem fan_finCycle_iteration {n : ℕ} (pivot i : Fin n) :
    finCycle pivot i = (finRotate n)^[i.val] pivot := by
  have := pivot.neZero
  apply Fin.ext
  rw [finCycle_apply, Fin.val_add, Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  rw [Nat.add_comm]

/-- The raw fan equivalence is about all site sets, so it includes the
existence of every template face as well as exclusion of extra faces. -/
theorem CyclicBoundaryOwnerWalk.canonical_core_fan_of_raw
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    {n : ℕ} (hn : n = 4 ∨ n = 5) (hnpos : 0 < n)
    (site : Fin n → Fin 16) (pivot : Fin n)
    (order : Fin n ≃ {j : Fin 16 // model.ownerEntrySequence.length ≤ j.val})
    (horder : ∀ i, (order i).val = e.symm (site (finCycle pivot i)))
    (hfan : ∀ s : Finset (Fin 16),
      (∃ f : VoronoiFace centers, f ∈ innerVoronoiFaces centers ∧ f.val = s) ↔
        ∃ k : Fin (n-2), s = {site pivot,
          site ((finRotate n)^[k.val+1] pivot), site ((finRotate n)^[k.val+2] pivot)}) :
    let v := fun j : ℕ => (order ⟨j % n, Nat.mod_lt _ hnpos⟩).val.val
    (((canonicalFaces (fun i => normalizedCoverCenters model (e i))).filter
        (internalFace model.ownerEntrySequence.length)).map faceVertices).toFinset =
      if n = 4 then
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3} } : Finset (Finset ℕ))
      else
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3}, {v 0, v 3, v 4} } : Finset (Finset ℕ)) := by
  classical
  let v : ℕ → ℕ := fun j => (order ⟨j % n, Nat.mod_lt _ hnpos⟩).val.val
  let fanTerm : Fin (n-2) → Finset (Fin 16) := fun k =>
    {site pivot, site ((finRotate n)^[k.val+1] pivot), site ((finRotate n)^[k.val+2] pivot)}
  let reindex : Finset (Fin 16) → Finset ℕ := fun s => (s.map e.symm.toEmbedding).image Fin.val
  have hraw : (innerVoronoiFaces centers).image (fun f => f.val) =
      Finset.univ.image fanTerm := by
    ext s
    simpa [fanTerm, eq_comm] using hfan s
  have hv (t : ℕ) (ht : t < n) :
      v t = (e.symm (site ((finRotate n)^[t] pivot))).val := by
    dsimp [v]
    rw [horder]
    have hm : t % n = t := Nat.mod_eq_of_lt ht
    rw [fan_finCycle_iteration]
    simp [hm]
  have hv0 : v 0 = (e.symm (site pivot)).val := by
    simpa using hv 0 hnpos
  have hterm (k : Fin (n-2)) : reindex (fanTerm k) =
      ({v 0, v (k.val+1), v (k.val+2)} : Finset ℕ) := by
    have hk1 : k.val+1 < n := by have := k.isLt; omega
    have hk2 : k.val+2 < n := by have := k.isLt; omega
    simp only [reindex, fanTerm, Finset.map_insert, Finset.map_singleton,
      Finset.image_insert, Finset.image_singleton]
    rw [hv0, hv _ hk1, hv _ hk2]
    rfl
  have hterms : (Finset.univ.image fanTerm).image reindex =
      Finset.univ.image (fun k : Fin (n-2) =>
        ({v 0, v (k.val+1), v (k.val+2)} : Finset ℕ)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro k _
    exact hterm k
  have hfanrange : Finset.univ.image (fun k : Fin (n-2) =>
        ({v 0, v (k.val+1), v (k.val+2)} : Finset ℕ)) =
      if n = 4 then
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3} } : Finset (Finset ℕ))
      else
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3}, {v 0, v 3, v 4} } : Finset (Finset ℕ)) := by
    by_cases hn4 : n = 4
    · rw [ite_eq_left hn4]
      ext s
      constructor
      · intro hs
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
        have hk : k.val = 0 ∨ k.val = 1 := by have := k.isLt; omega
        rcases hk with hk | hk <;> simp [hk]
      · intro hs
        have hs' : s = {v 0,v 1,v 2} ∨ s = {v 0,v 2,v 3} := by simpa using hs
        rcases hs' with rfl | rfl
        · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩
        · exact Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp⟩
    · have hn5 : n = 5 := by rcases hn with h | h <;> omega
      rw [ite_eq_right hn4]
      ext s
      constructor
      · intro hs
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
        have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by have := k.isLt; omega
        rcases hk with hk | hk | hk <;> simp [hk]
      · intro hs
        have hs' : s = {v 0,v 1,v 2} ∨ s = {v 0,v 2,v 3} ∨ s = {v 0,v 3,v 4} := by
          simpa using hs
        rcases hs' with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩
        · exact Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp⟩
        · exact Finset.mem_image.mpr ⟨⟨2, by omega⟩, Finset.mem_univ _, by simp⟩
  change (((canonicalFaces (fun i => normalizedCoverCenters model (e i))).filter
      (internalFace model.ownerEntrySequence.length)).map faceVertices).toFinset = _
  rw [model.canonical_inner_faces_reindex e hnoThree hnoFour hnoBoundary hB hfirst]
  calc
    _ = ((innerVoronoiFaces centers).image (fun f => f.val)).image reindex := by
      rw [Finset.image_image]
      rfl
    _ = (Finset.univ.image fanTerm).image reindex := by rw [hraw]
    _ = _ := hterms.trans hfanrange

end
end DiskCovering.N16.Lower.Classification
