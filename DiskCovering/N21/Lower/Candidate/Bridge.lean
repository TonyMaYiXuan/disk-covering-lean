module

public import DiskCovering.Basic
public import DiskCovering.N21.Lower.Candidate.Data

@[expose] public section

/-! The 68-rod bridge uses the same actual centres and the same actual face
witnesses throughout.  It does not impose symmetry or the candidate coordinates
on a competitor.  Deriving the complete 27-face wheel and its common-point
witnesses from an arbitrary cover is a separate geometric classification step.
-/

namespace DiskCovering.N21.Lower.Candidate.Bridge

open DiskCovering.N21.Lower.Candidate.Data

noncomputable def realization (c : Fin 21 → Point) (a : Fin 13 → Point)
    (v : Fin 14 → Point) (k : Fin 47) : Point :=
  if h : k.val < 13 then a ⟨k.val, h⟩ else
  if h' : k.val < 33 then c (supportedCenter ⟨k.val - 13, by omega⟩)
  else v ⟨k.val - 33, by omega⟩

@[simp] theorem realization_anchor (c : Fin 21 → Point) (a : Fin 13 → Point)
    (v : Fin 14 → Point) (i : Fin 13) :
    realization c a v (anchorNode i) = a i := by
  simp [realization, anchorNode, i.isLt]

@[simp] theorem realization_center (c : Fin 21 → Point) (a : Fin 13 → Point)
    (v : Fin 14 → Point) (i : Fin 20) :
    realization c a v (centerNode i) = c (supportedCenter i) := by
  have h₀ : ¬ 13 + i.val < 13 := by omega
  have h₁ : 13 + i.val < 33 := by omega
  simp [realization, centerNode, h₀, h₁]

@[simp] theorem realization_witness (c : Fin 21 → Point) (a : Fin 13 → Point)
    (v : Fin 14 → Point) (i : Fin 14) :
    realization c a v (witnessNode i) = v i := by
  have h₀ : ¬ 33 + i.val < 13 := by omega
  have h₁ : ¬ 33 + i.val < 33 := by omega
  simp [realization, witnessNode, h₀, h₁]

/-- Every actual anchor-to-owner and actual face-to-owner constraint transports
to exactly the corresponding rod in the 68-edge table. -/
theorem rods_of_active_face_witnesses
    (c : Fin 21 → Point) (a : Fin 13 → Point) (v : Fin 14 → Point)
    (ρ : ℝ)
    (hboundary : ∀ j : Fin 13, ∀ s : Fin 2,
      sqDist (c (boundaryPair j s)) (a j) ≤ ρ ^ 2)
    (hface : ∀ f : Fin 14, ∀ s : Fin 3,
      sqDist (c (activeFace f s)) (v f) ≤ ρ ^ 2) :
    ∀ k : Fin 68, sqDist (realization c a v (rod k).1)
      (realization c a v (rod k).2) ≤ ρ ^ 2 := by
  intro k
  have hinc := rod_incidence k
  by_cases h : (rodEndpoint k).val < 13
  · rw [dite_eq_left h] at hinc
    obtain ⟨s, hs⟩ := hinc
    simpa only [rod, endpointNode, dite_eq_left h, realization_center,
      realization_anchor, ← hs] using hboundary ⟨(rodEndpoint k).val, h⟩ s
  · rw [dite_eq_right h] at hinc
    obtain ⟨s, hs⟩ := hinc
    simpa only [rod, endpointNode, dite_eq_right h, realization_center,
      realization_witness, ← hs] using
      hface ⟨(rodEndpoint k).val - 13, by omega⟩ s

/-- The retained witness is literally the witness of its actual face in the
complete 27-face regular wheel, as certified by the finite label map. -/
noncomputable def retainedWitness (v : Fin 27 → Point) (f : Fin 14) : Point :=
  v (activeToFull f)

theorem rods_of_complete_wheel
    (c : Fin 21 → Point) (a : Fin 13 → Point) (v : Fin 27 → Point)
    (ρ : ℝ)
    (hboundary : ∀ j : Fin 13, ∀ s : Fin 2,
      sqDist (c (boundaryPair j s)) (a j) ≤ ρ ^ 2)
    (hface : ∀ f : Fin 27, ∀ s : Fin 3,
      sqDist (c (fullFace f s)) (v f) ≤ ρ ^ 2) :
    ∀ k : Fin 68,
      sqDist (realization c a (retainedWitness v) (rod k).1)
        (realization c a (retainedWitness v) (rod k).2) ≤ ρ ^ 2 := by
  apply rods_of_active_face_witnesses c a (retainedWitness v) ρ hboundary
  intro f s
  simpa only [retainedWitness, active_is_actual_face] using
    hface (activeToFull f) s

/-- Boundary hypotheses can be stated using the two cyclic responsibility
owners, without having to know which increasing-label order the table used. -/
theorem boundary_pairs_of_responsibility
    (c : Fin 21 → Point) (a : Fin 13 → Point) (ρ : ℝ)
    (hprev : ∀ j : Fin 13, sqDist (c (outerOrder (previous j))) (a j) ≤ ρ ^ 2)
    (hnext : ∀ j : Fin 13, sqDist (c (outerOrder j)) (a j) ≤ ρ ^ 2) :
    ∀ j : Fin 13, ∀ s : Fin 2,
      sqDist (c (boundaryPair j s)) (a j) ≤ ρ ^ 2 := by
  have H := of_decide_eq_true DiskCovering.N21.Lower.Candidate.Data.actual_check
  intro j s
  have hm := (H.2.2.2.2.2.1 j (boundaryPair j s)).mp ⟨s, rfl⟩
  rcases hm with hm | hm
  · rw [hm]
    exact hprev j
  · rw [hm]
    exact hnext j

end DiskCovering.N21.Lower.Candidate.Bridge
