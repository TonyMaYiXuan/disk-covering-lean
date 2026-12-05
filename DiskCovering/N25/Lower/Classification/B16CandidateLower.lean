module

public import DiskCovering.N25.Lower.Classification.B16CandidateSource
public import DiskCovering.N25.Lower.Candidate.FullDomain

@[expose] public section

namespace DiskCovering.N25.Classification.B16CandidateSource

namespace Diagram

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
  (D : Diagram C hB)

noncomputable def angle : Candidate.Angle := fun i =>
  2*Real.pi*D.phase.turn C.boundary.normalizedTurn i.val

private theorem step (j : Fin 16) :
    C.boundary.normalizedTurn (j.val+1) - C.boundary.normalizedTurn j.val =
      C.boundary.normalizedGap (index16 C hB j) := by
  change _ = (if j.val+1 < C.boundary.count then C.boundary.normalizedTurn (j.val+1)
    else 1) - C.boundary.normalizedTurn j.val
  by_cases hj : j.val+1 < C.boundary.count
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, C.boundary.normalizedTurn_outside (Nat.le_of_not_gt hj)]

theorem ordered : Candidate.OrderedDomain D.angle := by
  let t := C.boundary.normalizedTurn
  have ht : t 16 = t 0 + 1 := by
    change C.boundary.normalizedTurn 16 = C.boundary.normalizedTurn 0 + 1
    rw [C.boundary.normalizedTurn_outside (le_of_eq hB), C.boundary.normalizedTurn_zero, zero_add]
  refine ⟨?_, ?_⟩
  · simp only [angle, Fin.val_zero, BoundaryPhase.CyclicMap.turn_zero, mul_zero]
  · intro i
    let j : Fin 16 := ⟨D.phase.gapIndex i, D.phase.gapIndex_lt i⟩
    have hg : Candidate.cyclicGap D.angle i =
        (2*Real.pi) * (D.phase.turn t (i.val+1)-D.phase.turn t i.val) := by
      by_cases hi : i.val+1 < 16
      · simp only [Candidate.cyclicGap, hi, dite_eq_left, angle, t, mul_sub]
      · have he : i.val+1 = 16 := by have := i.isLt; omega
        rw [he, D.phase.turn_period, D.phase.turn_zero]
        simp only [Candidate.cyclicGap, dite_eq_right hi, angle, t, zero_add, mul_sub, mul_one]
    rw [hg, D.phase.turn_step t ht i]
    change 0 ≤ 2*Real.pi*(t (j.val+1)-t j.val) ∧
      2*Real.pi*(t (j.val+1)-t j.val) ≤ 2*Real.pi*(Candidate.gapCap : ℝ)
    rw [show t (j.val+1)-t j.val = C.boundary.normalizedGap (index16 C hB j)
      from step (C := C) (hB := hB) j]
    refine ⟨mul_nonneg (by positivity) (C.boundary.normalizedGap_pos _).le, ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [C.boundary.normalizedGap_eq]
    exact (C.gap_lt_cap _).le

noncomputable def point (v : Candidate.Vertex) : Point :=
  D.phase.frame C.boundary.normalizedTurn
    (C.boundary.normalizedPoint
      ((original C hB D.site D.face).point (reindex D.phase (decode v))))

theorem realization : Candidate.Realization D.angle D.point ρ where
  radius_nonneg := C.cover.1
  anchor := by
    intro i
    have hi : decode (Fin.castAdd 57 i) = .anchor i := by
      simp only [decode, Fin.val_castAdd, i.isLt, dite_eq_left]
    rw [point, hi]
    change D.phase.frame _
      (C.boundary.normalizedPoint
        (C.boundary.switch (index16 C hB ⟨D.phase.index i.val,D.phase.index_lt i.val⟩))) = _
    rw [C.boundary.normalizedPoint_switch]
    exact D.phase.frame_point C.boundary.normalizedTurn i.val
  rods := by
    intro e
    rw [point, point, D.phase.frame_sqDist, C.boundary.normalizedPoint_sqDist]
    exact (original C hB D.site D.face).rod_sq_le (D.incidence (edge_incidence e))

include D in
theorem impossible : False :=
  (not_le_of_gt C.radius_lt)
    (Candidate.candidate_lower D.angle D.point ρ D.ordered D.realization)

end Diagram


end DiskCovering.N25.Classification.B16CandidateSource
