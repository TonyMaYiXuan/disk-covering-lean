module

public import DiskCovering.N16.Lower.Classification.FanPathAngle

@[expose] public section

/-! Checked boundary-gap edges consume the same actual cyclic lift. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root

noncomputable section

/-- Kinds 0 and 1 are precisely the upper and lower actual boundary-gap
inequalities, including the wrap at the chosen first anchor. -/
theorem fanBoundaryEdge_actual_angle_bound (B : ℕ) (faces : List Face) (e : FanEdge) (u : ℕ → ℝ)
    (hkind : e.kind = 0 ∨ e.kind = 1)
    (hcheck : fanEdgeCheck B (faces) e = true)
    (hu0 : ∀ i < B, 0 ≤ u i)
    (hu1 : ∀ i < B, u i ≤ 1)
    (horder : ∀ i j, i < B → j < B → i ≤ j → u i ≤ u j)
    (hgap : ∀ i < B,
      u ((i+1)%B)-u i +
        (if (i+1)%B = 0 then 1 else 0) ≤ 9974/100000) :
    100000*u e.target-100000*u e.source ≤ (e.weight : ℝ) := by
  rcases hkind with hzero | hone
  · have hs := hcheck
    simp [fanEdgeCheck, hzero] at hs
    have hsrc : e.source < B := by tauto
    have htarget : e.target = (e.source+1)%B := by tauto
    have hw : e.weight = 9974 - if e.target = 0 then 100000 else 0 := by tauto
    have hg := hgap e.source hsrc
    rw [← htarget] at hg
    by_cases ht : e.target = 0
    · simp [ht] at hg hw
      have hwR : (e.weight : ℝ) = 9974-100000 := by exact_mod_cast hw
      rw [ht]
      nlinarith
    · simp [ht] at hg hw
      have hwR : (e.weight : ℝ) = 9974 := by exact_mod_cast hw
      nlinarith
  · have hs := hcheck
    simp [fanEdgeCheck, hone] at hs
    have hsrc : e.source < B := by tauto
    have htgt : e.target < B := by tauto
    have hsource : e.source = (e.target+1)%B := by tauto
    have hw : e.weight = if e.source = 0 then 100000 else 0 := by tauto
    by_cases hzero : e.source = 0
    · simp [hzero] at hw
      have hwR : (e.weight : ℝ) = 100000 := by exact_mod_cast hw
      nlinarith [hu0 e.source hsrc, hu1 e.target htgt]
    · have hB : 0 < B := by omega
      have hlt : e.target < e.source := by
        by_cases h : e.target+1 < B
        · rw [Nat.mod_eq_of_lt h] at hsource
          omega
        · have he : e.target+1 = B := by omega
          rw [he, Nat.mod_self] at hsource
          exact False.elim (hzero hsource)
      have horder' := horder e.target e.source htgt hsrc (le_of_lt hlt)
      simp [hzero] at hw
      have hwR : (e.weight : ℝ) = 0 := by exact_mod_cast hw
      nlinarith

end
end DiskCovering.N16.Lower.Classification
