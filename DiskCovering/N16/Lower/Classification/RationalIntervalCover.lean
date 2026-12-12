module

public import DiskCovering.N16.Lower.Classification.PriceAffine

@[expose] public section

/-! Generic coverage for contiguous closed rational interval cells. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

noncomputable section

theorem rationalCells_cover (N : ℕ) (cells : Fin (N+1) → PriceCell) (L H : ℚ)
    (hstart : (cells 0).lo = L) (hfinish : (cells (Fin.last N)).hi = H)
    (hcont : ∀ i : Fin N, (cells i.succ).lo ≤ (cells i.castSucc).hi)
    (a : ℝ) (ha0 : (L : ℝ) ≤ a) (haCap : a ≤ (H : ℝ)) :
    ∃ i, ((cells i).lo : ℝ) ≤ a ∧ a ≤ ((cells i).hi : ℝ) := by
  classical
  let S : Finset (Fin (N+1)) := Finset.univ.filter fun i => a ≤ ((cells i).hi : ℝ)
  have hne : S.Nonempty := by
    refine ⟨Fin.last N, ?_⟩
    simp [S, hfinish, haCap]
  let i := S.min' hne
  have hi : a ≤ ((cells i).hi : ℝ) := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  refine ⟨i, ?_, hi⟩
  by_cases hz : i.val = 0
  · have he : i = 0 := Fin.ext hz
    change ((cells i).lo : ℝ) ≤ a
    rw [he, hstart]
    exact ha0
  · let p : Fin N := ⟨i.val-1, by have := i.isLt; omega⟩
    have hp : p.castSucc < i := by
      change p.val < i.val
      dsimp [p]
      omega
    have hprevNot : p.castSucc ∉ S := by
      intro hm
      have hm' := Finset.min'_le S p.castSucc hm
      exact (not_le_of_gt hp) hm'
    have hprev : ((cells p.castSucc).hi : ℝ) < a := by
      by_contra hn
      apply hprevNot
      simp [S, le_of_not_gt hn]
    have hcont' : ((cells p.succ).lo : ℝ) ≤ (cells p.castSucc).hi := by
      exact_mod_cast hcont p
    have hs : p.succ = i := by
      apply Fin.ext
      dsimp [p]
      omega
    rw [hs] at hcont'
    linarith

end
end DiskCovering.N16.Lower.Classification
