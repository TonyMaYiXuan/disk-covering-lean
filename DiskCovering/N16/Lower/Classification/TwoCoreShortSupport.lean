module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortCycle

@[expose] public section

/-! Exact F₂ support for the genuine 2/3-step two-core short cap. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open scoped Classical

noncomputable section

theorem twoCoreOwnerAfter_ne (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    {a b : ℕ} (ha : a < s.B) (hb : b < s.B) (hne : a ≠ b) :
    twoCoreOwnerAfter ρ s i a ≠ twoCoreOwnerAfter ρ s i b := by
  intro h
  apply hne
  apply owner_rotation_injective i ha hb
  exact twoCoreBoundaryOwner_injective ρ s h

/-- The three original edges of the 2-step cap are pairwise distinct. -/
theorem twoCoreShortChordWalk2_edges_nodup (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) : (twoCoreShortChordWalk2 ρ s i chord).edges.Nodup := by
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have h01 := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 1) (by omega) (by omega) (by decide)
  have h02 := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 2) (by omega) (by omega) (by decide)
  have h12 := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 2) (by omega) (by omega) (by decide)
  rw [twoCoreShortChordWalk2_edges]
  simp [h01,h02,h12,Ne.symm h01,Ne.symm h02]

/-- The four original edges of the 3-step cap are pairwise distinct. -/
theorem twoCoreShortChordWalk3_edges_nodup (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) : (twoCoreShortChordWalk3 ρ s i chord).edges.Nodup := by
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have h01 := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 1) (by omega) (by omega) (by decide)
  have h02 := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 2) (by omega) (by omega) (by decide)
  have h03 := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 3) (by omega) (by omega) (by decide)
  have h12 := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 2) (by omega) (by omega) (by decide)
  have h13 := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 3) (by omega) (by omega) (by decide)
  have h23 := twoCoreOwnerAfter_ne ρ s i (a := 2) (b := 3) (by omega) (by omega) (by decide)
  rw [twoCoreShortChordWalk3_edges]
  simp [h01,h02,h03,h12,h13,h23,Ne.symm h01,Ne.symm h02,Ne.symm h03]

theorem actualWalkChain_support_of_nodup {m : ℕ} {centers : Fin m → Point}
    {u v : Fin m} (p : (actualLinkSkeleton centers).Walk u v) (hn : p.edges.Nodup)
    (e : ActualEdge centers) :
    actualWalkChain p e ≠ 0 ↔ e.val ∈ p.edges := by
  classical
  by_cases h : e.val ∈ p.edges
  · have hc := List.count_eq_one_of_mem hn h
    simp [actualWalkChain,hc,h]
  · have hc := List.count_eq_zero_of_not_mem h
    simp [actualWalkChain,hc,h]

/-- Exact F₂ support of the 2-step cap is its two s-owner edges and its
actual BB chord, with no extraneous edge. -/
theorem twoCoreShortChord_support2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) (e : ActualEdge s.centers) :
    actualWalkChain (twoCoreShortChordWalk2 ρ s i chord) e ≠ 0 ↔
      e.val = s(twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1) ∨
      e.val = s(twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 2) ∨
      e.val = s(twoCoreOwnerAfter ρ s i 2,twoCoreOwnerAfter ρ s i 0) := by
  rw [actualWalkChain_support_of_nodup _ (twoCoreShortChordWalk2_edges_nodup ρ s i chord),
    twoCoreShortChordWalk2_edges]
  simp

/-- Exact F₂ support of the 3-step cap is its three s-owner edges and its
actual BB chord, with no extraneous edge. -/
theorem twoCoreShortChord_support3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) (e : ActualEdge s.centers) :
    actualWalkChain (twoCoreShortChordWalk3 ρ s i chord) e ≠ 0 ↔
      e.val = s(twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1) ∨
      e.val = s(twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 2) ∨
      e.val = s(twoCoreOwnerAfter ρ s i 2,twoCoreOwnerAfter ρ s i 3) ∨
      e.val = s(twoCoreOwnerAfter ρ s i 3,twoCoreOwnerAfter ρ s i 0) := by
  rw [actualWalkChain_support_of_nodup _ (twoCoreShortChordWalk3_edges_nodup ρ s i chord),
    twoCoreShortChordWalk3_edges]
  simp

end
end DiskCovering.N16.Lower.Classification
