module

public import DiskCovering.N30.Lower.Classification.TwoFan.Prices.Block000
meta import DiskCovering.N30.Lower.Classification.TwoFan.Prices.Block000

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

theorem pairs_ordered : ∀ e, (pairs e).1 ≤ (pairs e).2 := by native_decide

theorem samples_checked : ∀ d : Fin 9, trigValid d.val (sample d.val) := by native_decide

theorem coefficient_checked : ∀ (d : Fin 9) (a b : Bool),
    (coefficient d.val a b : ℚ)/precision ≤ polarLower (sample d.val) a b := by native_decide

theorem schur_checked : ∀ i, SchurValid pairs (row i) := by native_decide

theorem prices_checked : ∀ i k l, (∑ e, ((row i).weight e : ℚ))*budget + 1 ≤
    (cost pairs coefficient (row i) k l : ℚ)/precision := by native_decide

theorem transport_checked : ∀ a p, IsFaceTransport (sourceFace a p) (row (representative a p)) (transport a p) := by
  native_decide

theorem source_excluded (a : Fin 8) (p : Fin 5) (z : Fin 31 → Point) (φ : ℝ)
    (g : Fin 9 → ℝ) (hu : ∀ k, g k ≤ (cap : ℝ)) (hs : ∑ k, g k = 2*Real.pi)
    (ha : ∀ i, z (anchorNode i) = circle (φ+anglePrefix g i))
    (hl : ∀ e, sqDist (z (rod (sourceFace a p) e).1)
      (z (rod (sourceFace a p) e).2) ≤ (budget : ℝ)) : False := by
  let i := representative a p
  obtain ⟨z',φ',g',hu',hs',ha',hl'⟩ :=
    pullback (sourceFace a p) (row i) (transport a p) (transport_checked a p) z φ g hu hs ha hl
  have hd (e : Fin 36) : (pairs e).2.val - (pairs e).1.val < 9 := by
    have := (pairs e).2.isLt
    omega
  exact excluded pairs coefficient sample (row i) (schur_checked i)
    pairs_ordered (fun e => samples_checked ⟨_,hd e⟩)
    (fun e => coefficient_checked ⟨_,hd e⟩) (prices_checked i) z' φ' g' hu' hs' ha' hl'

end DiskCovering.N30.Lower.Classification.TwoFan.Prices
