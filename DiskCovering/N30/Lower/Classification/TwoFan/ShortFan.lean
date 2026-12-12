module

public import DiskCovering.N30.Lower.Classification.TwoFan.Prices.Block001
meta import DiskCovering.N30.Lower.Classification.TwoFan.Prices.Block001

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

theorem zero_schur_checked : SchurValid pairs zeroRow := by native_decide
theorem zero_prices_checked : ∀ k l, (∑ e, (zeroRow.weight e : ℚ))*budget + 1 ≤
    (cost pairs coefficient zeroRow k l : ℚ)/precision := by native_decide
theorem zero_transport_checked : ∀ a p, IsFaceTransport (zeroFace a (shortFanLength p))
    zeroRow (shortTransport a p) := by native_decide

theorem short_zero_excluded (a : Fin 9) (p : Fin 2) (z : Fin 31 → Point) (φ : ℝ)
    (g : Fin 9 → ℝ) (hu : ∀ k, g k ≤ (cap : ℝ)) (hs : ∑ k, g k = 2*Real.pi)
    (ha : ∀ i, z (anchorNode i) = circle (φ+anglePrefix g i))
    (hl : ∀ e, sqDist (z (rod (zeroFace a (shortFanLength p)) e).1)
      (z (rod (zeroFace a (shortFanLength p)) e).2) ≤ (budget : ℝ)) : False := by
  obtain ⟨z',φ',g',hu',hs',ha',hl'⟩ :=
    pullback _ zeroRow (shortTransport a p) (zero_transport_checked a p) z φ g hu hs ha hl
  have hd (e : Fin 36) : (pairs e).2.val-(pairs e).1.val < 9 := by
    have := (pairs e).2.isLt
    omega
  exact excluded pairs coefficient sample zeroRow zero_schur_checked
    pairs_ordered (fun e => samples_checked ⟨_,hd e⟩)
    (fun e => coefficient_checked ⟨_,hd e⟩) zero_prices_checked z' φ' g' hu' hs' ha' hl'

end DiskCovering.N30.Lower.Classification.TwoFan.Prices
