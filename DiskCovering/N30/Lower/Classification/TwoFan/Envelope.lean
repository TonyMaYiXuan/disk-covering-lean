module

public import DiskCovering.N30.Lower.Classification.TwoFan.Quadratic

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices
open scoped BigOperators

abbrev trigValid (d : ℕ) := Quadratic.TrigValid (center d)
abbrev polarLower := Quadratic.lower shiftRadius

theorem chord_lower (s : Sample) (i j : Fin 9) (h : trigValid (j.val-i.val) s)
    (x : Fin 9 → ℝ) (hx : ∀ k, 0 ≤ x k) (hs : ∑ k,x k=1)
    (f : Fin 9 → Fin 9 → ℝ)
    (hf : ∀ k l, f k l ≤ (polarLower s (member i j k) (member i j l):ℝ)) :
    Energy.Analytic.QuadraticSimplex.average x f ≤ 1-Real.cos ((center (j.val-i.val):ℝ)+
      ∑ k,x k*(direction (member i j k):ℝ)) :=
  Quadratic.chord_lower _ _ s (by norm_num [shiftRadius]) h (member i j) x hx hs f hf

end DiskCovering.N30.Lower.Classification.TwoFan.Prices
