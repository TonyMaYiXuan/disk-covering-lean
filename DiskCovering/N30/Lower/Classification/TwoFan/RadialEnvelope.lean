module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialDomain

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
open scoped BigOperators

abbrev trigValid := DiskCovering.N30.Lower.Classification.TwoFan.Prices.Quadratic.TrigValid
abbrev polarLower (r : Fin 10) := DiskCovering.N30.Lower.Classification.TwoFan.Prices.Quadratic.lower (radiusBound r)

theorem chord_lower (r : Fin 10) (s : Sample) (i j : Fin 9) (h : trigValid (phaseCenter r i j) s)
    (x : Fin 9 → ℝ) (hx : ∀ k, 0 ≤ x k) (hs : ∑ k,x k=1)
    (f : Fin 9 → Fin 9 → ℝ)
    (hf : ∀ k l, f k l ≤ (polarLower r s (member i j k) (member i j l):ℝ)) :
    Energy.Analytic.QuadraticSimplex.average x f ≤ 1-Real.cos ((phaseCenter r i j:ℝ)+
      ∑ k,x k*(signValue r (member i j k):ℝ)) :=
  DiskCovering.N30.Lower.Classification.TwoFan.Prices.Quadratic.chord_lower _ _ s (by by_cases hr : r=0 <;> norm_num [radiusBound,hr,shiftRadius])
    h (member i j) x hx hs f hf

end DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
