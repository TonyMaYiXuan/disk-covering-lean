module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenPrices

def mixed (n₀ n₁ n₂ n₃ : ℕ) : ℕ :=
  87924 * n₀ + 389200 * n₁ + 560800 * (n₂ + n₃)

def charge (n₀ n₁ n₂ n₃ : ℕ) : ℕ :=
  13012 + 13347 * n₀ + 33246 * n₁ + 54008 * n₂ + 75636 * n₃

/-- The mixed angular bound and the two incidence counts leave only this small integer budget. -/
theorem ceiling (n₀ n₁ n₂ n₃ : ℕ)
    (owners : n₀ + n₁ + n₂ + n₃ = 17) (edges : n₁ + 2*n₂ + 3*n₃ = 11)
    (angle : 4084067 ≤ mixed n₀ n₁ n₂ n₃) :
    charge n₀ n₁ n₂ n₃ ≤ 463118 := by
  unfold mixed at angle
  have window : 129676*n₂ + 430952*n₃ ≤ 724677 := by omega
  have triples : n₃ ≤ 1 := by omega
  have combined : n₂ + 3*n₃ ≤ 5 := by omega
  unfold charge
  omega

end DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenPrices
