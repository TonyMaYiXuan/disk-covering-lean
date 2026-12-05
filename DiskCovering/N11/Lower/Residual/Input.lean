module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N11.ResidualInput

/-! The 54 noncandidate slots in the exact external certificate: the first
slot is the `(10,1,1003)` wheel and the remaining 53 are the ordinary
residual orbits.  Faces, stresses and leaf trees stay in the external exact
package; this file binds their finite identity to the Lean index. -/

abbrev CaseKey := ℕ × ℕ × ℕ

def residualTypes : Fin 54 → CaseKey := ![
  (10,1,1003),
  (9,1,285),
  (9,1,289),
  (9,1,290),
  (9,2,2413),
  (9,2,2415),
  (9,2,2416),
  (9,2,2418),
  (9,2,2419),
  (9,2,2420),
  (9,2,2423),
  (9,2,2424),
  (9,2,2426),
  (9,2,2433),
  (9,2,2434),
  (9,2,2435),
  (9,2,2439),
  (9,2,2479),
  (9,2,2481),
  (9,2,2482),
  (9,2,2485),
  (9,2,2486),
  (9,2,2487),
  (9,2,2492),
  (9,2,2493),
  (9,2,2495),
  (9,2,2498),
  (9,2,2501),
  (9,2,2503),
  (9,2,2505),
  (9,2,2506),
  (9,2,2507),
  (9,2,2508),
  (9,2,2541),
  (9,2,2544),
  (9,2,2545),
  (9,2,2546),
  (10,1,318),
  (10,1,818),
  (10,1,854),
  (10,1,867),
  (10,1,882),
  (10,1,905),
  (10,1,989),
  (10,1,991),
  (10,1,993),
  (10,1,994),
  (10,1,995),
  (10,1,996),
  (10,1,997),
  (10,1,999),
  (10,1,1000),
  (10,1,1001),
  (10,1,1002)
]

theorem residual_slot_count : Fintype.card (Fin 54) = 54 := by decide

theorem wheel_slot : residualTypes 0 = (10,1,1003) := by decide

end DiskCovering.N11.ResidualInput
