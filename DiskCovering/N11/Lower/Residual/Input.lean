module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.ResidualInput

/-! The 54 noncandidate slots in the exact external certificate: the first
slot is the `(10,1,1003)` wheel and the remaining 53 are the ordinary
residual orbits.  Faces, stresses and leaf trees stay in the external exact
package; this file binds their finite identity to the Lean index. -/

abbrev CaseKey := ℕ × ℕ × ℕ

def residualTypes : Fin 54 → CaseKey := (fun i => match i.val with | 0 => (10,1,1003) | 1 => (9,1,285) | 2 => (9,1,289) | 3 => (9,1,290) | 4 => (9,2,2413) | 5 => (9,2,2415) | 6 => (9,2,2416) | 7 => (9,2,2418) | 8 => (9,2,2419) | 9 => (9,2,2420) | 10 => (9,2,2423) | 11 => (9,2,2424) | 12 => (9,2,2426) | 13 => (9,2,2433) | 14 => (9,2,2434) | 15 => (9,2,2435) | 16 => (9,2,2439) | 17 => (9,2,2479) | 18 => (9,2,2481) | 19 => (9,2,2482) | 20 => (9,2,2485) | 21 => (9,2,2486) | 22 => (9,2,2487) | 23 => (9,2,2492) | 24 => (9,2,2493) | 25 => (9,2,2495) | 26 => (9,2,2498) | 27 => (9,2,2501) | 28 => (9,2,2503) | 29 => (9,2,2505) | 30 => (9,2,2506) | 31 => (9,2,2507) | 32 => (9,2,2508) | 33 => (9,2,2541) | 34 => (9,2,2544) | 35 => (9,2,2545) | 36 => (9,2,2546) | 37 => (10,1,318) | 38 => (10,1,818) | 39 => (10,1,854) | 40 => (10,1,867) | 41 => (10,1,882) | 42 => (10,1,905) | 43 => (10,1,989) | 44 => (10,1,991) | 45 => (10,1,993) | 46 => (10,1,994) | 47 => (10,1,995) | 48 => (10,1,996) | 49 => (10,1,997) | 50 => (10,1,999) | 51 => (10,1,1000) | 52 => (10,1,1001) | _ => (10,1,1002))

theorem residual_slot_count : Fintype.card (Fin 54) = 54 := by decide

theorem wheel_slot : residualTypes 0 = (10,1,1003) := by decide

end DiskCovering.N11.Lower.Residual.ResidualInput
