module

public import DiskCovering.N18.Lower.Classification.Prepared
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section

/-! Physical short-window constraints before integer DBM propagation.
The long-chord branch is excluded by the entire window's responsibility
budget; a short-arc assumption is not smuggled into the chord estimate. -/

namespace DiskCovering.N18.Lower.Classification
open Root (arcCapA fourRodCap geometric_budget_constants sine_fourRodCap_gt sine_sixRodCap_gt sixRodCap thresholdU)
open Geometry.Basic (length vsub)

open Geometry.UnitDiskVoronoi

noncomputable section

theorem rod_chain_length_le {n : ℕ} (p : Fin (n + 1) → Point) {r : ℝ}
    (_hr : 0 ≤ r)
    (hedge : ∀ i : Fin n, length (vsub (p i.castSucc) (p i.succ)) ≤ r) :
    length (vsub (p 0) (p (Fin.last n))) ≤ (n : ℝ) * r :=
  Geometry.FiniteComplex.FiniteRodArc.fin_rodPath_distance p r hedge

/-- A genuine chain of n rods between the two boundary points bounds the
sine of their complete unwrapped turn difference. -/
theorem rod_chain_sine_le {n : ℕ} (p : Fin (n + 1) → Point)
    {r u v : ℝ} (hr : 0 ≤ r)
    (hedge : ∀ i : Fin n, length (vsub (p i.castSucc) (p i.succ)) ≤ r)
    (hfirst : p 0 = boundaryPoint u) (hlast : p (Fin.last n) = boundaryPoint v)
    (hgap0 : 0 ≤ v - u) (hgap1 : v - u ≤ 1) :
    Real.sin (Real.pi * (v - u)) ≤ (n : ℝ) * r / 2 := by
  have hlength := rod_chain_length_le p hr hedge
  rw [hfirst, hlast] at hlength
  have hsine := Geometry.FiniteComplex.FiniteRodArc.chord_sine_le hgap0 hgap1 hlength
  linarith

/-- The same sine bound has two possible chord branches. The upper endpoint
`1-cap` excludes the long one; the proof explicitly treats both half-turns. -/
theorem turn_lt_cap_of_sine {a cap bound : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1 - cap)
    (hc0 : 0 < cap) (hc1 : cap < 1 / 2)
    (hsin : Real.sin (Real.pi * a) ≤ bound)
    (hstrict : bound < Real.sin (Real.pi * cap)) : a < cap :=
  Geometry.FiniteComplex.FiniteRodArc.shortArc_of_sine cap a hc0.le hc1.le ha0 (by linarith)
    ha1 (hsin.trans_lt hstrict)

/-- Four rods give the original C4 bound on every window shorter than the
excluded long branch. No floating trigonometric comparison is used. -/
theorem four_rod_window (p : Fin 5 → Point) {r u v : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ (thresholdU : ℝ))
    (hedge : ∀ i : Fin 4, length (vsub (p i.castSucc) (p i.succ)) ≤ r)
    (hfirst : p 0 = boundaryPoint u) (hlast : p (Fin.last 4) = boundaryPoint v)
    (hgap0 : 0 ≤ v - u) (hbudget : v - u ≤ 8 * (arcCapA : ℝ)) :
    v - u < (fourRodCap : ℝ) := by
  have hc0 : (0 : ℝ) < (fourRodCap : ℝ) := by norm_num [fourRodCap]
  have hc1 : (fourRodCap : ℝ) < 1 / 2 := by norm_num [fourRodCap]
  have hlong : v - u < 1 - (fourRodCap : ℝ) := by
    linarith [geometric_budget_constants.1]
  have hrod := rod_chain_length_le p hr hedge
  rw [hfirst, hlast] at hrod
  exact Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 4 thresholdU fourRodCap r u v
    hc0.le hc1.le hrU hgap0 (by linarith) hlong hrod (by
      norm_num
      linarith [sine_fourRodCap_gt])

/-- Six rods give C6 for the full seven-responsibility window. This covers
adjacent caps as well as a complete bounded fan. -/
theorem six_rod_window (p : Fin 7 → Point) {r u v : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ (thresholdU : ℝ))
    (hedge : ∀ i : Fin 6, length (vsub (p i.castSucc) (p i.succ)) ≤ r)
    (hfirst : p 0 = boundaryPoint u) (hlast : p (Fin.last 6) = boundaryPoint v)
    (hgap0 : 0 ≤ v - u) (hbudget : v - u ≤ 7 * (arcCapA : ℝ)) :
    v - u < (sixRodCap : ℝ) := by
  have hc0 : (0 : ℝ) < (sixRodCap : ℝ) := by norm_num [sixRodCap]
  have hc1 : (sixRodCap : ℝ) < 1 / 2 := geometric_budget_constants.2.2.2.2.1
  have hlong : v - u < 1 - (sixRodCap : ℝ) := by
    linarith [geometric_budget_constants.2.2.2.1]
  have hrod := rod_chain_length_le p hr hedge
  rw [hfirst, hlast] at hrod
  exact Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 6 thresholdU sixRodCap r u v
    hc0.le hc1.le hrU hgap0 (by linarith) hlong hrod (by
      norm_num
      linarith [sine_sixRodCap_gt])

end
end DiskCovering.N18.Lower.Classification
