module

public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Catalog

@[expose] public section

namespace DiskCovering.N27.Lower.B15.Elimination.Ordinary.Residual.B15Ordinary
open DiskCovering.N27.Root (upperRadiusQ)
open DiskCovering.N27.Lower.Residual (Data Placement)
open DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryPhysical

/-- Original source numbering; the final row is raw folded support 1592. -/
def allEntries (i : Fin 574) : DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.Entry 15 := Compact.Residual.B15Ordinary.entries i

/-- The classifier reads the lightweight unique source provider. -/
def allData (i : Fin 574) : Data := Compact.Residual.B15Ordinary.Sources.data i

private theorem allEntries_eq (i : Fin 574) : allEntries i = Compact.Residual.B15Ordinary.entries i := rfl
private theorem allData_eq (i : Fin 574) : allData i = Compact.Residual.B15Ordinary.Sources.data i := rfl

theorem all_data_binding (i : Fin 574) : allData i = (allEntries i).certificate.data := by
  rw [allData_eq, allEntries_eq]
  exact Compact.Residual.B15Ordinary.data_binding i

theorem all_actual_check (i : Fin 574) : (allEntries i).check (upperRadiusQ^2)=true := by
  rw [allEntries_eq]
  exact Compact.Residual.B15Ordinary.actual_check i

theorem all_excluded_framed (i : Fin 574) {actualCount : Nat}
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : DiskCovering.N27.Lower.Residual.OrdinaryEnergy.RVec 15) (origin : ℝ) (reverse : Bool)
    (hp : p.Premises (allData i) C s)
    (ha : ∀ j : Fin 15, p.anchors j.val =
      (Real.cos (framedAngle origin reverse (angles x j)),
       Real.sin (framedAngle origin reverse (angles x j))))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False := by
  rw [allData_eq] at hp
  exact Compact.Residual.B15Ordinary.excluded_framed i C p s x origin reverse hp ha hx hs

end DiskCovering.N27.Lower.B15.Elimination.Ordinary.Residual.B15Ordinary
