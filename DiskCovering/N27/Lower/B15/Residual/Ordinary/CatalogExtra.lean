module

public import DiskCovering.N27.Lower.B15.Residual.Ordinary.Catalog

@[expose] public section

namespace DiskCovering.N27.Residual.B15Ordinary
open OrdinaryPhysical

/-- Original source numbering; the final row is raw folded support 1592. -/
def allEntries (i : Fin 574) : GeneralOrdinaryPhysical.Entry 15 := Compact.entries i

/-- The classifier reads the lightweight unique source provider. -/
def allData (i : Fin 574) : Data := Compact.Sources.data i

private theorem allEntries_eq (i : Fin 574) : allEntries i = Compact.entries i := rfl
private theorem allData_eq (i : Fin 574) : allData i = Compact.Sources.data i := rfl

theorem all_data_binding (i : Fin 574) : allData i = (allEntries i).certificate.data := by
  rw [allData_eq, allEntries_eq]
  exact Compact.data_binding i

theorem all_actual_check (i : Fin 574) : (allEntries i).check (upperRadiusQ^2)=true := by
  rw [allEntries_eq]
  exact Compact.actual_check i

theorem all_excluded_framed (i : Fin 574) {actualCount : Nat}
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : OrdinaryEnergy.RVec 15) (origin : ℝ) (reverse : Bool)
    (hp : p.Premises (allData i) C s)
    (ha : ∀ j : Fin 15, p.anchors j.val =
      (Real.cos (framedAngle origin reverse (angles x j)),
       Real.sin (framedAngle origin reverse (angles x j))))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False := by
  rw [allData_eq] at hp
  exact Compact.excluded_framed i C p s x origin reverse hp ha hx hs

end DiskCovering.N27.Residual.B15Ordinary
