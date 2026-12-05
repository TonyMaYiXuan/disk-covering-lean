module

public import DiskCovering.N27.Lower.B15.Residual.Ordinary.Compact.Catalog
public import DiskCovering.N27.Lower.B15.Residual.OrdinaryPhysical

@[expose] public section

namespace DiskCovering.N27.Residual.B15Ordinary
open OrdinaryPhysical

/-- Original source numbering; the final row is raw folded support 1592. -/
def entries (i : Fin 573) : GeneralOrdinaryPhysical.Entry 15 := Compact.entries i.castSucc

/-- The classifier reads the lightweight unique source provider. -/
def data (i : Fin 573) : Data := Compact.Sources.data i.castSucc

private theorem entries_eq (i : Fin 573) : entries i = Compact.entries i.castSucc := rfl
private theorem data_eq (i : Fin 573) : data i = Compact.Sources.data i.castSucc := rfl

theorem data_binding (i : Fin 573) : data i = (entries i).certificate.data := by
  rw [data_eq, entries_eq]
  exact Compact.data_binding i.castSucc

theorem actual_check (i : Fin 573) : (entries i).check (upperRadiusQ^2)=true := by
  rw [entries_eq]
  exact Compact.actual_check i.castSucc

theorem excluded_framed (i : Fin 573) {actualCount : Nat}
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : OrdinaryEnergy.RVec 15) (origin : ℝ) (reverse : Bool)
    (hp : p.Premises (data i) C s)
    (ha : ∀ j : Fin 15, p.anchors j.val =
      (Real.cos (framedAngle origin reverse (angles x j)),
       Real.sin (framedAngle origin reverse (angles x j))))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False := by
  rw [data_eq] at hp
  exact Compact.excluded_framed i.castSucc C p s x origin reverse hp ha hx hs

theorem excluded (i : Fin 573) {actualCount : Nat}
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : OrdinaryEnergy.RVec 15) (hp : p.Premises (data i) C s)
    (ha : ∀ j : Fin 15, p.anchors j.val=(Real.cos (angles x j),Real.sin (angles x j)))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False := by
  rw [data_eq] at hp
  exact Compact.excluded i.castSucc C p s x hp ha hx hs

end DiskCovering.N27.Residual.B15Ordinary
