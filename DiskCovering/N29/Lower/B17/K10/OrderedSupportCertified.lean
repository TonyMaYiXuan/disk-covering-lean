module

public import DiskCovering.N29.Lower.B17.K10.OrderedSupportBlocks.Group00
meta import DiskCovering.N29.Lower.B17.K10.OrderedSupportBlocks.Group00
public import DiskCovering.N29.Lower.B17.K10.OrderedSupportBlocks.Group01
meta import DiskCovering.N29.Lower.B17.K10.OrderedSupportBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered
open Geometry.Basic (length vsub)
open B17Unit22.SwitchMatrix
open scoped Fin.NatCast
def supportBank : Array Book := OrderedSupportBlocks.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.SupportBlocks.Group00.bank ++ OrderedSupportBlocks.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.SupportBlocks.Group01.bank
attribute [irreducible] supportBank
def catalogue (j : Nat) := fetchWindow supportBank 100 j

theorem catalogue_checked : (List.range 6557).all (fun j=>decide (catalogue j).inRange)=true := by native_decide

theorem catalogue_physical {p : Nat→Point} {g : Fin 17→ℝ} (G : PhysicalGaps p g) (i : Fin 17) (k j : Nat) (member : j<6557)
    (hit : let t:=forward g k i;((catalogue j).lo.t:ℝ)≤t ∧ t≤((catalogue j).hi.t:ℝ)) :
    let w:=catalogue j
    (w.intercept:ℝ)+(w.site.slope.lo:ℝ)*forward g k i≤length (vsub (p i.val) (p (i+(k:Fin 17)).val))^2 := by
  have checked:=(fetch_valid supportBank 100 j)
  have range:=of_decide_eq_true (List.all_eq_true.mp catalogue_checked j (List.mem_range.mpr member))
  exact ((catalogue j).bound checked.1 checked.2.1 checked.2.2 range hit).trans_eq (physical_chord G k i)
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered
