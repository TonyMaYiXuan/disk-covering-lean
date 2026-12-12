module

public import DiskCovering.N29.Lower.B17.Valence.PaidData
meta import DiskCovering.N29.Lower.B17.Valence.PaidData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanCentral Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanFine Fan.B17Unit22.FanSample Exact.Interval.ScalarTrigInterval
open DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample
def lookup (μ : Nat→Int) (s : Step) := packets.find? fun t=>decide (t.delta=(μ (17+s.shell):ℚ)/100000)
def chosen := lookup atNode
def fareAt (μ : Nat→Int) (s : Step) := full (lookup μ s) s
def fare := fareAt atNode
def first := (runs sourceWord).head!
def tail := (runs sourceWord).drop 1
def shapeAt (μ : Nat→Int) (w : List Int) (s : Step) := portTrace w s && Fan.B17Unit22.FanCoarse.pathOK s &&
  match lookup μ s with
  | none=>decide (μ (17+s.shell)=0)
  | some t=>decide (t∈packets ∧ t.delta=(μ (17+s.shell):ℚ)/100000 ∧ 1∉slots s)

def inputsAt := shapeAt atNode
def inputsFor := inputsAt sourceWord

theorem facts : runs sourceWord=first::tail ∧ joined first.last tail first.first ∧
    ((runs sourceWord).flatMap slots).Perm (1::ordinary) ∧
    (runs sourceWord).all inputsFor=true ∧ outerRows sourceWord=true ∧
    floor=lower (fare first) (tail.map fare) ∧
    sourceCeiling+221/10000 < 2*(price:ℚ)*piBounds.lo+(floor:ℚ)/unit := by native_decide

theorem representative : let t:=packets[0]!
    t.delta= -3/25 ∧ t.bankOK=true ∧ t.portOK=true ∧ t.radialRow 19=true := by native_decide
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid
