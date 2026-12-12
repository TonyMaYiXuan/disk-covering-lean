module

public import DiskCovering.N29.Lower.B17.AngleWholeData
meta import DiskCovering.N29.Lower.B17.AngleWholeData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Whole
open Fan.B17Unit22.FanCentral Fan.B17Unit22.FanWords
def «example» : List Int := [0,2,3,4,6,8,8,10,12,14,17]
def samplePlan : Valence.B17Unit22.ValenceBudget.Refit.Policy := policies[0]!
def sampleFace : Payment := ((currentRows «example»).find? (fun s=>decide (s.id=17))).getD default
theorem representative : words[7179]?=some «example» ∧ codeAt 7179=10 ∧ (7179,0)∈routes ∧
    sampleFace∈currentRows «example» ∧ sampleFace.id=17 ∧ samplePlan.which sampleFace=0 ∧
    (Valence.B17Unit22.ValenceBudget.Grid.packet supports 0).1=Valence.B17Unit22.ValenceBudget.Refit.adjustedTerms (samplePlan.coefs sampleFace) samplePlan.price sampleFace ∧
    (Valence.B17Unit22.ValenceBudget.Grid.packet supports 0).1.bound (Valence.B17Unit22.ValenceBudget.Grid.packet supports 0).2=true := by native_decide
theorem first_chart : (Valence.B17Unit22.ValenceBudget.Grid.packet supports 0).1.bound (Valence.B17Unit22.ValenceBudget.Grid.packet supports 0).2=true := representative.2.2.2.2.2.2.2
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Whole
