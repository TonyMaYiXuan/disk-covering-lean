module

public import DiskCovering.N29.Lower.B17.Valence.GridData
meta import DiskCovering.N29.Lower.B17.Valence.GridData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
open DiskCovering.N29.Lower.B17.B17Unit22 (codeAt words)
open Fan.B17Unit22.FanCentral Fan.B17Unit22.FanWords

def exampleWord : List Int := [0,2,3,4,5,7,8,10,13,15,17]
def examplePlan : Policy := policies[76]!
def exampleFace : Payment := ((currentRows exampleWord).find? (fun p=>decide (p.id=17))).getD default
theorem representative : words[6790]?=some exampleWord ∧ codeAt 6790=8 ∧ (6790,76)∈routes ∧
    exampleFace∈currentRows exampleWord ∧ exampleFace.id=17 ∧ examplePlan.which exampleFace=0 ∧
    (packet supports 0).1=angles examplePlan.price exampleFace ∧
    (packet supports 0).1.bound (packet supports 0).2=true := by native_decide
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
