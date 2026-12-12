module

public import DiskCovering.N29.Lower.B17.Valence.RefitData
meta import DiskCovering.N29.Lower.B17.Valence.RefitData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Refit
open DiskCovering.N29.Lower.B17.B17Unit22 (codeAt words)
open Fan.B17Unit22.FanCentral Fan.B17Unit22.FanWords

def exampleWord : List Int := [0,2,3,5,6,8,8,10,12,14,17]
def examplePlan : Policy := policies[0]!
def exampleFace : Payment := ((currentRows exampleWord).find? (fun p=>decide (p.id=17))).getD default
theorem representative : words[8517]?=some exampleWord ∧ codeAt 8517=10 ∧ (8517,0)∈routes ∧
    exampleFace∈currentRows exampleWord ∧ exampleFace.id=17 ∧ examplePlan.which exampleFace=0 ∧
    (packet supports 0).1=adjustedTerms (examplePlan.coefs exampleFace) examplePlan.price exampleFace ∧
    (packet supports 0).1.bound (packet supports 0).2=true := by native_decide
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Refit
