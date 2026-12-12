module

public import DiskCovering.N29.Lower.B15.K11.CensusPackedDebts
meta import DiskCovering.N29.Lower.B15.K11.CensusPackedDebts

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits

set_option maxHeartbeats 100000
set_option maxRecDepth 4096

attribute [local irreducible] pool two

def branching (s : Complex) (visible filled : Nat) (forcing : List FaceMask) : List FaceMask :=
  match forcing.head? with
  | some f => if canUse s filled f then [f] else []
  | none =>
    let options := availableMasks s filled
    smallest options ((debts visible filled).map fun i => (adjacent.get i).filter (canUse s filled))

def branchingFast (s : Complex) (visible filled : Nat) (forcing : List FaceMask) :
    List FaceMask :=
  match forcing.head? with
  | some f => if canUse s filled f then [f] else []
  | none =>
    selectRows ⟨fun _ => availableMasks s filled⟩
      (fun i => (adjacent.get i).filter (canUse s filled)) (debts visible filled)

theorem branchingFast_eq (s : Complex) (visible filled : Nat) (forcing : List FaceMask) :
    branchingFast s visible filled forcing = branching s visible filled forcing := by
  unfold branchingFast branching
  cases forcing.head? with
  | some f => rfl
  | none =>
    unfold smallest
    apply selectRows_eq
    intro i
    rw [adjacent_available]
    exact List.filter_sublist

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
