module

public import DiskCovering.N29.Lower.B15.K11.DispatchChains
meta import DiskCovering.N29.Lower.B15.K11.DispatchChains

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
open scoped BigOperators
def groupAt (special : Bool) (c : Fin 7) (z : Nat) : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Group :=
  Fin.ofNat 56 (((if special then 7 else 0) + c.val) * 4 + z)
def qualifies (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (z : Nat) := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.cutoff (4+z)≤DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.ceiling i
instance (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (z : Nat) : Decidable (qualifies i z) := by unfold qualifies;infer_instance
def portOK (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) := decide (∀ (z : Fin 4),qualifies i z.val → ∀ (b : Bool), (b=true → bare i) →
  ∀ c : Fin 7,let g:=groupAt b c z.val
  0≤DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.groupBand g → (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.rowAt g i).isSome=true)
def groupsOK := ∀ n : Responses.Wallet.Index,∀ b∈bands n,∃ c : Fin 7,
  DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.groupBand (groupAt (decide (5≤kind n)) c (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.zeroes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt (word n))))=(b.val:ℤ)
set_option maxHeartbeats 0 in
theorem all_bands : groupsOK := by unfold groupsOK; native_decide

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
