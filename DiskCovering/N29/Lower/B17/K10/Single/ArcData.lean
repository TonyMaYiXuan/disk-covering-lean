module

public import DiskCovering.N29.Lower.Exact.CirclePhaseSupport
public import DiskCovering.N29.Lower.B17.SecondFrontierTurn
meta import DiskCovering.N29.Lower.Exact.CirclePhaseSupport
meta import DiskCovering.N29.Lower.B17.SecondFrontierTurn

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Arc
open DiskCovering.N29.Lower.Exact.CirclePhaseSupport B17Unit22.SecondFrontier
def bank : Vector Phase 5:=#v[⟨(0/1),(2037/15625),(91729511881/100000000000),(39820806747/100000000000),(1257240457/5000000000000000),(5792360937/10000000000000000),(4586474336809543/5000000000000000)⟩,⟨(0/1),(4074/15625),(68286067/100000000),(73054863313/100000000000),(922622997/1000000000000000),(4311976313/5000000000000000),(682859747377003/1000000000000000)⟩,⟨(1366/15625),(6111/15625),(6740261073/100000000000),(99772585817/100000000000),(3150118039/1250000000000000),(340496889/2000000000000000),(28919654257429/50000000000000)⟩,⟨(3403/15625),(8148/15625),(-68286067/100000000),(73054863313/100000000000),(922622997/1000000000000000),(4311976313/5000000000000000),(28919654257429/50000000000000)⟩,⟨(1088/3125),(2037/3125),(-1/1),(0/1),(0/1),(0/1),(28919654257429/50000000000000)⟩]
def step (h:Fin 5):Fin 6:=⟨h.val+1,by omega⟩
theorem valid : ∀ h:Fin 5,let p:=bank.get h; supported p=true ∧ p.lo=max 0 (1-((10-(step h).val:Nat):ℚ)*gap) ∧ p.hi=min 1 ((step h).val*gap):=by native_decide
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Arc
