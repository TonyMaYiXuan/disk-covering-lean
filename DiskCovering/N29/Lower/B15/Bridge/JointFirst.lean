module

public import DiskCovering.N29.Lower.B15.Bridge.JointProposal
meta import DiskCovering.N29.Lower.B15.Bridge.JointProposal

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open scoped Classical
noncomputable section

def checked (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) : Bool :=
  if h : (address i).toNat<91 then
    let k : Key := ⟨(address i).toNat,h⟩
    match Gaussian.run i k with
    | some response => test i k (Gaussian.price response)
    | none => false
  else false

theorem checked_sound {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {g : Run→ℕ} (B : ChargePlacement g r) (ports : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Charges B D) (wallet : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Wallet B)
    (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (same : g=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i) (ok : checked i=true)
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  unfold checked at ok
  split at ok
  · dsimp only at ok
    split at ok
    · exact excludes B ports wallet _ _ _ same ok hr hu
    · exact Bool.noConfusion ok
  · exact Bool.noConfusion ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem first : checked 27=true := by native_decide

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint
