module

public import DiskCovering.N29.Lower.B17.K10.Single.NineGate
public import DiskCovering.N29.Lower.B17.K10.Single.WeightedPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
theorem weighted_nine_strong (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q)
    (P:ShellPatch (positiveOwners d) Q D.labels.1) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f)) (one:(origins D hb).card=1) :
    (232568/10000:ℝ)<(∑ f∈innerRows D,area T d f)-(9/20:ℝ)*(∑ f∈innerRows D,ownerAngle d f) := by
  simpa only [scheme,Fan.B17Unit22.FanLedger.eta,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.area_of_fees scheme fees on_edges anchored D M A P hb hn coarse cap T pos one

theorem weighted_nine (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q)
    (P:ShellPatch (positiveOwners d) Q D.labels.1) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f)) (one:(origins D hb).card=1) :
    (232218/10000:ℝ)<(∑ f∈innerRows D,area T d f)-(9/20:ℝ)*(∑ f∈innerRows D,ownerAngle d f) := by
  exact lt_trans (by norm_num : (232218/10000:ℝ)<232568/10000) (weighted_nine_strong M A P hn coarse cap T pos one)

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine
