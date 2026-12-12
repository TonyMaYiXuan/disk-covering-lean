module

public import DiskCovering.N29.Lower.B17.K10.Single.EightGate
public import DiskCovering.N29.Lower.B17.K10.Single.EightWallet

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner innerRows)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped Classical BigOperators
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
theorem weighted_quarter_strong (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q)
    (P:ShellPatch (positiveOwners d) Q D.labels.1) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f)) (one:(origins D hb).card=1) :
    (2484265/100000:ℝ)<(∑ f∈innerRows D,area T d f)-(1/4:ℝ)*(∑ f∈innerRows D,ownerAngle d f) := by
  simpa only [scheme,Support.eta,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.area_of_fees scheme fees on_edges anchored D M A P hb hn coarse cap T pos one

theorem weighted_quarter (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q)
    (P:ShellPatch (positiveOwners d) Q D.labels.1) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f)) (one:(origins D hb).card=1) :
    (2483165/100000:ℝ)<(∑ f∈innerRows D,area T d f)-(1/4:ℝ)*(∑ f∈innerRows D,ownerAngle d f) := by
  exact lt_trans (by norm_num : (2483165/100000:ℝ)<2484265/100000) (weighted_quarter_strong M A P hn coarse cap T pos one)

theorem degree_max (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q)
    (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (inner:Inner D Q) (one:(origins D hb).card=1)
    (low:5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤8) : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7 := by
  by_contra! bad
  obtain ⟨k,align⟩:=Core.selected C.key low (by omega)
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have lower:=weighted_quarter M A C.patch hn coarse cap T pos one
  have upper:=Core.total C A M hn coarse cap inner k align T pos
  linarith only [lower,upper]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
