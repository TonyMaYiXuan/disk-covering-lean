module

public import DiskCovering.N29.Lower.B17.K10.Single.OuterGate

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (FourStarFeasibility innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

theorem lower_area_strong (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (one : (origins D hb).card=1) :
    (26817/1000:ℝ)<∑ f∈innerRows D,area T d f := by
  simpa [goal] using area_of_fees fees on_edges anchored D M A P hb hn coarse cap T pos one

theorem lower_area (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (one : (origins D hb).card=1) :
    (13401/500:ℝ)<∑ f∈innerRows D,area T d f := by
  exact lt_trans (by norm_num : (13401/500:ℝ)<26817/1000) (lower_area_strong M A P hn coarse cap T pos one)

theorem degree {x y z : Fin n} (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (one : (origins D hb).card=1) (known : FourStarFeasibility D x y) (deep : z∈({x,y}:Finset (Fin n))) :
    5≤(neighbors D.labels.1 z).card := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  exact (known z deep).2 ⟨T,pos,(lower_area M A P hn coarse cap T pos one).le⟩

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
