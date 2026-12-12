module

public import DiskCovering.N29.Lower.B17.Central.AnnularWalk

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

structure Tour (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends Chart D Q hb cover where
  path : LocalReplay (origins D hb) frame
  once : chain path.word 17=forward (side (origins D hb) frame 0) 10 ∨
    chain path.word 17=backward (side (origins D hb) frame 0) 10

theorem actual_tour (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hb : (positiveOwners d).card=17) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (H : Observed D Q hb M.covering) : Nonempty (Tour D Q hb M.covering) := by
  obtain ⟨C⟩:=H
  have hi:=DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.at_most_two D hb M coarse cap hn.le
  have short : K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have cl : clean (origins D hb):=fun i m=>((enumerate D hb C.patch A short).2 i m).1
  have bal:=balance _ hi cl C.frame C.tip C.key C.pose C.counted
  obtain ⟨T,wrap⟩:=tour _ C.frame bal
  exact ⟨⟨C,T,wrap⟩⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
