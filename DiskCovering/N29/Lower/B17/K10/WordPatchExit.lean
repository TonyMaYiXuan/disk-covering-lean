module

public import DiskCovering.N29.Lower.B17.K10.WordPatchBank
public import DiskCovering.N29.Lower.B17.K10.Zero.BoxExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (sheet zero_network)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def Physical (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) :=
  ((origins D hb).card=0 → n=29 → Q=Finset.univ\positiveOwners d →
      ∀ p : Central.Classification.SeventeenCentral.Catalog.Pose,Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p → closed (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord C p) bank=false) ∧
  ∀ E : EarOffset (origins D hb) C.frame C.cumulative,
    ∀ src∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.entries C.key (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.actualIndex C E),
    ∀ p : Central.Classification.SeventeenCentral.Catalog.Pose,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p (ear src)=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked →
    Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p →
    closed (packet C.key (ear src) (usedWord (oriented C.cumulative p) (word E))) bank=false

theorem original (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (short : (origins D hb).card=1 → ∀ j,paidRun C.cumulative j≤3) : Physical C := by
  constructor
  · intro none hn full p «matches»
    obtain ⟨V,key,_,cum⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rechart C M hn full p «matches»
    obtain ⟨H,_,_,A,_,⟨Z⟩⟩:=zero_network V (Finset.card_eq_zero.mp none) M cap
    have id : sheet V=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord C p:=by simp only [sheet,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord,key,cum]
    rw [←id];exact graph_closed _ bank verified Z.winds M.covering.1 cap Z.disk Z.bounds
  · intro E src hit p marked «matches»
    have one : (origins D hb).card=1:=by rw [E.sole];simp
    let b:=oriented C.cumulative p
    obtain ⟨H,_,_,T,id⟩:=placed_at C E (source_member E (short one)) hit p marked «matches» M cap
    have minimum : CappedMinimum 29 n r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d):=by
      cases eq:b with
      | false=>exact M
      | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
    obtain ⟨Z⟩:=draw T minimum
    have key : T.pattern=C.key:=Fin.ext (T.original_shape.symm.trans (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.original_orbit hit).2.1)
    rw [←key,←id]
    exact graph_closed _ bank verified Z.winds minimum.covering.1 cap Z.disk Z.bounds
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches
