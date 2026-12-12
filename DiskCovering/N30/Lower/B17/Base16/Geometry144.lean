module

public import DiskCovering.N30.Lower.B17.Base16.Geometry143
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
local notation "r" => optimalRadius M.count

def Readings (w : Leg (original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (F : Double.PairedTen.Six M C six B f g),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B 0 ∧
    ∀e : (((original M).val).Face),IsOwnerFace (original M).val e → ∃(i : Fin 6) (rev : Bool) (K : SixPacket M F false rev) (hb : (((original M).val).B)=16),
      let a:=z M K hb
      let k:=3+i.val
      OriginalEar M C e (realStart rev i) ∧
      (8*(threshold:ℝ)≤valuation a (cycle pin)) ∧
      (∀ v∈[reflected k (k+2),reflected (k+1) k],valuation a (formRod v)≤8*r^2) ∧
      valuation a (triangle (startFace k))=8*B15.PositiveCells.OriginalRows.originalArea M e ∧
      Wired M a cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face] ∧
      PathMap M C rev a cap ∧ ¬∀c∈bills k,Fits a r c

theorem physical (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    Readings M w:=by
  intro C six two
  obtain ⟨B,f,g,F,bare,ears⟩:=actual M hn hB S A C six two
  have hb : (((original M).val).B)=16:=M.trace_initial.symm ▸ hB
  refine ⟨B,f,g,F,bare,?_⟩
  intro e pure
  obtain ⟨k,L⟩:=ears e pure
  obtain ⟨rev,i,eq⟩:=canonical L.lo L.hi
  subst k
  obtain ⟨K⟩:=six_packet M hb F two false rev bare
  obtain ⟨rods,amount⟩:=original_rows M K hb i L
  obtain ⟨wires,walk⟩:=nucleus M K hb hB S two
  have floor:=area_floor M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (data M K)
  exact ⟨i,rev,K,hb,L,floor,rods,amount,wires,walk,fun paid=>
    impossible i _ (by linarith only [M.above_fifth]) (radius_bound M).le paid floor⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end
