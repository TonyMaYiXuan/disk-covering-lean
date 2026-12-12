module

public import DiskCovering.N29.Lower.B17.K10.Single.EightGateCore
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block009
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block010
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block011
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block012
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block013
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block014
public import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block015
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateCore
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block002
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block003
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block004
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block005
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block006
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block007
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block008
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block009
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block010
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block011
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block012
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block013
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block014
meta import DiskCovering.N29.Lower.B17.K10.Single.EightGateBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
abbrev Strip := Fin 16
abbrev LocalRow := Fin 8

def stripe (i : Radial) : Strip:=⟨i.val/8,by have h:=i.isLt;omega⟩
def localRow (i : Radial) : LocalRow:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
theorem position : ∀ i : Radial,Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt ((stripe i).val*8) (localRow i).val=i := by decide

def block : Strip→Array ℤ
  | ⟨0,_⟩=>EightGateBlocks.Block000.data
  | ⟨1,_⟩=>EightGateBlocks.Block001.data
  | ⟨2,_⟩=>EightGateBlocks.Block002.data
  | ⟨3,_⟩=>EightGateBlocks.Block003.data
  | ⟨4,_⟩=>EightGateBlocks.Block004.data
  | ⟨5,_⟩=>EightGateBlocks.Block005.data
  | ⟨6,_⟩=>EightGateBlocks.Block006.data
  | ⟨7,_⟩=>EightGateBlocks.Block007.data
  | ⟨8,_⟩=>EightGateBlocks.Block008.data
  | ⟨9,_⟩=>EightGateBlocks.Block009.data
  | ⟨10,_⟩=>EightGateBlocks.Block010.data
  | ⟨11,_⟩=>EightGateBlocks.Block011.data
  | ⟨12,_⟩=>EightGateBlocks.Block012.data
  | ⟨13,_⟩=>EightGateBlocks.Block013.data
  | ⟨14,_⟩=>EightGateBlocks.Block014.data
  | _=>EightGateBlocks.Block015.data

attribute [local irreducible] DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.verified in
theorem bindings (g : Strip) : SingleEight.verified (g.val*8) 8 (block g)=true := by
  fin_cases g
  · exact EightGateBlocks.Block000.certified
  · exact EightGateBlocks.Block001.certified
  · exact EightGateBlocks.Block002.certified
  · exact EightGateBlocks.Block003.certified
  · exact EightGateBlocks.Block004.certified
  · exact EightGateBlocks.Block005.certified
  · exact EightGateBlocks.Block006.certified
  · exact EightGateBlocks.Block007.certified
  · exact EightGateBlocks.Block008.certified
  · exact EightGateBlocks.Block009.certified
  · exact EightGateBlocks.Block010.certified
  · exact EightGateBlocks.Block011.certified
  · exact EightGateBlocks.Block012.certified
  · exact EightGateBlocks.Block013.certified
  · exact EightGateBlocks.Block014.certified
  · exact EightGateBlocks.Block015.certified

def fees (b : Bool) (i j : Radial) := Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.entry (block (stripe i)) (localRow i).val b j

theorem on_edges (b : Bool) (a c : Fine) : SingleEight.priced b a c (fees b (parent a) (parent c))=true := by
  have h:=(of_decide_eq_true (bindings (stripe (parent a)))).2 (localRow (parent a)) b (parent c) (frac a) (frac c)
  rwa [position,address,address] at h

private def feeTable := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.payment fees
private theorem all_closed : ∀ i : Radial, SingleEight.closedPriceTable feeTable i = true := by native_decide

theorem all_paid (g : Strip) (k : LocalRow) : SingleEight.closedPrice fees (Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt (g.val*8) k.val)=true := by
  exact (SingleEight.closedPrice_eq_table fees _).trans (all_closed _)

theorem anchored (i : Radial) : SingleEight.closedPrice fees i=true := by
  exact (SingleEight.closedPrice_eq_table fees i).trans (all_closed i)

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
