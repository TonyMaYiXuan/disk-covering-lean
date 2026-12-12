module

public import DiskCovering.N29.Lower.B17.K10.Single.NineSupport
public import DiskCovering.N29.Lower.B17.K10.Single.WeightedPhysical
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block009
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block010
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block011
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block012
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block013
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block014
public import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block015
meta import DiskCovering.N29.Lower.B17.K10.Single.NineSupport
meta import DiskCovering.N29.Lower.B17.K10.Single.WeightedPhysical
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block002
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block003
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block004
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block005
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block006
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block007
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block008
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block009
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block010
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block011
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block012
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block013
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block014
meta import DiskCovering.N29.Lower.B17.K10.Single.NineGateBlocks.Block015

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine
abbrev target:=scheme.target
abbrev verified:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.verified scheme
abbrev closedPrice:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPrice scheme
abbrev closedPriceTable:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPriceTable scheme
abbrev closedPrice_eq_table:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.closedPrice_eq_table scheme
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
abbrev Strip := Fin 16
abbrev LocalRow := Fin 8

def stripe (i : Radial) : Strip:=⟨i.val/8,by have h:=i.isLt;omega⟩
def localRow (i : Radial) : LocalRow:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
theorem position : ∀ i : Radial,Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt ((stripe i).val*8) (localRow i).val=i := by decide

def block : Strip→Array ℤ
  | ⟨0,_⟩=>NineGateBlocks.Block000.data
  | ⟨1,_⟩=>NineGateBlocks.Block001.data
  | ⟨2,_⟩=>NineGateBlocks.Block002.data
  | ⟨3,_⟩=>NineGateBlocks.Block003.data
  | ⟨4,_⟩=>NineGateBlocks.Block004.data
  | ⟨5,_⟩=>NineGateBlocks.Block005.data
  | ⟨6,_⟩=>NineGateBlocks.Block006.data
  | ⟨7,_⟩=>NineGateBlocks.Block007.data
  | ⟨8,_⟩=>NineGateBlocks.Block008.data
  | ⟨9,_⟩=>NineGateBlocks.Block009.data
  | ⟨10,_⟩=>NineGateBlocks.Block010.data
  | ⟨11,_⟩=>NineGateBlocks.Block011.data
  | ⟨12,_⟩=>NineGateBlocks.Block012.data
  | ⟨13,_⟩=>NineGateBlocks.Block013.data
  | ⟨14,_⟩=>NineGateBlocks.Block014.data
  | _=>NineGateBlocks.Block015.data

attribute [local irreducible] DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.verified in
theorem bindings (g : Strip) : SingleNine.verified (g.val*8) 8 (block g)=true := by
  fin_cases g
  · exact NineGateBlocks.Block000.certified
  · exact NineGateBlocks.Block001.certified
  · exact NineGateBlocks.Block002.certified
  · exact NineGateBlocks.Block003.certified
  · exact NineGateBlocks.Block004.certified
  · exact NineGateBlocks.Block005.certified
  · exact NineGateBlocks.Block006.certified
  · exact NineGateBlocks.Block007.certified
  · exact NineGateBlocks.Block008.certified
  · exact NineGateBlocks.Block009.certified
  · exact NineGateBlocks.Block010.certified
  · exact NineGateBlocks.Block011.certified
  · exact NineGateBlocks.Block012.certified
  · exact NineGateBlocks.Block013.certified
  · exact NineGateBlocks.Block014.certified
  · exact NineGateBlocks.Block015.certified

def fees (b : Bool) (i j : Radial) := Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.entry (block (stripe i)) (localRow i).val b j

theorem on_edges (b : Bool) (a c : Fine) : SingleNine.priced b a c (fees b (parent a) (parent c))=true := by
  have h:=(of_decide_eq_true (bindings (stripe (parent a)))).2 (localRow (parent a)) b (parent c) (frac a) (frac c)
  rwa [position,address,address] at h

private def feeTable := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.payment fees
private theorem all_closed : ∀ i : Radial, SingleNine.closedPriceTable feeTable i = true := by native_decide

theorem all_paid (g : Strip) (k : LocalRow) : SingleNine.closedPrice fees (Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt (g.val*8) k.val)=true := by
  exact (SingleNine.closedPrice_eq_table fees _).trans (all_closed _)

theorem anchored (i : Radial) : SingleNine.closedPrice fees i=true := by
  exact (SingleNine.closedPrice_eq_table fees i).trans (all_closed i)

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine
