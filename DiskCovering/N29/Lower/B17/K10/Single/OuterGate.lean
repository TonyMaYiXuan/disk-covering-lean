module

public import DiskCovering.N29.Lower.B17.K10.Single.OuterPhysical
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block009
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block010
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block011
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block012
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block013
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block014
public import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block015
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterPhysical
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block002
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block003
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block004
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block005
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block006
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block007
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block008
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block009
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block010
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block011
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block012
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block013
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block014
meta import DiskCovering.N29.Lower.B17.K10.Single.OuterGateBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
abbrev Strip := Fin 16
abbrev LocalRow := Fin 8

def stripe (i : Radial) : Strip:=⟨i.val/8,by have h:=i.isLt;omega⟩
def localRow (i : Radial) : LocalRow:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
theorem position : ∀ i : Radial,Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt ((stripe i).val*8) (localRow i).val=i := by decide

def block : Strip→Array ℤ
  | ⟨0,_⟩=>OuterGateBlocks.Block000.data
  | ⟨1,_⟩=>OuterGateBlocks.Block001.data
  | ⟨2,_⟩=>OuterGateBlocks.Block002.data
  | ⟨3,_⟩=>OuterGateBlocks.Block003.data
  | ⟨4,_⟩=>OuterGateBlocks.Block004.data
  | ⟨5,_⟩=>OuterGateBlocks.Block005.data
  | ⟨6,_⟩=>OuterGateBlocks.Block006.data
  | ⟨7,_⟩=>OuterGateBlocks.Block007.data
  | ⟨8,_⟩=>OuterGateBlocks.Block008.data
  | ⟨9,_⟩=>OuterGateBlocks.Block009.data
  | ⟨10,_⟩=>OuterGateBlocks.Block010.data
  | ⟨11,_⟩=>OuterGateBlocks.Block011.data
  | ⟨12,_⟩=>OuterGateBlocks.Block012.data
  | ⟨13,_⟩=>OuterGateBlocks.Block013.data
  | ⟨14,_⟩=>OuterGateBlocks.Block014.data
  | _=>OuterGateBlocks.Block015.data

attribute [local irreducible] verified in
theorem bindings (g : Strip) : verified (g.val*8) 8 (block g)=true := by
  fin_cases g
  · exact OuterGateBlocks.Block000.certified
  · exact OuterGateBlocks.Block001.certified
  · exact OuterGateBlocks.Block002.certified
  · exact OuterGateBlocks.Block003.certified
  · exact OuterGateBlocks.Block004.certified
  · exact OuterGateBlocks.Block005.certified
  · exact OuterGateBlocks.Block006.certified
  · exact OuterGateBlocks.Block007.certified
  · exact OuterGateBlocks.Block008.certified
  · exact OuterGateBlocks.Block009.certified
  · exact OuterGateBlocks.Block010.certified
  · exact OuterGateBlocks.Block011.certified
  · exact OuterGateBlocks.Block012.certified
  · exact OuterGateBlocks.Block013.certified
  · exact OuterGateBlocks.Block014.certified
  · exact OuterGateBlocks.Block015.certified

def fees (b : Bool) (i j : Radial) := Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.entry (block (stripe i)) (localRow i).val b j

theorem on_edges (b : Bool) (a c : Fine) : priced b a c (fees b (parent a) (parent c))=true := by
  have h:=(of_decide_eq_true (bindings (stripe (parent a)))).2 (localRow (parent a)) b (parent c) (frac a) (frac c)
  rwa [position,address,address] at h

private def feeTable := SingleOuter.payment fees
private theorem all_closed : ∀ i : Radial, closedPriceTable feeTable i = true := by native_decide

theorem all_paid (g : Strip) (k : LocalRow) : closedPrice fees (Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt (g.val*8) k.val)=true :=
  (closedPrice_eq_table fees _).symm ▸ all_closed _

theorem anchored (i : Radial) : closedPrice fees i=true :=
  (closedPrice_eq_table fees i).symm ▸ all_closed i

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
