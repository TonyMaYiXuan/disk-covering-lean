module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateCore
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block009
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block010
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block011
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block012
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block013
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block014
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block015
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateCore
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block002
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block003
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block004
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block005
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block006
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block007
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block008
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block009
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block010
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block011
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block012
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block013
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block014
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGateBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
abbrev Strip := Fin 16
abbrev LocalRow := Fin 8

def stripe (i : Radial) : Strip:=⟨i.val/8,by have h:=i.isLt;omega⟩
def localRow (i : Radial) : LocalRow:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
theorem position : ∀ i : Radial,Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt ((stripe i).val*8) (localRow i).val=i := by decide

def block : Strip→Array ℤ
  | ⟨0,_⟩=>OrbitFanEdgesGateBlocks.Block000.data
  | ⟨1,_⟩=>OrbitFanEdgesGateBlocks.Block001.data
  | ⟨2,_⟩=>OrbitFanEdgesGateBlocks.Block002.data
  | ⟨3,_⟩=>OrbitFanEdgesGateBlocks.Block003.data
  | ⟨4,_⟩=>OrbitFanEdgesGateBlocks.Block004.data
  | ⟨5,_⟩=>OrbitFanEdgesGateBlocks.Block005.data
  | ⟨6,_⟩=>OrbitFanEdgesGateBlocks.Block006.data
  | ⟨7,_⟩=>OrbitFanEdgesGateBlocks.Block007.data
  | ⟨8,_⟩=>OrbitFanEdgesGateBlocks.Block008.data
  | ⟨9,_⟩=>OrbitFanEdgesGateBlocks.Block009.data
  | ⟨10,_⟩=>OrbitFanEdgesGateBlocks.Block010.data
  | ⟨11,_⟩=>OrbitFanEdgesGateBlocks.Block011.data
  | ⟨12,_⟩=>OrbitFanEdgesGateBlocks.Block012.data
  | ⟨13,_⟩=>OrbitFanEdgesGateBlocks.Block013.data
  | ⟨14,_⟩=>OrbitFanEdgesGateBlocks.Block014.data
  | _=>OrbitFanEdgesGateBlocks.Block015.data

attribute [local irreducible] DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.verified in
theorem bindings (g : Strip) : SingleOrbitFanEdges.verified (g.val*8) 8 (block g)=true := by
  fin_cases g
  · exact OrbitFanEdgesGateBlocks.Block000.certified
  · exact OrbitFanEdgesGateBlocks.Block001.certified
  · exact OrbitFanEdgesGateBlocks.Block002.certified
  · exact OrbitFanEdgesGateBlocks.Block003.certified
  · exact OrbitFanEdgesGateBlocks.Block004.certified
  · exact OrbitFanEdgesGateBlocks.Block005.certified
  · exact OrbitFanEdgesGateBlocks.Block006.certified
  · exact OrbitFanEdgesGateBlocks.Block007.certified
  · exact OrbitFanEdgesGateBlocks.Block008.certified
  · exact OrbitFanEdgesGateBlocks.Block009.certified
  · exact OrbitFanEdgesGateBlocks.Block010.certified
  · exact OrbitFanEdgesGateBlocks.Block011.certified
  · exact OrbitFanEdgesGateBlocks.Block012.certified
  · exact OrbitFanEdgesGateBlocks.Block013.certified
  · exact OrbitFanEdgesGateBlocks.Block014.certified
  · exact OrbitFanEdgesGateBlocks.Block015.certified

def fees (b : Bool) (i j : Radial) := Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.entry (block (stripe i)) (localRow i).val b j

theorem on_edges (b : Bool) (a c : Fine) : SingleOrbitFanEdges.priced b a c (fees b (parent a) (parent c))=true := by
  have h:=(of_decide_eq_true (bindings (stripe (parent a)))).2 (localRow (parent a)) b (parent c) (frac a) (frac c)
  rwa [position,address,address] at h

private def feeTable := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.payment fees
private theorem all_closed : ∀ i : Radial, SingleOrbitFanEdges.closedPriceTable feeTable i = true := by native_decide

theorem all_paid (g : Strip) (k : LocalRow) : SingleOrbitFanEdges.closedPrice fees (Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt (g.val*8) k.val)=true := by
  exact (SingleOrbitFanEdges.closedPrice_eq_table fees _).trans (all_closed _)

theorem anchored (i : Radial) : SingleOrbitFanEdges.closedPrice fees i=true := by
  exact (SingleOrbitFanEdges.closedPrice_eq_table fees i).trans (all_closed i)

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges
