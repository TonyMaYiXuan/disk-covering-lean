module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Rows
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Rows
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block000
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block000
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block001
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block001
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block002
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block002
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block003
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block003
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block004
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block004

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers

def payloads : Array Exact.Certificate.CompactStream.Payload :=
  DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block000.payloads ++
  DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block001.payloads ++
  DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block002.payloads ++
  DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block003.payloads ++
  DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Shards.Block004.payloads

attribute [irreducible] payloads

def payloadAt (k : Fin 114) : Exact.Certificate.CompactStream.Payload :=
  payloads.getD k.val ⟨0, ""⟩

set_option maxRecDepth 100000 in
theorem acceptedAt : ∀ k : Fin 114, acceptsStream (payloadAt k) = true := by native_decide

attribute [irreducible] payloadAt

def bank := Exact.Certificate.IndexedBlocks.flattenCheckedLists check
  (List.ofFn fun k : Fin 114 => certifiedStream (payloadAt k) (acceptedAt k))

theorem checked (w : Witness) (mem : w∈bank.val) : check w=true:=
  List.all_eq_true.mp bank.property w mem

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers
