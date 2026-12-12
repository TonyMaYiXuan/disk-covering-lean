module

public import DiskCovering.N30.Lower.B18.Caps.RodPrice
public import DiskCovering.N30.Lower.B18.K10.Directed.Roles
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalRead
open Caps.B18Actual.CapRodPrice
def readLeg : StateT Exact.Certificate.CompactStream.Cursor Option Leg:=do
  let key←Exact.Certificate.CompactStream.readNat
  let wt←Exact.Certificate.CompactStream.readNat
  return ⟨Fin.ofNat 88 key,Fin.ofNat 88 (key/88),1,wt⟩
def packet : StateT Exact.Certificate.CompactStream.Cursor Option Packet:=do
  let den←Exact.Certificate.CompactStream.readNat;let dd←Exact.Certificate.CompactStream.readNat
  let pins←Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt
  let rods←Exact.Certificate.CompactStream.readList readLeg
  return ⟨rods,den,pins,dd,[]⟩
def decode (p : Exact.Certificate.CompactStream.Payload) := (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList packet)).getD []
abbrev Block:={xs:List Packet // xs.all accepts=true}
end DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalRead
