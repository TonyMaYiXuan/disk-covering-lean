module

public import DiskCovering.N24.Lower.B15.Stride.Network.Block000
public import DiskCovering.N24.Lower.B15.Stride.Network.Block001

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.Data
def networkOffsets : Exact.Certificate.CompactStream.Payload := ⟨887, "0^8S*009Q~2nYxWH3$d=00000ZvZ4wU-*u.,~lbN55=wk1DenX/fP:f+kjYp3oZZ.i~uyg9iyyv2p9_&Kpr3l+AaZ3gJ]$Zfe?rPpql]2hyoG-YmAT%q5w01z$oegLoyUDhyjcS/?6n0.vgcY1KcMGoWM!YM@9,KAP!^a%ErJ*3.gF6fm;@rk?!KK0tNt_5(onj-9wju06,*xkplopMkECwkOYtg1/vq1B*4kU/==@*/z(!a6apawKB5Dv353u90M5B"⟩
def networkStart := networkOffsets.decode.getD #[]
def networkBlocks := [DiskCovering.N24.Lower.B15.Stride.Network.Block000.checked,DiskCovering.N24.Lower.B15.Stride.Network.Block001.checked]
def networkWords := (networkBlocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.rows).flatten.toArray
attribute [irreducible] networkOffsets networkStart networkWords
end DiskCovering.N24.Lower.B15.Stride.Data
