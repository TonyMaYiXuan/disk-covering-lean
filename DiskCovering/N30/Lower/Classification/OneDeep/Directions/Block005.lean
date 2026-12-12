module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block005
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"00C1&2LJ(q5fKp(5+D%~00000F984mbWFC$MRjZgVdl6u$7/%g/BOt^Y60^im/8!5^MZKt/Sg8[bf8v-N~vf3w8nR*;q:LO24[POW%G2&R^icn;DX9RmrieF?zhb3PpV@(1a:wb-$q$P)+LuvVbt](6#r5e%JnN2S5rw~?*$B?RCr&%P_TFFqh7Q1b:i1mU8eP8(g#+]nRRv5Cs*%W?=s(*SrA)@ngy?oE;Rqa#h*7;S!(sGjwf45S=peD4@sha@0FYzU36DR,@:j9gjO]5wOY4cRUvioNpD_04E6zaCt#aYb[kYBVWLv?B1I.0rBUH@RTW/iP^9]P1LtF-vUWl:XJnvH@EFUGWtmQyVMO59j!l5_bk9F#OlJ0Qy[N[*Om/?C0cdVZ"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block005
