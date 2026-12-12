module

public import DiskCovering.N24.Lower.B15.SharpPacket
meta import DiskCovering.N24.Lower.B15.SharpPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B15.SharpOriginal
open Exact.Certificate.CompactStream

def fullFaceData : Payload := ⟨930, "0^8S*009T01q1?ECI$uu002=p9]:b1[10+@xAFB$ieD8zy?1qx)_pnjC/daAdeowIG?h](0eRA*qs%A_5CM45JY!E77!Uz_+cAdDCX6=*e-=cUpX5dVfpXgT02ke:u=Es)1^S0Y1_f+cy1,m95r6/:.se#cRlX5^09zj)XIMw:fEOk~7B:aTh%DCu&GZYIfP;=A]^JL4%/9lT0c6qzjYk:kA]O9900k9jLWH0/FaQP1n1%fT0n;t"⟩

def parsed := parse fullFaceData (readMany (readMany (readMany (DiskCovering.N24.Lower.B15.SharpPacket.readFin 24) 3) 31) 10)

theorem decoded : parsed.isSome = true := by native_decide

def faces (i : Fin 10) : List (List (Fin 24)) := (parsed.getD []).getD i.val []

attribute [irreducible] fullFaceData parsed faces
end DiskCovering.N24.Lower.B15.SharpOriginal
