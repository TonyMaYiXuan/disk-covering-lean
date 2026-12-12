module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansTriangleBank
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansTriangleBank
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
open DiskCovering.Exact.Certificate
def packet:CompactStream.Payload:=⟨12291, String.intercalate "" [
    "00C1&0svrx2L%KJW@Jk)003e[=&?DA1AT!(5Z9On0P_T#fC;8Fm-i%qWq/7b05P!czyb:FKb2uDEkxXkuaO2)J-vTcJqA3d?&j^r1?e.BJplx%jzD7;qfi4D",
    "sKfxdIxPSy[iejaaH3EF6R3m$1iBpn0K$eq05@pf&~3-:bP=m%[2c@fpPVQ6bKCuXJG:80i/?!7yG].H*WBkfP#5-TfIa^(zt9$*ujBx$[_F[X68u05#J.o2",
    "FR!Ek3k&4]0)F?F0EfNM03h#VKm_XX&-dI1Bmh#p#Q+Ge=IV90JJ0_%;S6MNsj1fZh387M5_d0_W?gh&UFUh.Ol~zd)3k[&06"
  ]⟩
def ids:Array ℤ:=packet.decode.getD #[]
def bank:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.lines.attach.toArray
theorem nonempty:0<bank.size:=by native_decide
def index (c:Fin 3) (k:Fin 4097):Fin bank.size:=
  ⟨min (ids.getD (c.val*4097+k.val) 0).toNat (bank.size-1),by have h:=nonempty;omega⟩
def line (c:Fin 3) (k:Fin 4097):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Line:=(bank[index c k]).val
theorem line_mem (c:Fin 3) (k:Fin 4097):line c k∈DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.lines:=(bank[index c k]).property
theorem tags:∀ c:Fin 3,∀ k:Fin 4097,(line c k).count=c.val:=by native_decide
attribute [irreducible] ids packet
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
