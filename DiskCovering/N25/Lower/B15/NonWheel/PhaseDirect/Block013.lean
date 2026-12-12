module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block021
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block022
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block023
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block026
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block027
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block021
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block022
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block023
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block026
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block027
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block013
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 177

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block021.signatures,
  .extra PhaseExtra.Wide.Block025.signatures,
  .extra PhaseExtra.Block022.signatures,
  .extra PhaseExtra.Wide.Block026.signatures,
  .main PhaseArea.Block003.shapes PhaseArea.Block003.publication.val PhaseArea.Block003.publication.property,
  .extra PhaseExtra.Wide.Block027.signatures,
  .extra PhaseExtra.Wide.Block028.signatures,
  .extra PhaseExtra.Block023.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨4225, r"00C1&0RSO?1q1?EG*k%)VE])&*uMY/+t-4+=mV[o@D^bn#+YQ[HCa4iWhdTym4oF#[$@/gCyg;6#0T8tLAV?S8(^O_2gv_k%S/FJA@X-oy!:nf.3KXU0cJ3KL*9QfFCjn]PKBzN0pTV.xH&DoSU^9iz.[*5Xa)ufNsv_0U=]O=0LX$cQ;::YXd4U-OH~jY0LX#u6_As;7*H4?LemgdVF7Gl=5gxqfF=[Ay]!Tm.RConVgjne4p+7aJjfdu@@7V9Kr*Mk)=-MMaal3~Jpv5w8EVyNATonchH/1HL/Y^6Ae=K[AacNj=&U[1VgoJ#LLdygs]m^K(D&cgy/3Gw)jkLFY#0Xs9jAf+3X%gQ,wVRT+jxSjt0(RL(jN/0kpe-k*nsj*7J:o=0th_#Pl=Gdf$0E20:KLaaRo2p8i8rzfT@t8D*.He%msuFh#(eHZNRkQ1*,vN@l=mtqyoeVlgRekq6Hv-Y&i_Tzj+@qjY1w#Kyrk@10g[zZBz@p21Exc@=F7Y0$~B436R#rhzkFpKtVtW-7y,];(+fiqq6e7fr~,,rNr]MyVU;#0#nTR1lOzT9kvNY/sE%Q%sUnkNvIF3fZ%eQE@~02pcRY.8EKdt$pL&2[Jax1YI^+-JI:Xh26P+)Rx_KOK5p:=Or!$yc:%G(V1px9Of-kck,vlsU.^i+K[/mj-FRUwf-hlr9kT&ovZTliF,0)ZWdE,7n0_D_kR;BNI6#s~FfXd$nIJ4cb1(Hn5O@(Dgk-NauuYf_.O7wyR40,Hk?=uUNDSfuA=xX4P._ud6#Ak7up@VxOauj()u4MAy_&Hz[Q8lzwOnIfWc/;7S^:yOfF:YS1Ca!X0DSzLA0Q.W,gl!wIA9cHGP7WQ4uWA^#iM!OkTNv/WT9M10DZ=S2tx.C[R9K:UWzDHgstazAB2H[2~/-:C0YpLk3,7P4wK:x!eYuyCO^&56~LrF7X$U~pd!HMtpN_~2j_B.u8jzY?;CF:!DOI50A)M2Z,kl+90Qt]1V.f2o%*nB!C2rvm+u9b0q_y#,:MO-@FN&VUXVPXC8x^o;FLAg1Lp-m9FP=-Kr+RcLwY^Z5*BaND?zKVKsjpAfMj4kE!qWXgYakvVCF-:=&U[1auntP-V/xl0A/g&0h9w$L.V28qyd=#xjhcFm4F#J++K&ix*0-9:3eAwEKmz4t9IZeFi.!T!?t92a38&,cxk^,vJH]x1vIFFf=@ike(;_6z9=j8O$LbcAc*CF0wBP?c/bFRdY-!vpvDtpfgyn~()B!-0?KGc0m1:.)Mg:ahv3i$#!P;%K&,Q*kO)9.1(.ZL6BsFk($Xd]gAf*J0TDnZX8?N_:wh#6fSW%j?_a3?0i0vD@iF&k1u@826v@g]*7&.f17e6XT[D7@vz84/qw%@Y-jmB$=PmR=j0YwG8BWk-0IY*ROQk^7$j[lR/dJ5:as(xq!w6O@@T*fEDav_=1pHu5llDF:+hCL*?W+2UfqG0S1PTCr4hI3lH;j3*T1R0FId0H5VN=R/T(kv_08B&.1PGF1w=T0sDwz8p?[Iy)8,M/S+Nu.RNFW,[X#@CBhI?k?2.?Q.ZtbvUVYCn#%e97Kft!G3(e8fRsDR21pSk~ZToFYqLPB)G,0O*-0g#c;J:mk*ZB3x_BV+tQ+TVNH]dTGXVxcF!L.tBG073h-$pC5%b:u=;Kps/=tGjP)!]GPw-RLY.4]szpWCEyuoSm^A#8N:F5;96jzorF+Y(yUTKs;0&0uPhIQH&FY[8+(3gjhtlPf7xzIIvN?VLkahu[tjeAY3p8(er+B1P74;H?,F_pv*(xFwQ[IA=9xk0BR0H34]=GAOr(K=iFTd3^G.Q-,Um40k5mkqwMx]-RDl%gaX8?Al3*8!L*.tAbp-U2pzfofew%p+5k.4;_v*J9tdqd=F9RAeLhx,vH/D6g-B@h7/9m2c%(KGE.RR)22f,Jy.j;oKZo,WwowAqNM9.zlrVw;L5;?;$UvzZvkj8~uLKH[AXk[(y?5e1!~!6JBnX8DhWx*t8lCeZc)*+:18/x"⟩

@[no_expose] def decoded : Option (Array Row) := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.decodeBlock banks payload

theorem checked : DiskCovering.Exact.Certificate.IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock accept blockSize :=
  DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

def rows : List Row := checkedBlock.rows.toList

theorem rows_checked : rows.all accept = true := by
  simpa only [rows, Array.all_toList] using checkedBlock.checked

theorem rows_length : rows.length = blockSize := by
  simpa only [rows, Array.length_toList] using checkedBlock.count

/-- The list assembler consumes the same export from packed and array blocks. -/
def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, rows_checked⟩

theorem row_checked (i : Fin blockSize) : accept (checkedBlock.get i) = true :=
  checkedBlock.get_check i

def tickets : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.bindAll rows rows_checked

def word478 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 13
def word479 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 13).take 10
def word480 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 23).take 2
def word481 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 25).take 3
def word482 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 28).take 5
def word483 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 33).take 1
def word484 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 34).take 7
def word485 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 41).take 2
def word486 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 22
def word487 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 65).take 11
def word488 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 76).take 22
def word489 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 98).take 7
def word490 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 105).take 8
def word491 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 113).take 12
def word492 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 125).take 7
def word493 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 132).take 2
def word494 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 134).take 7
def word495 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 141).take 3
def word496 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 144).take 3
def word497 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 147).take 2
def word498 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 149).take 5
def word499 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 154).take 5
def word500 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 159).take 1
def word501 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 160).take 1
def word502 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 161).take 5
def word503 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 166).take 2
def word504 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 168).take 7
def word505 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 175).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block013
