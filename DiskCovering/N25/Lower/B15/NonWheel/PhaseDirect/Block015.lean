module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseArea.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block026
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block027
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block028
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block029
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block030
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block030
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block031
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block003
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block004
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block026
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block027
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block028
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block029
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block030
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block030
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block031
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block015
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 217

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block026.signatures,
  .extra PhaseExtra.Wide.Block029.signatures,
  .extra PhaseExtra.Wide.Block030.signatures,
  .main PhaseArea.Block003.shapes PhaseArea.Block003.publication.val PhaseArea.Block003.publication.property,
  .main PhaseArea.Block004.shapes PhaseArea.Block004.publication.val PhaseArea.Block004.publication.property,
  .extra PhaseExtra.Block027.signatures,
  .extra PhaseExtra.Block028.signatures,
  .extra PhaseExtra.Wide.Block031.signatures,
  .extra PhaseExtra.Block029.signatures,
  .extra PhaseExtra.Wide.Block032.signatures,
  .extra PhaseExtra.Block030.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨4935, r"2mw./rwt~=v-;aJq6D=CtOTh9vjnjOo&/f%umq;C0s#O72n7TKLquc:hhacyZ[pqUn0~]C)00jdPdsvQ4BrJ,&rk^mfFPIER!ysD!_i%QJmd,1/?@P4?I0SV&y&qy$=YJ;DeX9ZnJ,2G-t2rznFEr52EhT9c,R$&d=2TL5C&Aq7PQDoRDgj9#K9b(9=_Xz8y,*zzKB)[*dTIxnY*6/[2-ZnbJ7DC90)l%pa;x6VghMC4[I9eP)0%v!*]~fxBBO*HW&KCW*S1C(s8dm7$_4(D?(yS0?*rZ)3*%6AR:qaPfKtU=Ic]d]?zKJAn/A$gh)Vm3.L]m[S!p~!VL(1I7gHk?^c?7B.OJc)ldsab[TI+8_DmCgg~,l*g#n%)dBSZghPI:kBe3w+W=He6^j!5UjdX82w-z!j7PTI5IDe]@R.1$u;rYS,wxXYB;iS2gTVm:Q^FGDTD1?Fs&McI47YA4&rlW+)nJuYX0RD=Bfqym3BYAe0&iOb$@R)k7wt$R3K1a$OHFKvC/7%P6HjmxP%1$Xfdn8RP!n5Bz)YabE]N~+AV5q*KsoyX1YngA5;=Z$r%p+s;Nx~]RM9Q;5HJdqPz?yKZ]_cxJml7ifK3I$4pWQ3CB98FIS[)WCcce12oegy21p6waW(c:BS.bxnurXXB!Iz&ijYD%ew+c20rDJ8&e1a=HXA;:mmLD8W*Wx.HW]Tj3xLbb4kQ4w7zR+YFf&jk3Xl&Q1&RqnKrl+&3G6~n0LphyZ1N8gOTbEdy(EBT0i8TT:8S)F$UqrZ*g$Y#TIs8V05Twc1;@.-QVB)@8Dh]sutz~a%Qj&!zY8M(SBwT)WHnO/fXjD5tQ[;=5SVi5fiz(%0sC~-2vFxjt?hx+]jgD:LV@SjjDi551Rj9vv4^?#Iwz0=Y!QqQ0pQ!=R$$yownK:F3Iqemz+2I[[hrkExX_aT0Yw4zkqpP-9RUlZ552~-I55-W/:Z5_eGeIiz.=Y@x+MhzWLwk5Kyd?:TO9zfWseww=q*%lHmsQe2OJkGHjrGPCPE7/a2(K3!U2^:@SxzNTH@#Q$icLMqZAN-1Mf5;4h#*53ot)u=/RfG1BDJmCXL#pA%Q;3rFN.WFcSzsxQ5Sd&-u#mM?f_VoI#QhwOh7GLWbx,W)UbCNc/7BHSGZf$Opv%@[6JJltCp5EAz+XgOSn%Ag:1-2m,+lh~5+o!Yq.26;-QOVF8+oC.bQ]A[eA,1Qr_]5eg*a&DyebB7:+GCKLn$2pNHWfM9Xp.Bm(LK)?s^8t]Wr3B2P[3qVI$@.xu$7Ncr~5,/(VFDu6Z,aKRQC;W)j%mmN[(ohT1DM8%;(g9$H!V4Cz3lr!93,0Ymv-m+#Q;Ua4uI4MKfuFWZ)NDcswvZNw2s$C2;RflA$BmE~2tYx5VgS(s8S!QZq!6)F[MhgD.Mzl5onR)@2X?fMrVZipNsDjwU~,]!pAJBLF6N7[f-fQ8@[d#G0,%gz*#~OUh#~:6$OA+Z4Y7]A7pep$23=xa#0qfm82,F$fHG3Y2knBm3IbvSs3j0385lAkg8,C(2/rsmwhDqe#vmXjGnxQ?.n]/PIKYq~sSXW;poTy^W(7tLA4&ph=t6segM[E_#vsCTCoP?p?H3HM*+U)Y,V7C:#Q@A7e3!%r)&uD.m/COU!c,mT0I=)PRDiO^.GvXVX-:5!B7(pfWI&YTssd?NPz)YmGAt3$kavZc0^AkXE8_br$Pw:jSIW!^a3CQ=1&It[GBUn*WCXzjNFW9.fx;#sP/N]v4]tL[G6FJ5%mm:92hij.u?F=&D;mgrauD?nlz]M3WIe7!uv24N1*@Z=L!28,AQ9fMAV)w_pbVk&[S;wsa0D1s?E4hndLJS2S.jk4-)UoyvJW]rISoVr2!oPOnUI1aDkcs~t;i_*0szSa1f[S/7lagHFqjx1fYB%mhtgmy69A#u0Gp3IH.t*M4ho@Hp;u7iKqn](nl?wYQVB(XBqx:gg2P3z:=o-5w0%H*3Gr(Ke#XOCS,2_-5DN$ffHIM1Gl82]!VyLX6VA*:4**86nIkF?pcbiQ%:W+Hk?suLau%f%kRH~)aDEsWp7vm7QBFTVvlq/?Bm~p^3G,+^KtLvb3vv-#.BAGG47YspL1*BIg2R=WJ4Ffr9^[+(Z(0EDYzl+^0Gs#CIKc%_U;y26iu?#G*e9MMZ;-Z1oK1p@@i$Cf4hQ2~R6sNmU%^h!96Q+9?5B;*pfZvhjbJi=2=Lo@XTiU2-D^:sV1N?P1i_m-Ljw!.CKrhWl0Y(AiXjT0B!TTdT+~9*?(cr?Rs,v3N?sO5[[RoeCj.8Y19)f-a32uyAf~]qsD^[[hhv,u0Ktxk4YGjA13R4,BxnI*1q2#6-Q-&5.@Zc655WodMMMn9!jLzkg@Z&03n54a5MGQHz)2t.jUehkH:V[ZGJrvh=gOjS!MK34]&I6K0Cf1~Ilm1O1#x_43gX!"⟩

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

def word537 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 2
def word538 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 2).take 10
def word539 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 12).take 2
def word541 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 14).take 1
def word542 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 15).take 6
def word543 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 3
def word545 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 24).take 2
def word546 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 5
def word547 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 31).take 12
def word548 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 2
def word549 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 45).take 5
def word550 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 50).take 4
def word551 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 54).take 23
def word552 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 77).take 19
def word553 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 96).take 7
def word555 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 103).take 12
def word556 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 115).take 8
def word557 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 123).take 1
def word558 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 124).take 1
def word559 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 125).take 2
def word560 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 127).take 12
def word561 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 139).take 10
def word562 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 149).take 4
def word563 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 153).take 20
def word564 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 173).take 20
def word565 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 193).take 2
def word566 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 195).take 20
def word569 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 215).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block015
