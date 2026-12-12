module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block018
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block019
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block020
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block021
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block021
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block022
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block023
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block024
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block018
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block019
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block020
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block021
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block021
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block022
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block023
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block024
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block012
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 245

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block018.signatures,
  .extra PhaseExtra.Wide.Block020.signatures,
  .extra PhaseExtra.Wide.Block021.signatures,
  .extra PhaseExtra.Block019.signatures,
  .main PhaseArea.Block003.shapes PhaseArea.Block003.publication.val PhaseArea.Block003.publication.property,
  .extra PhaseExtra.Wide.Block022.signatures,
  .extra PhaseExtra.Block020.signatures,
  .extra PhaseExtra.Wide.Block023.signatures,
  .extra PhaseExtra.Wide.Block024.signatures,
  .extra PhaseExtra.Wide.Block025.signatures,
  .extra PhaseExtra.Block021.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨6266, r"00C1&0RS,i1q1?EG.69GVE],&?;v]ebAEgGahr[Z;QeYEUSAIV4s&?Y0R/hJH,7iA#[y2wai9w(8L,C/1@*Jc/ks?yfk2/G,=dN:Szr&bb^5Senk#][G:gvyK7W/VloZH,KJAzfr9!n_fcl.s0Qvt~[*1%f0]eh]zBU8$fcu?M]xt)ZYH0w./N.Y6Z(uxM$bn59]sm)zEDl,5hBv;~)S5y@QNchUckfAq/4b,SCIVv%2g3n29^%Q8n_Gb7LJGiu#f^O[1R5R#!Eph@8W1/[yhI:;&w_]3?#T;z2oEa8AQ~]4Pjtahx5y7T4l])L/Mxa~NF!Lqf_=1@2Bim(1O)A,AU+5QCv]*aK-R_IIB)boKx07*:fS*_$_Y^unAw~JZ=YWq3m9:=EI/$FTIIZiuz:@XLjuwT/WXUKRsz8Ve@PBQL1aV2GxosVNEpEc3ytUnF#foYKr)b:i~_d-m?mZ[2nJXA-EWI$Mgu7GITeH*eDhF[H_9Lo5FrCM1vfY11C(w*6vhMMm7t%XFPcDd@(qM+ybKZnmk/XUIY3Y@N2QR(ssg1v73*dRs6b7h4MUoP(t$/$#tAMnIAM%6Wos_sVTyqOW(-Qm!A_^QQZtPJAX:$@1L-6aZZ.;Bq)[IaW(X((69?WyWnfew.G$:[Mr.JJ1aN^B-4-TJ/YVF4G8hJ2bAb6EbvKUjGl2R,1C,YV4p0N)hz;a[V5&ev,.IO04uc7C3ns#W+-]DWz%mr;e.A&Ga$fFl!dek?5C*d5[*UGwfHseo/09BC1sLI!u4Dbr.S7b(O&~2oVLU*gU?0#82arM:(zgMV/q,p5jU30FrRa;W3u(N?Y/_4n-~]i$1MX_7K%iEJ(0Z[oX1s%mkr8(=Y5t4853aZYSP.P1fX@Zn6bIF[Fh3][yx$Baa-Kv9Awr5k9T&al2pORvFX:Q9pe-BHKhb#U&XqxV0$=P)sJ=Q/poM[zvA_RZ09i^b25^_j!2wVD1Q7xPU=8czbr/b[Zi~ghnr%KZoDY!zi9k(O)B!RCq*m!YfXM.,6JqmtAP@_x&E[QC0gS*Vx/*Xlz*RXMAT4h5K(s(Ir~x,FF5YYzj2*%V]dw;Jstfl;7Qbi(a1^nmo8:Vn7RqFf2A@+:;P5.DRva#)Yy3zCj1$fRG.c99N*SU7A3RhcamKB6n48sj#/@a4A*WU8jyN(0Sur_Vm(4Ia$,r6G)C~fL1wsUOZV(=e454(W.d72:?.FmP29O.4D.Jt0K%u&;&pTla]LqxTLG;GT7T^!hEF/)berW*v2#5g-ciRil34^P,;,v)q7;=kSmrM94SXOo3x;X=R:d&tA@PSo+i9a]60rytG0wny:)DPcS--4eBgg7sztD[(nW-q:)t?(EE+**hUJkG/38e9j-d^DcN?2eFjgEvZp77gQp(sCf=9e??[Kr,b4w1CTYW&.Y&qPQ^SyL8BrA5V~41qZE:ElvZ1z![q%/ko#538.(pMHzO)2iN;@,e]8[[S^%TK#(E-d1in.K)?mg34+N21DZf(fWT!/mJSqzD4-UOk[DMm1i$wI4q?i#yuDF9DO1:ZP$5MjmzrR(tN![DAQnb9z.q&OJ1+_@Fdqmn7uXN6.,p~aNqB=HQ,FQ9R6_!w5dq_;FSy8~1Odbkn,_o2Z2?&lW#ecPQVJ-l1Cae*E_+PleWJJ.4D7tfH4GAnB49HJXv1tE-^LJ_j1E:Va32@L][29sK!?k92;Q:Ja1H~4jSz1fn!uVce2Q/*qKFG65P;7mUUpzCX(ab]UnVWg#+%xDLjlO)1L)chb@5B-FVG;/:IdmuK3GQ6.UlCEK!@tW=qGdiNe.J@NTHl+1(O8Jp9z#x@yv[36Cn-;TErq6VJvVT1j&JX1IqWy2j&6uzD.Y1EVvF:n;W,-WI#DT9JOc)A0bUR;b,nV6dV/.FdrZ*03ScgyKV:NfR/C%%hq5%76J2w@JnljI%xpQ.sJBmc!5HIK!iZ19r*=O1F-b$A790MU%],f&H;ms/N0xE[EUo%A3q8KvMr/QDggSJD1kVBj8P4j0Qm!D10=N-LIVHns2rpQ0)i_82F;c50Qvc*#bHV)92hGqifH@hGZ2Se=SzYJybu]:7aAO)WFVB/G6EpLof0ttK*8210;[BT52guA2pB:JFcv=.?LuX#cNB]K?zIl20mN4UTqFnX4+I11A9#9]K:b;~%LmGRhy=r25d=grFQ7sQ+!O0wpI,F(ePB4SZ-Ql&fLEvco5aP[B:,7J(YUM/2p%]GWh.h6O=R1-W.qyk7tbw%fcV7C1M3B2I4rAXfUGbdy]y1wWF&y;p=Fb~3*1%/m.5amE8;Ig=&/^ZBCtkr[]tN_1aQBfq4Ix[2imx&-xHZ%A3wYEbPMD@4OkDkow%:zKo5],f[^^q4gky6#bNSOih!p5N6A3oARM1IfYe^g%KX4&;g*p,0rX_A=6,z[1(tJ64p0;HQUfSVHcD@KotzW^!Hn0abb~m+1P_BGRCeEyapKMS=Gsw/FAygXo7]a~QT]-K.Uu4e3uQxSgaP*L2ZtgFUM4F^A?[dR,Y.Z)Md]prFI$1j6hH@AAfYIrKvRD4!N8z0KB)luV4x5/2Jyhy.KNYKGXTn,foeAal:#~@1)Ww9Hy8+ler(bM56glok5+5Qm-!8jd$UY571_=Ce5MHEgJVD4fLRSxrm2FfsrkLvKsG7?6Bl*ypagmI1@Lf;AuMzZWc*s9h#8as8gLAzsvu=T"⟩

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

def word447 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 17
def word448 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 17).take 2
def word449 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 19).take 3
def word450 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 22).take 5
def word451 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 7
def word452 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 34).take 9
def word453 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 2
def word454 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 45).take 6
def word455 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 51).take 8
def word456 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 59).take 1
def word457 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 60).take 2
def word459 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 62).take 1
def word460 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 63).take 7
def word461 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 70).take 1
def word464 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 71).take 1
def word465 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 72).take 15
def word466 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 87).take 9
def word467 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 96).take 2
def word468 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 98).take 4
def word469 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 102).take 8
def word470 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 110).take 1
def word471 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 111).take 6
def word472 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 117).take 24
def word473 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 141).take 18
def word474 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 159).take 33
def word475 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 192).take 32
def word476 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 224).take 14
def word477 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 238).take 7

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block012
