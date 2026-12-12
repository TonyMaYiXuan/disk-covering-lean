module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block004
public import DiskCovering.N25.Lower.B15.PhaseArea.Block005
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block031
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block032
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block033
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block035
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block036
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block037
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block004
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block005
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block031
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block032
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block033
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block035
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block036
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block037
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block017
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 207

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .main PhaseArea.Block004.shapes PhaseArea.Block004.publication.val PhaseArea.Block004.publication.property,
  .extra PhaseExtra.Block031.signatures,
  .extra PhaseExtra.Wide.Block034.signatures,
  .extra PhaseExtra.Wide.Block035.signatures,
  .extra PhaseExtra.Block032.signatures,
  .extra PhaseExtra.Wide.Block036.signatures,
  .main PhaseArea.Block005.shapes PhaseArea.Block005.publication.val PhaseArea.Block005.publication.property,
  .extra PhaseExtra.Wide.Block037.signatures,
  .extra PhaseExtra.Block033.signatures,
  .extra PhaseExtra.Wide.Block038.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨5312, r"2mw./@z);--]?Kz,vs#t.pkaY=&x7t?aS$+[ULd?.OJaa00ip.1OoyARSF0NKxafWzW=hO&pIvV?Rk]=b(VHChISoioyHt#H.]jX]L[LxXHfur52=!GARlh1vhF_QAP/9u(gF8sx1E/G@Oz%U@0M@%o-Q:Oq5/]81NIMdp+1%yQZ44oV2vOjb,+v=0)vrn%6$z2&fpn#E&j?DEI/7z4FJHv4_:Dz7Q@z&Fc3t]5Ex=M0GA?$UQd4r-R@TZy&mum1r&Zn3b6uW9tm;cz(6bzvj+G-7nC],u?3B)reP:R2oixVZ&/(3grasJB3-bDcXR/;Af48BV1EW6or1c;!2V4DnE@o)O_!j^u=Gn]PQcjVPLL13Ee_AH&=,I;*daIvV]RsMh)e.=@IvOw.RX+dx[AmxpA&C~3k*(MA~tf+@EAs_lz^Z7fp_nG&Yl3U0cqp]AT05qm%/3)Loq+^S=p3L+$NKu@e2zfA3@!M&^oGI]Ck],2o!$[.:H^nF+i]8cub%g!C_Z&AYjHf1Qy%EF,jObAHJuZ1+pL&#4DFmz*!*Vc7!X])j:#rR3QrC:0lusQ?%b-A0QPN52R.XKB5#5?R8#09aRm-4Pf)HBd;uOXd%uOz(5Nl=N1o*i3)gwkPoPANI+*!pFs#APzTjBKWN:f-MZet0Q~VJ8A_P#01b~Y0hX^x8&Fds4XWK:8H7s&+A[,5ZC:ku.iI$PfXg)i7s3t=@goClV0@OS$nmeW8vj!S!pTRp//THEiGj:~:zULa3o+yaVPI1rIP!.Mx;#XMISJhd:i]Mo%s[rn9R&+WLmUyQo-_R-hpIwZLLnjUm;$@PpqbyPhrs1PUnY0)W6)DLuAei%rTdz^AAp*f26NB6&p!EZ,c4W[tOGgc133H9[!qUL4$1Rln-+q(O#md1RD9b1*ZgUKKmw!YJ2yY[kL5:?el-+1PmWS.8K(!&lRr*~&cljcHMvd;(-y~^*0YQIA_(0~G;s!0KEcu-g,tp=lRt#1g]i:(!g~ZF4NOJW0h59HEl9i5NCQX*!==6G8e^[if*1lW$XN&l.~Ssj2PQP&Rt=OX39d]I7NCZNFfB%yg6SZR2r~brXmt/7t)%cOv:tSuP)m.6(gF63CfXgzK]k9~t^UhsBuA5Z(KouVgax5%Chu4uH84p_5:W!Hs0yv!pa;1P3Lq@ZKu!Ci0WyZ6Oa#y~-&vbHK&qW8y5Mh~K;hM+.Rj3mN4QnUxtoGGI^@n^RnY0c8W4SI((b0fJj3jHmlXkN=[?~iYz$!m/Zr4wbEga,iP[]V4NJTp*aJct&R^]SJ3phRG/t4MHbaS$:Dm6:ga?bV,[U6+A_[OKo!^Y108FrCcldOj9tcLKjR,YRodWuF)v!H_X%Gj[7HIH,IzT:$gd#;P1L^/,pnuV*57?)z6YzJejsx=#SP#ep6ajHKMqprxC0Ot,AQnv109ipi3k~HB/xazspdZKhU(LXL3mnJ*)ja&j=B~Ca5mWc%%HV!b5I6n:fMnqyj,(6L/E9I6YPAC4/[al,7$:m-?f!PZfL/U?sC$NbzDNWTcx=*[2hXAT=[3pv1L)HMPvrBY[gLG@VF%&:To2Y9LO3t0!=zzp.,q/@0rihZ7tnt~2iG[w/a3E*[v#B):Lta64)SOZKz*uAY@xElv(Q-?0N_vo!gvW^k#IZV0c]U3RU8F[jv=3A9nSJVfjLpgtCa~*2Mtk)eeXV22g(8J4O8/6PC,IMr~=tD8LT=IkQsKEcl&@aIg-.FftXE*Q54uaXapt+/I##Se4YU8lXwo~fr7+*HVnC$?syoc%jv;Q6$J/zhy:m/fI$(zI%WLfj:E%/KxRB@1,L+Dc+~[P0(F3!=@;FDFId;I?#Wp(dKl6MDk?~kSO:=&$OqIuK0qpic~4rP-UGKy-(g&c5Cvj$kNw$Ykq97!fOvgRQ4SCI$bqA@z&t+3]ek0@1Bk(^*o;cGCr~a:C4syjT+rnR51)HTp##Do@HHaP0uf:X7!Qadw]gKmwN8)?.BwXAgy0[[=7zyd2N9;Pe,L*B!hHkq1=VFrU~ZV+1Qtsl92l4gMj$Dyk@P#r$bmtofZS.,p&1e$Rs.1$jbM*Rl1Lk?Xxs[g6e!RrPm^bVAvxgQKy1-b2D*i4TQdRl&.,Rj-NK6Ee5ytPFhC5t$4BN612urlV*[IWI$+4x!A_OyBHnbw?2PW.KP:41YhL9(K0m4f:FG@MpFTef5s:K10NoQ"⟩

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

def word606 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 12
def word607 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 12).take 8
def word608 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 20).take 2
def word609 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 22).take 10
def word610 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 32).take 1
def word611 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 33).take 10
def word612 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 6
def word613 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 49).take 12
def word614 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 61).take 8
def word615 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 69).take 3
def word617 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 72).take 1
def word619 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 73).take 4
def word620 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 77).take 2
def word621 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 79).take 2
def word622 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 81).take 2
def word624 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 83).take 2
def word625 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 85).take 1
def word626 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 86).take 12
def word627 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 98).take 11
def word628 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 109).take 5
def word629 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 114).take 6
def word630 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 120).take 2
def word631 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 122).take 3
def word632 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 125).take 19
def word633 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 144).take 24
def word634 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 168).take 13
def word635 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 181).take 23
def word636 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 204).take 3

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block017
