module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block008
public import DiskCovering.N25.Lower.B15.PhaseArea.Block009
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block037
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block038
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block039
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block040
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block047
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block048
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block049
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block050
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block008
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block009
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block037
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block038
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block039
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block040
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block047
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block048
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block049
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block050
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block019
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 234

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .main PhaseArea.Block008.shapes PhaseArea.Block008.publication.val PhaseArea.Block008.publication.property,
  .main PhaseArea.Block009.shapes PhaseArea.Block009.publication.val PhaseArea.Block009.publication.property,
  .extra PhaseExtra.Block037.signatures,
  .extra PhaseExtra.Wide.Block046.signatures,
  .extra PhaseExtra.Wide.Block047.signatures,
  .extra PhaseExtra.Wide.Block048.signatures,
  .extra PhaseExtra.Block038.signatures,
  .extra PhaseExtra.Block039.signatures,
  .extra PhaseExtra.Wide.Block049.signatures,
  .extra PhaseExtra.Block040.signatures,
  .extra PhaseExtra.Wide.Block050.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨6346, r"2mw./ng_t.nFXE&p9P%,p#[7;00o/]1OoyAWC]ocP:4e]e*gzj&S+Qa/EpeqbH^$$!!]iAX5$VtV)Hkg?YdnNG^fZ,P#-syG/P1p,cBzk0Er&@AR/d@JLW)yz/+?_[ab~pfyya:!h,tv.O_El;n1rz=D5H3NwEs;AYc-+E9Z]E[QzWjj(8PIVGs)-(ts;WU;#*XB:w_]s6o?qG6dFzVjkt?/p3WN1LyYho.ewt03ScszitQRu._;BPeMRG]GdL8A7d531Lxl$sQ~/Ag8_gg$S(]7AU0/&K,ohK.[]^dQXnkhYE2+Ew7=11@/,D1$p$eV0A.dA0g]9wE*u0@/E7tHFl0g%z;;#4sDTAk)DSj.3upnASx?Q_2pOyfTVY^BxEZ(xqM8NzenP$C5C@k]9]hsIiqL;4zIp=p/ZQ6dnC6HB9]nI+vChPep*I0^&5t2YGLFa#pJ6&HurC_1VgkvyqM$mVaS1ph%8)M[u:m#!DB%L~u:k_eDF@dfe4vaF0LqqNZX68c10o2O+QbE#LA@1;9HW$o39833$1o:Ymk.fAus_#aCd(Xw5kNpd+hdvrkh3fVH~,c,sfZ^j3tR%vAQnQ.fVBYhwBP(~2-:k6lnm50KE0THrbe1Ti,rMN-sfFD=Ujv;d;En(QeZw%k[EvsKt9Egbs+wl@czYb0mM[R58NR?AP3P*GGJ&PSWl+kApSrff$uAi?d_0Y0Lph9$2A9M5FF2;EkXgY1P)cSz:pYd];-HekB%YQW$gfTd/tU_k;)I+0-GZp@8$4PAH$d]0RXdCXadR%L._;c&B9/^-Sgod5)pEM;iqHjj22o4V6]*ToO^,&L!3lu@Te)WQN(ZG$h=39aD_~afBQf@V5$-OOgvc9[N85k=n59C#DFY,JIAEMc:~2X[3F:#Kp#G:2g(gZNC($UuoQXo:2MFS+Q2;gIEsKiVOO3Y!~pxMs8#I+wGan;%Z]L^^31Rm4V^.BZ7:g.+V#gE[Vq~+2G7_ml;(;A4(Exe#ZbPFY#:ly$b)Po3IV]8f.7b)iSlUz3Jmz3MJNS;8AFMvfGtHp?x~nUs7fRbivei;0GPnFlbQ*GL/KY$OeBUQ.qIZy3;2j(Kp!_rn-?)cCjdmS$iqoZH6F77mIBOaYx,DD#^hwu2Y99j-j^YIApHTzq(Dp^w3uBn8.dB7qmX/.d$fymP,iBCpn[B.51$LZ.plyD4dZ45hPi^^7Z;oTl1jkkeAgTkCkg-QC)LE%f=Gi%V0m4^OlV*=JR9Z4zSP2OheMkIk/GMIdySZZ=2CL;92wRF)P/ZWvH*NQ2FTk1QawqesH@kc1/;4M8wdgMpq/7wIsjxq1[1mRkO[/$8[jtw5HqIej^TR,d&N-hhhTtZ@@P6*!0G=7P/0QJOb5$=/O89ph#Uk1t+c33bPil64~Pz36;QbhX?Xm+I8z8RQe+2-4?1(5CZYCW0:u^~NE^Yd2hWwD,2.==lmLABL54UV#2jEaw=Hlw3ebSc23QWm]$Rv_hUt5t0h9&spknDX!C-P2M80gm9rAv2Ff_H_uM=G1#8(0KbU7yhYM:;eV=Uw[FUvw!(+RZkD2Pk-p0)ur7!!mFe(^uZU=Q.SK25/,!^B0H0+]+vrYH?)A8zR&ePH0Q0rxDxX,*H01LyY8[2hTgiGNxEWPnx&#J_wU6iPsO(M*8BF%wKN80h!V6V:::h#:=2.aneAjsn63&lKP.LgBzN2Ba_fES3W#1C/pk#bm~u5b3dsLsk$LROG=[dBR9wqTVcpCg.Nde8DJ~Kp#F/yYdZ0(;^!;-4h:=-2%/&z.mMsgaP$zsKdk.].XL,5WxuG[~04TArt@7w~xuF1LhrYeqbg:V+#$I51$V]nF*30Sztb/i,7sV1LJ?w[-!6m42*dI;*s;P3wXSkmPIy32s%H^Ak-t:$Uu~.0D$m,dKsYwa1XBXmy=uqfcSx@0:cVIs0PibI8HNYgbkf?kh:TexB4I~DGd5_t_!TI&MG134*d%uF#u#D0Rff:s7S?e*J9wIFb^MO;[2;6r?;Q,2g(_/Dex;mVgupU(+6h:$?brpA41$8eB&74K74HeC:O^p1Lv8#;ZEti1A,F,6zrwQV36vU%nkz$Th@z[RY&$bmIEtXm.*IZY(O%,S?&#K0tbtHS(_QHT:)wUeCCaP+aaPKf)ovS3-4ith5;kVo$[7R1Rp=xgnh&pFiHqrSb;cap9&L=YXS9d+#,$&pabXHW$nU13UpKlhz*#%O/pM$.i.pRBEWr]wS1ole.qM~Y:+$%E#D;V]3474njngDZ2,YQ4B,O=e+(~%gV)KxNCa;!HUDlNYC+VV[*bzV2T_qF%Rc.mbU-KwL-:?nz.i*lD*?W[%m:yKhy&-L*A@yw1-vny#]I/OR^7%9A?[d4*-SA~5Oz&4aNr_~qtzgJ(Ahu@XR2Z]pfZ7_tS_ivr2),/g0!GA#-K5s#SsIH9tSl_c&,L+sCDO!fEi7yMZ6$j662"⟩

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

def word665 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 29
def word666 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 29).take 14
def word667 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 10
def word668 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 53).take 26
def word669 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 79).take 27
def word670 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 106).take 34
def word671 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 140).take 22
def word672 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 162).take 39
def word673 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 201).take 33

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block019
