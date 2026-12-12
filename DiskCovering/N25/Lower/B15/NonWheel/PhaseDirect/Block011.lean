module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block002
public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block014
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block015
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block016
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block017
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block018
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block016
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block017
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block018
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block019
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block002
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block014
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block015
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block016
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block017
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block018
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block016
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block017
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block018
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block019
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block011
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 298

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .main PhaseArea.Block002.shapes PhaseArea.Block002.publication.val PhaseArea.Block002.publication.property,
  .extra PhaseExtra.Block014.signatures,
  .extra PhaseExtra.Block015.signatures,
  .extra PhaseExtra.Wide.Block015.signatures,
  .extra PhaseExtra.Wide.Block016.signatures,
  .extra PhaseExtra.Wide.Block017.signatures,
  .main PhaseArea.Block003.shapes PhaseArea.Block003.publication.val PhaseArea.Block003.publication.property,
  .extra PhaseExtra.Block016.signatures,
  .extra PhaseExtra.Wide.Block018.signatures,
  .extra PhaseExtra.Wide.Block019.signatures,
  .extra PhaseExtra.Block017.signatures,
  .extra PhaseExtra.Wide.Block020.signatures,
  .extra PhaseExtra.Block018.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨7497, r"00C1&0RTG51q1?EL_UpGQ2+!(=_~d:+v@JpV62,~]gdsoCY(7ic-w=!lLwrh?iNAwUrYzw84wXYC-i[mJ+_Y4:uR6~Abj?kRegXonSrT63l3[sH=*6]=/yobt*Qg5K-%F?-38Xnz.p~~ARk_$TnFCMIq2ToFgYL&Q^5p&jr^_Qk?]:gCQmm31[J/TH6R6o]V*?fl^38gW*5o.eh;P5sz7GY0?t4Me#lG@-Ghq/=I(t!Jni~HvVeR+4i8!YTnGh,[yd%e0I.Mi9x(@*mKp.6VA605hzzg8KL[@E9gAV[BcKaHiI4uEeJzLRNbupHj@:OypzNP$-edT/qyv(G9,XifFbuirgEDY@pFpz4[kEk3/m%#27!Sq+V0I7/?5-N4[T%;&76Fj~2FM9Ctx1Nqharxzj?G(lBiV+*/K+-H1*^LxYLp#92o^*HfP63+kHo,C@S?9E$&x?DArzTDR]ix+$S*%z9r$Xn&j5+$]xw[]/BgpP3fdqF!=mVq1Y19aaJVRGUv#e.;O;25feT9fZCeRYZI4RuGnSx1O!Br2eh?pxA@H@]89qt?C.#PB1%v_C86YW;uo+okXTv~d420YoX.%U_3B3;4ZLpOn]SQq1ng#$w?Jt0V0t^X*3m]~MU=V20fUtn/lc#vuXC7g6r+HezfPgILA@E]o22,]Pptu_@&f&,=N[=?v7tqiSo#_AJ0%b:LaMTxwK[0@CY:#aqTFem&A(F5e!6^!(0^9[?2r?i.+i$:QZXJe81A+wxaNuH)hgb_;P24qrs0Kt0E*g,I2~GnCpbWcio:(KGz,8+&;i[JR0:J?7jf5,2ia__N0%ZY?aj1Ll0t8[2((O;W1RC8@sq1#CUBnM&r;uLo69nbDsqc2I31SEKwD[5cQAyRkaDtvdsRN3Dl0ZJa0R5r_EnDK&gb%@Cuo)1&a9LvQgn4/6fbj:I7FoMiTrdt0zOL2K5U?9#Tl-_p1ju#[J6Q1Ofr5B~kPowLU.;!FQ2:3b;GfRNK3rr62SD)vzCb;5q8@0B1MS+u!UKpj+[DjjIr!W!&+VoO98nN2AFO]_PMSfk0%;F*9Wx.AL9c5cI%~m]5QGMILzo(j6cA~!1Ta!aP[)4~f(D.]eYeB~3Md4$q!GpjvFxBgFo3ciA@4]slgX=nn=$8?9t7_!96.p$FGxO0H/1IL1x)b.6(MxcC/-NFU]nwg4r;AZCY96n;ZKG.,?tdzL]r4f2ee5L2nW[o9%qma?uT.8g?:V0[WcaX1YUZA7PbFt!Z76-OU,Bx5DN$f=AKhPW.&v#IYP96rUAi&%ieNF5eRUB80P@G2y]Md4n@xu:8Kfmh$JV]hY1Bp1C;%:4Tb~f:5wUq4qzEtOvBY7dH~Azx=ZC(lh8KUpPNJh2y)/W3[zR5yP&5c0QmuB]J9Eq,jy3#N1v?Jt$$hpf~g7Z^Fi;M50g7uK0pbU39rFm6^g/KasW+iZ(yo~NG_!wTIYuaMBKzK;_%K4vRpSD5E)bE6c7Sq&k,CT!TRUN?x&jMHiGk9*FG=-?T2~c7&M)G3/%1a1L_C#RxDabV:0t7Bkmv]nxcW8BN2l8U@zJk9SgAqLD.*4fUrUEl$tB;P!i4sC==GCpbyRq693R@9H.Av*+vSWK+Off1!axM-RywkloL.[46v9CX:c/eAqZd=FjRzvFhm0[&F#0-fMw/Dd@+kka904;Fdz(_RDd!d*=2jZ5yk?3WEk~;*p.PPQNUzD1@^4O1$a725[lu3W(EibTNb@REodnU5Wol[w&o$6;7.NL^H-=r7(@*OAg=pk5D&TIz^:GVgN]J@#Atv%l!b6SK/lRm:O9pI1Bf&O)?wi&GB4aGfdK^F1ME6a+e]Y=r/A^-2Km5!3+n-F2p8=qFkuW2yz[Njp/wwUJ]E..2ju]N2iUkQ-NUN~hy&-5ey)K02MB;F-E,RGc(5OC22~h.K5QSC.Ul;W%eM!DBn4%Fll?D^K%hhc8(+98Z=_dUSvf#URFXhG0EE8d7yN/va0ky2WT?rX7YGCEO6e#V=nAmoP7i26fDfMz?*00ZLJRHz:~dsdaQG+#Q(Vyjl*3X)a6Bjv!IH;n#Bxo87$?h:ZoMIa15f0P48j7z,;%B511cf_B~%k!=tX&-O&^/2YYde=fqCeG34-MpApw;[3=%~:oJ0m%5Euj[U^=jefS=e$*t]/8N-n_N0OW*[m.Ca;%K7kALh.d3pf3mp0R,/w2t*e[O?edl)xLg[fLz2A[S^h#teuP6.dEm*[Zpy&j3P+=DG20wt7P)IS[f0az%0G.eAIx/3AV_c3W5!yuoGtF?HzXPUK_w2n.w4#Xy61zBNPycVge(Uoyl1W1R47[TQ_]duqu:L6.as-SP7B]FW)uLcs=i3h!9If@vpw/UfU05TSZ]MAVMGzv]gtPV=cV+o.UR~Q~Cg30Q#081A+@kpcq,/H[@O=Z4h[IN43c$AJ~tZb[$]tK((_ZSb*BJkMval5&.xP.~IQZ#0O#n/S6fQ!mxlc11L0C2!h+=O%oz=],bRkkU1#P.iI&3G=Yy7WELU@9te@,oCnr$FdP?;-iD:wgrUu/YWi3g0=DZkv1knFr;#*R&B.F7oP?s~:g34R#wHD[kU11O0-cXtddLe1ExB;[V4Eb6!P[I;hYcivk6VH]s0D,;LB/:oe8AcJ*_[O7hpyVX1.,(4!Qp.%4MBn+K;QA[1QUSCQ~[t3Vgo7%%wiqL&.joi&@oMVs8B2fgbP?g3AxA&PTBd8%wE?l2f;(=+.0.AV9lHdAU,fw/0HC3LU.rJ6hwAB1Ow.=mABLnjnQ65gQxpv2FNYohzlibtyl=58lBM~YlDR0f=%r^1Bnumv&pigQZStTd$)QvKr%5[ZuGh-*#adGv,+5UKtX261)+m5d;o;[r$B^cfe1iBscv7506EV/&fL9iRvAp-KnpE&S$m,Vz?Md4/%^AVDo@;-ZeKT^)zSR#2RqxBr[?%HGZe-Ko2TW,&[YQ*AV6B_y:wQ;5b!7#0UYHz0Np;BhCu]=1Os&I!U2B]/E-E~2nfMR4TA,Obnv;=YC)NgvK9e:gqwEp9;/BAa4._7?;_4,xDy,4=!@xxSTFzno)z=~D~InM.Kx1RAH+G0[LGBC1%giT6NCe=O5EQJKt3REhfu&^0hI2]yD_v!C.raol^Z8;A@8jN9ts2~WE_5A3QqOym%w:~,n.+tfP8;$4zmLYr2&+bPzF:I(nu84-18%CBxd#OZ(j_]VNy]!2!Lw#2r&RszI.JhfeAsS-ZzJWL--iZGU9,qeLz=1G9q1DJLmGil:&76a)qENZh/i-7pVc1O3)0.480H-J3upNAoe%UP-($*KtW3(0RaIa0%U"⟩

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

def word418 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 5
def word419 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 5).take 17
def word420 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 22).take 16
def word421 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 38).take 3
def word422 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 41).take 9
def word423 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 50).take 17
def word424 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 67).take 1
def word426 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 68).take 4
def word427 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 72).take 7
def word428 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 79).take 23
def word429 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 102).take 26
def word430 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 128).take 5
def word431 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 133).take 21
def word432 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 154).take 35
def word433 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 189).take 8
def word434 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 197).take 7
def word435 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 204).take 10
def word436 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 214).take 8
def word437 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 222).take 19
def word438 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 241).take 9
def word439 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 250).take 3
def word440 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 253).take 2
def word441 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 255).take 7
def word442 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 262).take 9
def word443 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 271).take 1
def word444 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 272).take 10
def word445 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 282).take 7
def word446 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 289).take 9

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block011
