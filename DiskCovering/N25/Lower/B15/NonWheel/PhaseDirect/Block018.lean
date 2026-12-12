module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block005
public import DiskCovering.N25.Lower.B15.PhaseArea.Block006
public import DiskCovering.N25.Lower.B15.PhaseArea.Block007
public import DiskCovering.N25.Lower.B15.PhaseArea.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block033
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block034
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block035
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block036
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block039
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block040
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block041
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block042
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block043
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block044
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block045
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block005
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block006
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block007
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block008
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block033
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block034
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block035
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block036
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block039
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block040
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block041
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block042
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block043
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block044
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block045
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block018
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 483

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block038.signatures,
  .main PhaseArea.Block005.shapes PhaseArea.Block005.publication.val PhaseArea.Block005.publication.property,
  .extra PhaseExtra.Block033.signatures,
  .extra PhaseExtra.Wide.Block039.signatures,
  .main PhaseArea.Block006.shapes PhaseArea.Block006.publication.val PhaseArea.Block006.publication.property,
  .extra PhaseExtra.Block034.signatures,
  .extra PhaseExtra.Wide.Block040.signatures,
  .extra PhaseExtra.Wide.Block041.signatures,
  .main PhaseArea.Block007.shapes PhaseArea.Block007.publication.val PhaseArea.Block007.publication.property,
  .extra PhaseExtra.Block035.signatures,
  .extra PhaseExtra.Wide.Block042.signatures,
  .extra PhaseExtra.Wide.Block043.signatures,
  .main PhaseArea.Block008.shapes PhaseArea.Block008.publication.val PhaseArea.Block008.publication.property,
  .extra PhaseExtra.Wide.Block044.signatures,
  .extra PhaseExtra.Block036.signatures,
  .extra PhaseExtra.Wide.Block045.signatures,
  .extra PhaseExtra.Wide.Block046.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨12630, r"2mw./kr!gtlm(0hg#~~G]]-R8js/1Qm.5vsiv=[Vmj#vug9U*Fhy]cNkOhwgk@D9o0s#O82;YcLGeu.z2T;$X^KooEuYVl,c^Gs.(_yM:9GrCIjOUZjUYz?;x6go0@3xfYm;x859yS5Q2bqB4J~TjS2ZTT$0rfs&1Ow;+U?oZ^&z*1^g84uPfPIb#Kp#Go2gncP#k=7lr~/9Ssf&7RfK4C@8L#,)JkTpb0bu5MF:VRZ1Qh^40R)r*oahbaAdp0-P-a0qm?Y]=g#q/GA9~~i[U0h1F:eY02FC&RBoa+B7YGsQIIu^&P#GY7fbl_QbbphaP!:yqA0RBDWT7A+iJ~/tiCPLp&:Dm$g)9E@/zy9;55fY_Ddb,cgptDC5Ef@*O.*jo:r.UZ.Ykr!C_Q2^5DCHqE#jC%G/Tu@k*@qsP,ovf51(4d[2?A+f&uldeS72s+vx-S6aakt=o%tC5FBF~2]9n,?my0hjc_@38h_qn:CM8CIsvlD0Qvf,,9c0;0DK@[Xh3lVat5IefPJ6J&es*92nW?%HTswvmS9M110e/Q2oxWt=Y?^K$@FF&s5Kx5F%5V7K)y*6]mvjP7X=7U54)fxm.:n3KnKr-Qk#Q-A@4IP.b*~8iZ(2L$S4Sq89:-%g5Y34xfBR%,GyD/)Id~^j)EZpNTi]z$dFVJ0&6^Qx!=s+o/A6xWGPecAV5CN]sfYRNdWs+39.=u7sd!j0Qm6ChI.4jK^mj0!2Z#F1LxO./s=tGcitI@1A!xuxzrX-UZCz)wb%;A5km)a0gym44(V&18W5Own0H#h!Ei60w2+&r&]bGrX5t@^T)/Q3d!2w~kVFLDkY%7d-11z;H2@UU,n/mGfPqBK%wgQABni$45EckqrSAcbLZKx40^J9FIC4vYNPs;km/BaW2ape[V_[&x?hqEeU;4.bfPK$L!##o%pr8++aDQl+pabX0qYZ.6BOs9b/omu/gIQ_@1!4o6$KCCAC/Z#/V%K0$!Bk)wq7//qh,iWwt$qriN&r57EVo/1a)C+?#F5J&2a*Rm#0M@gkS-U@59h6O$r0p^[&]G(0I:kUKA]5C43A9Y0uY24k%5pQ@kNj]H/#dab.hOPAPKvl[@mwXfJ75R?sVk-[U3UA52dMq22dkKC:*a;fTkc80Qmx:-tmEYXFPBNCNX3!4oo5[d$5;CL/Xe=.+?~NF#yQ[&I:9KKo68+fIe@mf#C)$F._9hxTFn-AjP^wV!FUhY7b^^klxP@*noXyJQY.4NdWr]H;)W%4gvO?@ZWB.1RX:H$UmS,PyzG&g=(cuKz,bM(:eiwYI7dpr=-.Dg6/)joIpT-xes]huz;apd*=Ao1BJ9mieuapM4EgO$@.ATe-Mp8B;Z8J8v*))qQHG$RR14@u:gD@F#$6GRDuIEDU/5qAe1SXAWATh=t-75M_H4?z~y2t0^1ApxH1qV$A~77eHzF=[2gU6VA~&F06u)Gu,F&MLsB7gLqI;](:eh7A=D,zX[aB$MF.L($&iN,WG+rKkU5)TkP[;X3$lY81-9,W!-D-&Zl5I?0re^ji4;Sw2i3Y,KX7i42hX)^:xbz-3y1-r=lXfaFh=?D5z-q:4URxTH:R1$6+/csncN_FApm8=I0fSbV~6w2I1nQPA8E#UAb^ql!DWr6Bmf?g11_-27#Ju]h&j24I4PlVV4xrw$~3=zB;zT~LlUL~+b9f(I$$h7fUtxy3f0dV6LF2X;0A)mG*!knF_F_cK:bF:0r8Ey7[g_QKo5v9qRo)4fk0%V1qQ1H#1v$bj1.Tc,EO$V%Hsy%ft!G36aklO7sUkxkQ,jI5QGp6z.p!r.$(M2h(A9Mu^Rx5GYmn1-]dY%/mN$G5gY/@2yNZaSm_=pxO~[0H522_)8/J=Yv+.B.PDlehzHrQQ3D7Qu+O2SX*dVkK0FiH4,bNX35E#(*YKBqOzs9?X26#V+]C!r=H[L_j_ql+E@E=NP#JjfyVDZs:uKm~u!utvu;SkzfWY9[2hYdN=dF7!0rxWjb[)OX6bI0Bz=ZQh5R!wGLDJ;Td7T2NmS:4]WdSIGggk&]5k;fi]W/202tBB8Bwo;v1LxO+*g*V.^K1A+1XH~Y]_Tk#1d8,G]!9Xb2M5sq4uN2Rf*/o]0rffs7lZ;X=%Rsr6IY=Cra%,BK8OFkFEUYG1mFo/4!M]tXHf1TS(3b3k_wl0*^g3-UJytGX_~Q6dPz$4zF:SH0eE0qHtPa8$[axO3AtDi;La43fxMt5P6V&kwD5nzqsSZIz&/0@Kt7G-fcl91S;OG?/Xs.&02PleKb-H,6y!i3&[bx)DPzb7l7K!-kCH$:qXlqDDuRGMXTf_-f)T-_Je~vb!j3;=Uy?+bpse5,11j/PCX?HeV/nvPz$Orihb4j#g!;;Z0J5Bv0;G*;f(VRg2M^y!L/mzCC([pEgruM-MI~F!6qAkt3stW;239,*Si!GYOPoX1KEQp8]L_z:ACU$O1Lx^]c7Xhd](J!YL:#GrVo2_A%/QN?YQ;eJ./;A-eyk+v0K$Q9?6d0a6#[2b(J@D+grdLi]Q,Fgz)T._$vFXPppXfmAS4*2$&x@EnE6G2])+*q2jKcEI0cqdm_HnlP@T#v7HL2&u7Pae0!1XtCq=u;0Q(FU1o8pFm/BNwPyzGw9AqH4U,6g4DJ%yqSPb3+Gt9p,fm%Q@tUxmE)Bv#rE*%mC2N0TrmrjY$b=GLAKcajDkPrw8%jSbv2$r*ukZuhVBcuqF]%IxBQz8KQ3Sd4?mzaQk/,LDJ2oD4UkUvmdKnKs2b@)dgCBUCP18_G*AU-t?pC,ZN1Cl?IbHTY.8/Y7ilh.K9RDj(qWU+[GEm%FPqF]nRMqCZa0bvd(&Iu(POb5[JE(l=vA7MZr-361+8[DS54Dk?VigBWPi!MJ96WAuXB/B#^2n7L28,+pzVS+JCK,@DB$fyQhcLwEXH&-MZ^IX1K*g$ng0E4/KsU%$~G)j&k?WcylA?1oEKt8R5t05$w2Z90hAFxLRghk%C0,4BaU96G-6QIllUF;&f57~?w4DMp;7h6Q;AqqJ0Wotz6;FtIOnxX,fJP,wtGBIe72vnqyX3;-~qx2v!%T)m:+6F~]dxRQ^=_LM1ssNrvzS9LD[q0S-xmE0)];R*wm@Y!YbOLbzpaci9ckGxDV50]oo!7G/pzFDw0S9yfAHoqr)3^n6*+@YlK5z:ufEHswc25I#1&Ru--FuGLkqm_Xmy0Dp0%Z$gvPcO6jHIb~4;)HVt0fQ]f*/o]UhJ6:qy?FHKnpo!@Q]Z/fGqB%lVpJGz/GHdl379s?YLh?pp,,b[!v9Oh17Wf2nX7%mG6)qupg*^DF9jUlkg0L:j!77T?m0GkXXL_m.tq1sxS*I!XPY/n0^o:p+IvQHcp?&&j0^uIe~m?(9a+hKwq0D0?xL#fjp4#Hp!$iP4w@CO5j/oL1Iu7.G:d;kuSs:x4:O3QXn54j0:$mf%1YmsR3&EWX/FxB&~P0u)j#0,=,uN[A[tGe#t(7T#v9hMXwbA+&oY&f[c~61u+2x11(qsm-]D^G7/pSfhoHn0~[?c0cR;Qow5a~BhXL.kXOBQVF)?-v%%6pKzw1IA54O;-og8BeSUy?PmFTFAP/8k1LOnp#2;P+*i4iMcP()AP9P;aA@59_fyfAm$&X3MKs5wILHvY~)W/LgO~KN[sQc%V[SsZc5KSTgKJMo9YL4hYeGd)-o[U--s!0I)dlWR9-2&eccu!!&h$sW=AkpFjelXuAXFz/fw*2+a=6)a!0V$mQpBe9n-GX@7h#EgRo@-mp[U@wmAbL6hpg::lZYJ-Xi9@6lii;Z]t-!1#UCam24CBZSls+d!R3xPVlXTDq-h:QziPTpVQ9(D44l*VO40Hx25SthnztdpIpdSbhz~o:u-Bup+gb0I3&XNm,4TXUEg3At]3dI5QT2Q$]NE-XiP4Pf-N.s1,2;Y)3rC#_kDgm-D1LG2uZwL,dz!?rcsVg96#$6.V/]y8DYJsj!!Bd8z2hXLWZ3n3k$?brnChc4grBWM=I:2RnQvs5N3hjx!X6f_=Kw5wnJb+oN&C~#1XbVsRpUDdOsWr&6Yz:Yy1Ow;fK,VbrA5kzLv!H(9G;G9*hfl#HgA-&#Pqg7ZelQ^9A3=]5.A8qPZ/PX(6BzPfEQ^~H@!sUz=Sqy[]A7#=IRX*@tP1q-C4uE-23=*Oia.CVU?4YVgE:IK75;cskLT,T(RdIRU,Dp%q1f-l-H+2j]!TzRXeb.R7#Yw4?WmTyf&fGTS4]wXDut$aYC&E.[Ji34?Olebwjd[#/::3rVJFF*B:/F2-awL8e54m4ucw7_72)zqoX9^Q$hYdcI!d:vgcy1Xz;Hr#5;~xCt=+_;fXXgR-&BG:9za=!=j4,WNg!uNAezx.7-;8O4Uz*Q1q0@$-(;Mxfp8QLf[iHm=@iZ+pP5?QxYQHI$A~74!L*nlKtAJy%?/#60Db390m6f6TqX.ZD3%Slpe7I?KxU/l5MV/W5=8MD&AQ$?wM-Z~aEOrGhzBAB@levp0g(eD#Nr7?K6$r[yxt@lNFp/MaQ$lWK!],2?W_V:Ai@[ql64AD$N_*LL.US4Ah,-vKo$=iy7EBgIY4A#QvqTE7F-5W,k1,eD2OJ9AB*Ng0rKFg1SD+Kn5dkT5K/XKAsT]YJAh=o3+F3:Ja7Xd&eSA#Aju:TK#(B@$FGyn$?+yZ48Letr%-D*Kp8yn=TLZ2$S4h~1R(;htHSV:FdrZs!koa/32ojK262GN$Yurv+zVC$59FP611jY@Tnrh+-UG3Z7$6=-SHOJ&2rh%Jm?Bn,Vt@jF!kq%[V&Xda1Ry~vH*:BF-sRt4K%FKO5fcFjx+nzZPZk1:P9Q8m6a*Gw7*nW90s#l6T4+m3Lr@F1MMs@B.duA3ooo,2fe-7J[j,rfZVpiZ:fA66bQjzMq:vA,&@X!.1MA!-0t1LBxId@yM6f;%[=B!UA1(s.*sJA08wZpVX2oA[c(6IPL]lpL[d_uYAqasTJeCfm998*+-]eH!2v^_D*hUTps5^a:N3aG@g&.=g5K^A88pQzlqy_[8?az3klN!V+1A[RAVQ?~*IT(g3PNPzg@bTmSh(i@c8eW(N;Vy4o0Lv8u11AII;iG2cPXe5GSQs?7NtQU"⟩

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

def word637 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 2
def word638 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 2).take 25
def word639 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 26
def word640 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 53).take 18
def word641 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 71).take 33
def word642 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 104).take 20
def word643 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 124).take 9
def word644 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 133).take 34
def word645 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 167).take 19
def word646 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 186).take 4
def word647 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 190).take 5
def word648 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 195).take 11
def word649 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 206).take 26
def word650 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 232).take 8
def word651 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 240).take 11
def word652 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 251).take 22
def word653 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 273).take 1
def word654 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 274).take 16
def word655 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 290).take 10
def word656 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 300).take 7
def word657 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 307).take 19
def word658 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 326).take 19
def word659 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 345).take 35
def word660 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 380).take 28
def word661 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 408).take 10
def word662 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 418).take 30
def word663 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 448).take 11
def word664 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 459).take 24

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block018
