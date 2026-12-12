module

public import DiskCovering.N29.Lower.B17.K10.SectorWindow
meta import DiskCovering.N29.Lower.B17.K10.SectorWindow
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (sector)
open DiskCovering.Exact.Certificate
open B17Unit22.Sector
def readRole : CompactStream.Reader Role := fun p=>do
  let (tag,p) ← CompactStream.readNat p
  match tag with
  | 0=>return (.rod,p)
  | 1=>
    let (a,p) ← CompactStream.readNat p
    let (n,p) ← CompactStream.readInt p
    let (d,p) ← CompactStream.readNat p
    let (s,p) ← CompactStream.readInt p
    if 0<d then return (.anchor a ((n:ℚ)/d) s,p) else none
  | 2=>return (.equalX,p)
  | 3=>return (.oppositeY,p)
  | _=>none

def readPaidLine : CompactStream.Reader (Line × Role) := fun p=>do
  let (i,p) ← CompactStream.readNat p
  let (j,p) ← CompactStream.readNat p
  let (a,p) ← CompactStream.readInt p
  let (b,p) ← CompactStream.readInt p
  let (c,p) ← CompactStream.readInt p
  let (d,p) ← CompactStream.readInt p
  let (u,p) ← CompactStream.readInt p
  let (w,p) ← CompactStream.readNat p
  let (role,p) ← readRole p
  if h : i<85 ∧ j<85 then return ((⟨⟨i,h.1⟩,⟨j,h.2⟩,a,b,c,d,u,w⟩,role),p) else none

def readRecipe : CompactStream.Reader B17Unit22.Sector.Tariff.Recipe := fun p=>do
  let (k,p) ← CompactStream.readNat p
  let (legs,p) ← CompactStream.readNat p
  let (a,p) ← CompactStream.readInt p
  let (b,p) ← CompactStream.readNat p
  let (c,p) ← CompactStream.readInt p
  let (d,p) ← CompactStream.readNat p
  let (lines,p) ← CompactStream.readList readPaidLine p
  if 0<b ∧ 0<d then
    return (⟨k,legs,[⟨k,(a:ℚ)/b,(c:ℚ)/d,(lines.map Prod.fst).toArray,(lines.map Prod.snd).toArray⟩]⟩,p)
  else none

def readMove : CompactStream.Reader Move := fun p=>do
  let (i,p) ← CompactStream.readNat p
  let (k,p) ← CompactStream.readNat p
  let (c,p) ← CompactStream.readInt p
  let (t,p) ← CompactStream.readNat p
  let (w,p) ← (match t with
    | 0=>fun q=>do
      let (a,q) ← CompactStream.readNat q
      let (b,q) ← CompactStream.readNat q
      return (Proof.chord a b,q)
    | 1=>fun q=>do
      let (a,q) ← CompactStream.readNat q
      let (b,q) ← CompactStream.readNat q
      let (c,q) ← CompactStream.readNat q
      let (d,q) ← CompactStream.readNat q
      let (e,q) ← CompactStream.readNat q
      return (Proof.radial ⟨a,b,c,d,e⟩,q)
    | 2=>fun q=>do
      let (idx,q) ← CompactStream.readNat q
      let (rev,q) ← CompactStream.readNat q
      let (code,q) ← CompactStream.readNat q
      let (labels,q) ← CompactStream.readList CompactStream.readNat q
      if rev<2 then return (Proof.sector idx (decide (rev=1)) ⟨idx,labels.toArray,code⟩,q) else none
    | _=>fun _=>none : CompactStream.Reader Proof) p
  if h : i<17 ∧ k<17 then return (⟨⟨i,h.1⟩,⟨k,h.2⟩,c,w⟩,p) else none
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Block000
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
open B17Unit22.Sector
def payload : CompactStream.Payload := ⟨9782, String.intercalate "" [
    "0RdA(0su@58VLpjHB/xRVE_VS16N:oTOj^%76DS*K!Efl+jW4)(~hKmw%cqCbmXZYdFHzV)/;IuwRq:-RFB(lErGgmH6!,iUtn&W/CXpMLIT%514Ih^2vyW7",
    "(E]O65H$*bJ,TK9axa&%cnw_W06aGgx4=caymzl;=!%~QABdo8-sC5Nd:6b/10?=7u=);@H9N%4k9~MR,(C.E:x8Knd^b@3+iq9O0ofz/,#c2U)i]7bk9~MQ",
    ",(C-x@cd7-]-p/=B7OiwnzAnd#7+E[R$w%E2v#D,3Scx46IVLnm:Qrl70$RSFnS0C:k(s1gZ#Wi073Wwoyy3(!V_0n04NLyV(U.+yIkuL@yH6C$h,iF1)hOI",
    "%nd:oD]QrbO&qKjE^E4BSSf=us7[b!fH1#]i=+FPJ+I=ez:Fc5M9-pgS!(MO5AfU84ZUS@EQ[SZ6Q&;5m/,eYb%;QrU-sga-sF8(Wwo37tltg2NNwvbb/o2W",
    "1uHOO3q-m:@y9Zf$h,g=CN9=vKokrh0s!.RL2Q~Lg$pHjh(n]!py]Y%23A$Pnr7@_%f5hI=zO7d9Lp8:paS~tV-]M!Kdg&QNb^*as.8mYFCOqpbb#%B1OPDI",
    ".FEk3fMTS1JXQ9&0K=%.KnaZyj;nODuf=y:Bq[&kK]Wsd#MB?wvJd/B-q6W-[tX1kh^EwTVq&7u0SJqX$QZ%wd@dWkGUN3.n#usa2Evg$))fOKWdTq#1_/Tg",
    "iWUHcWbsS_gaRGS/8KqlML=72Dg.Q/wwN!Pi]0E&k6^wyrWVMEh-8d5TQcB1k=L%l3+6%c7~~[1B_[P)j%%sREWqtCbB=!prZkMaI6p=m#sQm0l$Mr5QyU4L",
    "%r#5^1Of_Gb[@W@LR4^u?U=y[BOq)hwCoEoBM3?Pf@RrO?U=yG?(12Ec:IeoBCu1EQ.d;-Ok@o];F4I9[gd_eeFy],WmV,c*:-JedrHiBLKsL!3Np+DEa5iQ",
    "u;~m:kS,7gm]ph:1:$#846@CzyiV$K0,%mavj(z8P9h+348Ksozy=D]kgTkWR:AO=2qCTIfDu0si=*q.5^AiVnD!VaRI306:HRy!5gx:N%mD~&98h;4M#[&-",
    "k#N7qv?zv_OFFfGi@.kH);M;umyZunA9i,W$?c(85z-%FKrjJXx_3tSOUG,+05W*TQgpMrV?$y,#pA]C1&3m.fPf5.yNWy0Qqn~0nOJ~gSC2!KNVtl:WdL6$",
    "Q9:Qf%58bQh,,Nzal_ke0=E,EQYzmWFCHZzymSv/A5$Mbq+;&mjklez7wZgrqQi2g:afQ*ojq1zY!OB.dxz:@60~!ap%:z[BCzC4EH^oPv:*@AI(V$YE-$on",
    "z1o,,jzsPI5T-;^S2Q8%DS*/B&fmM,pfq6BKo9_Kueh/kAb:!-r![Xs*La*-1gyl,LNXJIx2%9f&/VEQfFHn0dV-Yr0Eo!a0EBZ96b4@RpkUBIfJ*S7ay=8:",
    "EATB.!eSsVT4])Z%+?4R#6cG6(/emNUBWz#jxH4W1WYKGGV;H[q!*866ACrsG]f0JYb^S%$G7hHWMp#dBa-M*b6Gf5U3Mdv33wQeAP@.=x[7!YlnBWd01+to",
    "07NHZ1%!+R;=(t7CJ*ZafQUtf3/qaYym]]c2m/jz#eI,Jx4QqQ?%LuvKw1Vvg3!R/xt1)d&][N1Eer^OnPS+e0t@qbFe6+.h-_aPGNQ1rW./rS:Id*4e_:+&",
    "7^KQ9BECspysW?C!q6euhmgujSC%z%z=e3yZCG4ES[rs7ivTegLV&~)1NasS0Qe%lP(@S]%s:[KmSB8XiH!5v%v;+v0a+K~EwHRDf&mC=AmYrR0xly#n#)Kw",
    "V%V_mCL0Tx]+c8tF:XQSc.DP+%taCvP6!TZR[&rl!mL0s%f_j;DQm=F!T:LjsIm*^W+BFA5ZGH)TTo0]i?PpGf.g7Lmfd*fSoxqtKu^?=7!Pw.m[AcZ/-]C_",
    "5$uk]CdA@AKnqkck:H&jriFkZA4pRHoZy]@$:gemv?jG@[ZAbD4qWU/ASwe#07oGgT=qmd7l8~?Jf29Vl!5?S8-PaN#1suqJrKMITFUN3UMT7SW/fcttjQZ%",
    "A:]H?j+YP$w8Fh]3pg2V$FU:nV&o[5unAl_uI93SK[qRb7e%Wyffz?$r-a+g34lE/iU-B]kq:_4reetnG)P[t%r#OIfmudzd3ur=4Mfo)s*C]%)23q39)bZ6",
    "dWogXn#=OCn[Vwb:C,uE1%?#08X#-SM4=s_B8A8Rs@PI2lH!:jy9C_n]bm&E0D!dIv1TRVEayUt[DOz@OqY-^]boc#OqY-^GC&I?ki5ZF3vt3^nIHgy:C,)G",
    "2Bu7xD.ohb1RxMHo1m/(-2-ndQFScN(8,eMAtJ-9dS(ak)nlliqr7[16v+xCySSsh.t,#i*Ju^?OdBb8cE27wDiu,=y%Qt_,6YD)W%8LTXyf@TATpH6ftnK_",
    "Oax4jI*IqB$Ff-g=e=nKJ2Dn0rQOzMz.A~321Q~.G7.1LRK-OYW^xQ~t_O#ZAP_4VTr9&NdNa4IPKj26l?hA60ujsxEEo+0%BL&.6H$SFWPv+a2/xV$76bwh",
    "n=#nY#f2@lOPq5Kfn):RRyu,Q=]9_j(;V7[VE__*MB3&A2-:n45me]E.&x7)tAG)hML:+fdsG)QaGMwLEX2]5)MIBnEWu.VG.Rd@(L&5BmC-(L)kcSl2m[Sy",
    "%qoHbWFh.,3/zUERU,f~S&rzJEk/j~vsam:7x8-m4igrma1lW1H:P!OYP,26j~(j1df^h$ibeyZO$BCN[BF4yYdjS)y@F*=I;uIp,zBD+7ZdB5i$_#N3o59g",
    "iWu0*[-GougXlmY8]AN,T1UvuAWvVYS%~-RFcL@vzyYhpdTUh@wiLr!8j%eCV+x:(5Rif:HdPR&)nQCWOf]#bk[??#&S6Y3ff+&~NQQt_0;CCjTD4BVfIuXX",
    "QnLY^3h.u48]AMU3Zn^~a-hu9E5?hcI;NpcE5_(w8q5Sj&m^^6g[*K]h@)5uimCSE3@_4B2!(TiD^@]jC.Fow5fh7-z8cYZ!dWI2fDw!lz(k:teYm2mz(gvH",
    "8HfTnBFuY:sKqCgLd+4ur:9v%#eg47ImTw7h&1V4r(^NyId[k^7@*m5)=w5P$i.-KLh4zUM8+*QGV[0H/IC7u4BaB_AWTJZ%)S,GCoY(Jz&eVqo2UZNt0A!l",
    "W;*UwzDkXcU~as0]KU]A=K+H)]ed!ppnz1y2^Q,9aqk+f#%v%E[~DoPR)ZuniIvRaRBf0YU?Kw&tvCR%(#BM(Ld0xM=Ky?8Dr^~e8g!9nA0Zmi8g!LrgCt9t",
    "4T9,b@;2b35C_Eyj8.bdWx?nyO0U$@rO*%vuni,E02-CeTP~t=P-?-Tzf/]MVV6,V4ji_vq&!p$:sRYRya)s?9x$sg8q=?r8DuP/8bJC%EXD#ML9IkUk7[Hj",
    "Fg?&)?v_afATTt9)1@nrf*G-nbH!vA:X=02EQ2=+I6*xc7FAZvjwT!(zylUQ[eqzXjM;G.;^o0]!:wPf0pepe(ORGwT~Co[k6[hI-3EqIt*lM#+_#-PoM3*L",
    "T9xYU#eO@.-6zcLO2kAF;rSph67lx~SdfZVeP&*1UODf!$?lBlUzTO)mQZq2)cF:DC0FWdHn?K8,&6WymwwlKMmT]HjBu/dRYB~k.*3IE0u6d0?@WrwIDRy]",
    "LU*l3vEv*ms*G:^a(0i%Qwv~:nyQ1:]sSC~ONbGG5L3__Mqr2p3~;=CFrWg%!hj13A[luVtN]K62m~XDJykG.VTCHFM/k)w52GB=:eOR?G0z%Z#]eiy!L%x.",
    "rLe~nV_:Tu[&eSw27)of!@HF7X:2jX7~:q?s)N:64uJrI5iDjZswWpPAkG2Ls-E7M4~,g$uz(f_=X2)1jvEL804NL(r7KaF2m_mGAm_g_2)zb;(xuSQ/x7Ee",
    "1#18*]n)fL#xw.uG4Ir5sxi]!5E&a8gjmg&l+Xh-0L9JGTEGmkJ%6tq%&HlQT8(G[v^;:14WZVCT*kDXpMi;!s(v~k.?%*]Bcgr[FvAE0Q7!,;okY7Q34]bl",
    "dH=I[hD@;I*(rK!44PF2L6Y::v:RZ6pmo!5tAeW~TP2_)(2hEQih;*&)Tmkr5jMDF#-qRpC9+9&fIz@b]Ir^Eis2k^#.Kws,VE8csv-GvSy@NZABi7)NJ^pg",
    "rK*q16n0_aP)!pQftK4$fdLq?83rgROpz-5(N9jdW%7)M4klmLvoDlnAm6!0=)B~ReepHU-x,o~Giq9hAuNk#K$.wMI:PbuwM2vC7Fu~!IZIS/BrQ-hxU&EP",
    "Ld*yVv[@HGXowAopA+h#$UTv34A6v,3xo*Za,m?[VVWoSEVSaWNl9U%/m2U&WvA6j8H&Xbbt=171Q=JIG%!#Q9ZJLi5;zr2.^Y9v1VSvx1rQO-8zU%H7r3Q#",
    "qgf0HKq18XreT24rDh1;Du)y5r=#,UGKS^+D]tEGyI7~fIJFWJ8AyvQNeEX$V+59w.qXm7Lo!?-=WnFuGM@Y0Fynzi916IBAP_U3or01GOT5Y(evoA(U;=c$",
    "aH,)3N5_d?gVX]6fkVOc6ayf/eV)Bo4?RjJuj0qjMpt0=A^EfUkLrVQbvcA7O08T;xvnPHQ.z$&07V;via2;BFoIeD@vq&_r@Hb_7gLyGFlYz@Lcjn.?U=!c",
    "5r!59U;0B@us/kB93ZcKTLsBqjbz3~sgGD^K^iN/QwU&y(l%9HW-]VQv;D#K.?mxMT0r^=u@B~D#zkBG*87KKR)O_z2qCTHs%GpE7:P&_G:9xbN~Kr-$4_^r",
    "+Q,[;=zJuX[(#[%9,*$bE[He@*t(p.Ic8rqvOHfFl$u/qS!/OFYt88jTgNU@B4U.9foYJ!Db-U[Y:yI.u]fn)?he.R*ra]1KG:XO#7K6-1m!]Y51SAcS?n9v",
    "=&TY8Gyr^H3@;Nyix[d=s_X~)?SP]=1pyF]1O!S(04yZt03f5]0x,?~2*W(&oFLSYdjnD*Z+_/Hpe8jXK9]HAKDmAxLqdOS5cM(()zDfR&GyX+hy)Z=a9~Ej",
    "Vv6[Z;VAw$Fe6_J1)x7]fFEr/G4LQzZWu;jMUF/gC[m~d5c.)Eumm(dY+y9l[)7ncOgI_C79=QYzuOsTDCz(*FcAm=(v_q0Vpvgt-_Yge3ce$:AP@KOH3h$n",
    "SX6ZWARr7zO_3cf2,+7=0AM&6B_4oMaFlfb)_q3UQR?~Bul^i-5b_8.xtGekq4KW-9+52o14soF%uuo5P*Nw;Y]3FakpYlg:pH*!JO~6TZ~&S#0EJyh2h0K;",
    "fPfYf03eA7D!RW&KnTqJeK2uAtE$PfD*9]3NJ9Ps1hdJeYsXgky]Q7%z-VoKdr&O7=q&GFxd8b1e5hCC5-$v1dotF$q7VpN(Ibjr#4(m&A55&!*dP!XffTID",
    "F2%Gm0x*C.HKn~%BUUY:0D:8f5T+6Vpfr&&;ZnovWnjHGy&-&/iHKETwJtHFF&m%Kvjb3udM5~idiN??aVqK0Mz~TQp&:,LO6@JkAr2J,oLOc9K@No-a)oAf",
    "ffY2oF%f13!XZSFF%=JG0gx1tBaLS9K@NsKKdEL6Spgb15~F!bh9a.s3(Y7uVml%f2/%GgQ1KEJy)ZP$2,eEmnEOAMT6)xgE52/[k:&o@tjptCN2PTEvoDDS",
    "9%/q?%)TTQb9@dE;bz0&V/M6#iV_l(V-;jL5%9.#F!x77F8ElqLBVuS?6!Ofv-h)aLyW%ia^.AV7C]swuRSqlYh5rOnU]v6RWK^GGd111s$fPFX1F=76xH,5",
    "=Svq7RtYVPF2-B_4A6i/!PRP01%]2)HB[!g%8rwHMoDVe9Reby=c/B0MN8]kMX]A30tafrl9,c(l=t[D*0PJSvXB8lU$GJ3v%4tyBg2ZoQFzIuq~1$c6=wAu",
    "nK#v[[J8~ez9O+5xX9T^Nes,)F9%kn2UWFUV,6&jvQ,Bu5.5Z)!T^[n3:gd:As0e5(*TG,AO(cL2qFO.8DlX3S!s%a)c?:^tz_,Ii-y:$08_GxwzYK3hzl7l",
    "bg79#c:.rN!9cO*i20yNRuQMc8m&_ZgjyENHA.Ktu&/F]t(Y_JFd7K2FS@BYiYl.QhlJU~Ub;i-TMGMpeSOyu98i?o*FZ+j0?qwE%nd:.B:WgcEpn@bgiz:G",
    "E=2QDxr6]dAde[PV2&KZ.[4kXLK1FTkJW]IMSV4Ia%ly~s#cLM!sTqi*J=,a/dR-%g,7US:a#D56&&KO/;alD779d^Ni_be]3XQ28(bIDF!AFuAzucT#3mmB",
    "34qrnM~Dcy?jt(kSv?)YC@;vhhP8=iQfr_.JX_o1z(^O20umenNNpWMCIm~~a2#@RZ5]wJYbUZ0K0RK=[r#nj026eq013nklMjGZtX2,k@W$e7RK%b#;58k8",
    "faWcsLHZMlKq3Kd=PI)suQ-.FTRHpxC)nX@6]0q=7R)]RTL1[^jn&Ik)v@(27SOT%Rhf(hJcjC6V^9AiZEPM$4.syqA!Y+X4.bbwY1t)KmZ5WEr(~9.A&nIY",
    "OZGfKJ?_#=A3[RGVhjTSkO1f)faa_H7RbnoPD01[mSDsaWHTJE/m6Gaqa:^F3c@;qbWJ,Y)Xu~rCmm::Wq*&]]Awk(CY@RESU[(5G:ohzS1R5_xqtQNMI4tB",
    "iRl1f[(Eeu0AOcb(/ZM(T,[VakJ#a96a?yJ-QG_?YB*i:$x+2FtZr!lKVUB1GONc$y%G2zs?zNL5DJgMa6h^9EPs7!BKH0~0Wd%;I~h0WhBsEOAWX~0Mm+w4",
    "C1ed^-x6X6x[Plnl_G6Th(_r]W9ES^N5sVj3Nb?-+$=8.]1dQp5D[MLn(U4MJI.+/U;LHb&LmhCS@[r]CV@ZJ0[Y@T+?m2?AP_%_Qmn:k9TRt*4BFBBLIDU;",
    "(IU)A]n0uYSk5g4j3&5&V9u.,*2c.(Tu]b]kXQ9%RZLOMn/k.3E[TD76aauhg#C;kMvJLE7hisWu!=H6#:$%=n-=@%K(HVXVxX!$gK8z6rWm0BG)7_mSg0/#",
    "uy#dnF=T6hi;x6Ys(pYebszra@pMXxBUq?aIaI+MjwH+gXb1xl.rAhf6410x35?,GzowqZsaQMR9y%j2DYf:EqE~k0(W95wD@NJuQ[t)j=qJ9bWj&3^v0+7L",
    "[LYWFIxv=[bL+-^:1H_IapXhfK[sTb)*]7L/wA$p6anX.9w]EC,D+V#0EWnI$z~=Z7!^f!A;7aurX~U7U:),w/b[Fi9.-atV_Krd0q3FWJu=^,Qoua)i+~Z8",
    "g$N9e7[OrOBg@j6RZs)Y*$ulbz:Fq.J&h$CHXuDb00.xrJ07/+:SACXCIRHpm-oH7dBl2]k12@OAf@e&q8OM!:SAC4CIRTdZ~*wG5CsCQ+e_mrvF?pFLZAWU",
    "siHmN/Grx(fb%H(yoEGJ3(w/s0Ad_O1j%+@I_o^RsxUwR0BSyq9K3u:C9MkqR?#Yu6PMj-5=8cm)?c]HK=mqaje-rbM8&aN*sa^S/qE3,wry,ywkvkpyHYH$",
    "vl76S&fz-Ee+Q36GQ:FmP$Q.^Wy7?:RLn/2Eg%4hIU26DGpiPnmXSb$#.K(97TN8y+T3hgXG8oaVvSZJMiRF]ws_=yYhu7X!24T[Kg3$Gm5U?10J(!dju/&o",
    "EsFq$fTkSstkB#gfN)GG:$H_^W=5lG2_/M0L6CR@(E:un1VSq)zi?Vw9BDx^QlbE=#n33)WEMm$z(g$oy)!-60)))~Vy1:X0[s~F5oWe%TNkm5A$blvS%*kK",
    "]oLcB:~J+p#^%oJ8zufji-N??f2oH&Qk162Wd929W%6I/T0xqYvoDhW[ZPd_Wl9N[,4.o%J1R3pW;qeyrLesjOEURvk/ojR*56?WIOTF)*)nD1TFL.sncU,_",
    "ial7&@?LUJIg9JT[AjjwaM#y?VZ&9_UtSNTKoDWWfY8Jk4RrM&gaKG-N5Xg4J]1BpX($nzXh;Wbcs?9XU4@Ygopu)?T#;vZYnapoK^msS+v*6RLPhIHAJ7vK",
    "DjT0p:%s1^qT(gX9d=XYNKx)Lu8@-*77,E.mTS+4k9~MPgm[h+x6::&aMRY2Mgmx2f+[9YENl,4NpcA/HDlQaK=a2#U?Q=ncN*vf$52bA=F)O81Vkjdp^p;,",
    "+2jg,lncw@HT-A?cu2sQSk:dtf,FE7y/yA-x_hB^CF7a^As+#3JIbsE%m#DrbM8C_5L*p%+6RaPkO0s[![4+/!7)@31RCaAH8E=mO,sBzj%Lgk&]),T*JAo5",
    "0U3+v2gNTCER.h::Q$)#SVgen-ulgP7jz04N~H(]K7s&z58x=D2DpsK%oGA$1Q=yzmqO;Wp&g5$i/iEhF7Wl$KJ[ZRJSzUMqAqjpm?6lrKrM8AnR_KfrQRN*",
    "xtGaet@E1BxCj#vZ&=9JZ~!Jl]kB?L0*k&#?cly?sT_Byn[m+Baw?FR#c,Qw6),:[0euH50XcL]MEyX2j=~v!n3II5kQdNuFd7OT8MHF1FxChJ:DsCbV1s9b",
    "ieY4hwiL1eS([&F)lXXr)e(nIf~jWO&[hi.3=U@LsE+@09lUIk07o#7EjR5?JesULtiVJfP9,Q5I03A_vPoKrt%RKCPI([Aa?F@M)npJGFeHss=+d7)+8m0)",
    "78sZ&]QaFlh4r%Cm&xuQ#y&e)%)U/:Xgi[_EWxrQmiD-OY:61#)kN3/jFL4^dU.ffVE^DM00"
  ]⟩
attribute [irreducible] payload
def recipes := (CompactStream.parse payload (CompactStream.readMany readRecipe 40)).getD []
attribute [irreducible] recipes
theorem checked : recipes.length=40 ∧ recipes.all B17Unit22.Sector.Tariff.checked=true := by native_decide
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Block000
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Block001
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
open B17Unit22.Sector
def payload : CompactStream.Payload := ⟨9287, String.intercalate "" [
    "0RdA(0su(I8VLpjL]uOgQ2/vCHSJJ$V@%=sFP*QX,OXhH91mk)Og8nFW*d6T-^-xKYlhyk0BT2[#/XsD+ixizx?Wbb@S@ADZk#0_3eq270SDp%cmRX&&1CRM",
    "76)3rusYQNu)(kh5-zS&2SKO//rsZ_2B1b=RR9qzs:!o;:sw:iO997#l2t$jRq@dEfws2C68;jZ$1y5EW9at*$3XjgWNaGtARhpJZN_qGPBM_E+i9:j(~zWo",
    "!;WxS)rPdU]wdHjOnd9WKKk%~$FnVD3LyZ64H7sey(3LldoLyIrdC7A5C]wpaRdI(Kf[ZXB9)Nv9:%6n6HEx#Fe3-A!&+O:K45zqn9;yYAP=*46A/PoQ1&%R",
    "#MWSHV7)i(A(+x(h*4m=9crYB:%svm=PLYYvL7D$F&m%Kvjb3udM5~idiM(k19-WXegHE42=e1n);6c8[aJ[H+kTI2G@KY^A[szFiN%&+q-VRr55NQ-D.R+l",
    "jb,DMm/+W[vP8s1A&MM?B4R4c??QYXh4/#tjbuClF]~IPvj!r?)f/DGGW~-;02zJ&8@HP?1%x/2YeBp*Py?z-opvL&+M6CWSB?Xe5~/[lVQt/+.I99/M#2G)",
    "Kdg#GNb^*awv9=y[(Up5ueQgR+pdru&1C//1^m59BhMXx8pHz;Y.gEv!/5Vq7yx1ZZzwXdL&2GqD,aAjvF4xWc.Jl)U-&8/2o6fj@W:nNEI/@.$2Y[iwc=Yl",
    "02jy.P/)p3#8b9Z4dIM0pk?paK:HZ@9=OHF+_2PAXnh[sHH^RMrl8z96af,ylU:[RW)&e5hp#-~W+8z9u3hk*Ye60+4OfPvm.Y5#TJGH@Yc=X(4y$OG)-^qy",
    "N8kpJppftb1QZmcOED)1HBQxnrUY$^EQA6P4y#a=hYvMw9z.#dP2^x*Byt+MC95$o2#S:%0J1Q2004x:seNQ7fe_.Fuu*0q-Q)c!DI@K&4&zk;+,eF3jX?,+",
    "zh)!I.8D#%k0LV:MdKuxlX)y%kjzJpU+oT+Nz%=ZCi.mSGmsZ?*V^*i/40-8b6G$OB!VD?u!sf#ui0?t1YBkUUJj[,4y$Ow0w53W%ty#UfPxtZ#Y4$qrEI~f",
    "!Ky[rL4$#82Addw;zn2qiYy%~!&Y$O(RdZ3A:bfyH?u9#aRsn&SU4Bmtl[B75%WiyxGu)C15k%ZKL!x9T#E-h5JD7,Dl[TmAm9NX9Yz3r63jKt!&DLFMhNDP",
    "!;3?&Zdr(FgMdO3HE)l@0MJ8$E?.n!!Ky_)98HgG+?t3;CSBZ7DzcW6yN$.PAEBF[xQf4.0AD6Z.DJcAu]X7@bY&*CtUxhy$2hCHF(.F~0B]vUlNmtM=!,Ko",
    "m_#c1ATWP%8(bHaG!8pzCQyLhcMOi4:]kw*x;Rm/5joSC$LCHEOePE*@@0hQb?DshcP~sjC]80f+sO?1F)~gh11AB-pvas+WcFb&W7gRXfrv~y.&m?%sMZVx",
    "K:i3SVj9=v!%;eRRRB5/3;L9uXaN_o1Yi-NM6t^hYLMAL6,E-k&P*c0362l*2t_hoLD=kU1VBfLX7d6rF0E7PkE#Y=9_=jG-2vc)SfJn!t6;.JEW;G[5Uxiu",
    "2mGEOhTgKW%OT)=)l[x,7G-h/8m_nHAHYuBq@F[I-MT%vS&zdbArBOzS(WfWYCFnt/mcbNg9MgEWPKW?05mbw%,J7C,cy3i!ltfKHC(aZVKPwqK(I05z@1@;",
    "3$FF7UbHsV8)~MQ1Poq?e*p6ck-EZ=JOEgoSer^hO0-o!m..G*k,US^C:8[m#lcY*Ceo@Ws@#0r4vPr=2:_O~&Q/gx8g]&D%04kLU9cLcfM*QR1ab!fc_7OF",
    "iAIRkNQ;ud$TNUJi^l#/%s2vYjOY3q1:7ufVq-W~A@Mp(4_q2,A[xFYa0u35EOZ*Ij)PS?iDnSRAfm;r-bskCEd#lrA!Y+X0E5zAb!G!WEs)I7*kBOGEW)VK",
    "vQG9PM;jXvt6[=p1RKL8aWM=D-w8?ViQzvKgkB?]qbT@WB$RcIwy[&^b97^_FB1~0A9U,!75MSdQ4vOaccL&YEhI:R6?I5U*zu75kc+kS050&VK]4oh&;C3+",
    "1zC=i&p@xtAOk84g(pipP.3JfezrQJh%7r585jU$@!7)^=;:a-ax=DuWXX_1TIM0fL1ysD5qOa=T/aPsarGdwqvAnk+SG!;C0j#=$VLESQds.YRF.R[fvWCs",
    "]H(&T#1-:ZP7DByh.pIYQWO9YvjiOr@XV*9EZV4?5Ol2wL;gV+CCaS8j3c~A-%@X#-2-nkhvY2C#3kCipK(OSwTsyb.O:(E4)PT~I,vlA:VOEyVbwOMCd4jr",
    "MT/q82m_f9,77E_u.sauk!wYTfJ@*73Ze%Qx=t@bSz8Y^hn,CUXdngQTL/)r-?11.P%LQbGv.-9%K#rtO=Jhzu;wJ7W=KfF$#-K08Dw3j$K]y$.YkG[sdpA*",
    "kCB!_$0t.=FifjCaYi&tMZF52qHF-stbLM9B$.$Wbw.4yfQ%Cfc51A?0EBZ11V$0TBB-^q6,Jt%2pEO^*@%KD-gdL]9tZ:)NG5nO44Op~L6aocv_hoJNOjY2",
    "69T_dBJWoPbpW.a&1lselt!SAGHMiO(Gja$cE+s:@#!Gv(11X^bo]hM5QwQ9w#KsotIQPH1*#$ym.WWu5.d8@mL-,-V=9=+st526W-1G10_&=jX!A!M-AOUx",
    "U@eF-4Wr8*B2.&go_6x(.:d]cCSTTLkC&7VZ[[9.1Nl?l6A/S2wmL[Om!LL_jM^i]NJ_EwAZDfO1uhum6)AQGE8Xg_t5H&pVud~45o]n3Fd6~-R$[/]#Eg5r",
    "d%add#0(+gG.B-SNNzCSq5#6^;)6xU15*.TBfDNOvQzjd(N%-108^(NqmaOX5C_2/R*r&_p+P@,Fa,jUY;y[~?WTW45NO0P,7T%kUHuA1.~~l535s,x*Mt-E",
    "W?8!(/tSWH,m5XqtuiM)gU7x#@2B;7vj[o9HIzXx61F.[te_a5nA/ymq6WYaD?xWB$l.627y!]HwoRnUA=cS^JO&[hCMw4c@KSQ8t1Dx;5H=CrxcyIGvVbp)",
    "O-FC_YJrl&qXQ:uSaG1mgbH8;O*mQ]+R;0P#*IKl&-&p(u!KN_4F,$/cNA;V.v[45XbeG#Z&;[,%:ZaaQa)hN0ieh_JdA]VK$)-AjaO5c5dc?0+:KjE7A7aG",
    "M?)73:;/SKMIB;bm@aQ7Jydm;;4,1[ilflfIfe-.fPg[DU.6^Z-Xtrx8ocy_5rH5Y+I9ty=K[JnEDt:)Jt62/vDhpR6fL6$f[3l$CJ&(iglww1%(%i[NJe]7",
    "%mhLhR=DkJ&.3HyU.)D~Y6KlPPGOcnfvd9J1OfyOWL2Z~lm=m-VgUq!%QE#Sd?p[FYk4KG4Fm!RQUxHGT;P$eD!:6Ie=?lhOQ9Y*CocvJ7~+G&IyO~X0!D=Y",
    "a!4Q(:%MnUvEk^(aK![(vmRsw9@n)p)$nG8nDQVX=qAe2Vn9gPk2R,2LzJ3XD?9JC/H&$l.JT#*F+w4&NsxLY#czy(j_nk6+9V#$1L^Yzz[+Wc7wiv%qQh.[",
    "Q?c-vZ0+FCEH]E,0Tgw5gz4tA0T7BYr1b[~&[QzOQiNZM1Z)qZL:P2xm[.KcFf0qs+xL61QEMF.s6)~u&/&bxyW9x;qajk;4V*9mt06[K1PjXhQ807_9Ywlx",
    "R$[13D+$E]).7a5Z3?YvR%T2UD-iHw0%~p%FhU,YxB(o.kr9xSTB@uFWL]U]BPR?R0x=YOTc.J?9y1Y;-K+gjHdS4r.#!13HaNIbhcd,^=DK:Q*i3p^$ms:+",
    "Q2:Q?GS-~wOMdTm(5l9O0-Ggsgzjr6i3!=oB5-=y(SiX4Hh:Y5Ix0$B0Eq^afl[bZ9El(Z29$tU]-)pfgjh?-8CUQao!^k2Nnh5,VEll@]+^]0;K3KNjECwq",
    "izvXju(+-e!C[S$R$R*#7$6W~*t=MHg2JpJWrvW-I1l3-cw,2nFp9AyV)C-B3kvv$mL5YXp@Qu1SXu$V(ibjl05KR:fW#7%#7ESIm0&-zRe/C3hI#DEFU7LJ",
    "SXu(IP_o~wAmZ6z0xly#n#xEvV%Rc5#v2Qn?8Qg,shBq)R&-co*j1SLtmxxYh-f,PHWt+xtm76$5qOa(&[3VEeHEP;7~mkRJ+b@7Pys~3=@cJYzBP;Y09c[o",
    "fPHA]Yyl07fiN0y[q+]56b#[2svb[z!ac#_Vn=,0fY4Pjkcm(lsR4i?hAK4=Bohn30D:M*Oh!o^h$tF~av?vTv6bA2yiwEuQi=@QQLM/u3L)h3yiR=)8EvG3",
    "Bk2P-0D-G[0,$-m4fHTf0ayS[#&_,s$Xt6JHZ=H#BPaq+J*Xr60D&RMsi-FC)R9L9&8$KMm?_o6dz#7U#G:+96]tVKm.WUdJDSPJP$LNcYBQO[:ee+.kQjs^",
    "$+)gN2n0Kt:a8.gIDjC,C(asz0lg~DVkZjPxnCJT)~]O1fXq!FCE_SHjYsZlg#H68wtp%=vDQ0KSbbfsE(4BYuI93O#LEUg9^Z&=!lk^.oM6!,xWg17a^W:n",
    "4FN$3R_Z=&]w!1%F$$y#$*j;6!Q;*1fnbB^z#x]n1hv$@uA&G5zVHYoTI2.RK;DMVAQTeUpq9D@&JP83VxbXZ0EPnQLQoURIsbUpVo(?n-0P*iNx2vj1SQbW",
    "nvpIAg#bk4AQ*93h+se/DcGY46$G[@4afS+FcAr?d-_8L1&$1WfPnJm32TrKT_@lSY=kp_1OgGL32T?Zubh@3A^VVt;Y5RcAeXwb&VV)mq,sFWM7Uv)0R.v6",
    "4HHvBqY&^c0ive)oGBhKrMA^rC]hB:$)D0/k)A,OAw-=DCD2rZqHZM$B%nYb03k%W3MJG~mmnVj3Al79z=bFC3MJ4=zC;:1H3*-vb4@b7K(M5rD-@IHmq20:",
    "f$/0LW3ACy)~&Z7)8-fA-0RG_&CnPK(Sl==LbU?da^R%Q2#?sKiUJ[BjNF.*+_2Np0r8N]taUGdnkp8HwB3,*&/5cn1l/oM0&xPs!]9tXFfKUc]dv[ylm-B%",
    ".@Kt*#k4t-Ns&+,tBN9,/N2N36)%7FTUKJK-sW+Kg/7R@AoCA;48Q?/V^8,XF9HDwSpMqF1rMWGmKA1Rwhtk;k]I1yAKP08&@l=!Mo3wJMT5wZ1e$h9;2?Tm",
    "F[^JqoR1g-h7kLJ?r&V4I%o@58Gs!KP#o2&-=J$*WXM;l?2[]5hGt[xod6ol6l9gCmxNA.PRT%,i3pt&S^@nHWEE~lY9+Q-oswYufr@?#H8=qcRlJZ%^Le_K",
    "9GWWJ$pBzQw&(SUFf+pas0SE-Zkz+k:~OTM29dVM[jyZGI9:JN0FN$eB!Fa?7jD)!W1?q1r3ehGwOcPoUX(Rl@elZ)=2yS-1-2%l5DX=cP4YlY)vJ!inX%!G",
    "zo5hk16q:ltl9_#AmgxBNDY(Z(L9Pj9.LrcL74c7axw8Sz#;3]ExO1%p~qVXQ!K@sBM?6-#stHdsOqL&-UQ/(FY&4c0T2kp!OL:884!R%,gQc^0:Hlc6=xaj",
    "C0jp2d_~7*GmAlX38^n~GpjHov92Ll)G;wp75rG#gaQ*_(zckA0OJ)&8b+%yu7yoNSlLOd(@^J976e$,gaQ*_fdQx*M6.0v%peeL%xXl!*Xl_$L$WJ+3.N;m",
    "U!VY0#D)Pv^J.~Es$iC*l?@1~m;MN]nSci.0Aew@$&88vtrNLKB5g#or&I/G9q!+g5t!7BeDIGQDWtxDqE~k0&;A=E6^Bd]phu-JFNu$j!vVRTl~4*Yj95[w",
    "]%nH40tPM-:&BJ(M*0GC.YVOHCjz-Ge&)*^g$x255C_&w%~oPOUOKq@7C-w5Vk_u;1YrP$SAS7vQBw*pfjj4GR$_lG3O^z55o0T3K(U1=g%!=YQ7^kC6Dyr;",
    "5o1eZcnOKC@IE2WI)XJ^Oh8szis)kbv(PA6ffz+lvKw@,fY402ZI,iHi:,]?[ZcUY3lS7$1TC[G#4sZW1#Zv)DLND?uj8$ZR;dz+3L.CUC-+l!MT]*:AjTA^",
    "q8Ly:YGFVDqR&93wb,?W5Q_+:zzPEasM/EVp/2(@hAS!1v_#iD=fml[UJ?P*DyqzU0/#:]zyk!YOeJ?~u;u(rg9HEr#,r%D%m:7+Tm;R5H4=fAtDYM4hN5E7",
    "mZgARK0!Hs);gwLI:wnhPg)4livVm9EC2x+umA*QwQSndVQg3pEC!=mMP;;U3$4O,fc?:r#AS$fginV_4%L@l2O6c90wV&$y41G7TV&*F0tn754_w_nw$B:O",
    "v20w253g%+B8]t%L1K+oU[7(jJ+?sPjca1kvB7&/W.SJQKZT2Ii%7YHhmIIU=,2%.C8VYtD6G)j#iVddG3&IJ0cK*,1qn+;VxYvhBxr#lW&$A/t6#WDRw=fC",
    "Z7ERz7GnAofHDgr7GNS4fL=uO00BZ~cR;*$*3AH32r*(TA-)WD/;DZboOCNN1gVI,h*SNJ#7KDIgpA?3Fz1nRl$kLV-a%!dOhoLT8L4JI[7srwq6BrApv/Tk",
    "vmSjy9hxrac;u,2VR^ymG4k0.+S,0gkfKWQ.h[xD3&;TG0wFSI$40f3v6-iU._NgPuLt0$#^Y*xUJv0gtzpAoA40:1!,l=Rh%kU4:wy8Gp.1n_ct8aPG.B.e",
    "aMw?H3re(9142aO:%sCSjjS$9xjR=~2)QG$cx?GLp+P@*NZZN;B7_^WJ2XIM)TnNGFRur.Ax4OoZaV2v$dIGl5U!BN6)Z6lK89zX;T:wU#fCgok++j9uY^kS",
    "z~ibw-e/9y.;t^d5bY5/Fu_YaP.a;V4.k;!YfJ(vsQ;xdG%qM#fJ3zoadiSP4=ZPSy/)+*1?gbEK?808Bk1!UZ+4ekAgL5dilhhuSGlaA2qHWiXa_qif_rsL",
    "f:59Uq3aL?+2jg*48e:-!842bVhX?Q$05Tk!vVu4;uwlg9TCsC&$#c4py8WUG7wfK!:W#Fj-H]PrEvig$8bbf1Og6yS^*rpygh+q5diwj#K+[C4?&KfSlH6.",
    "5izlwu!gh]LXS8A:coHt,U5?2!=O,l5JN1Q1!6*j61jo@QzQT%-:JjA=^SpeSRZnu@Z^U%BQWnd].)R]eW];PLF?[/T@0u%.]S@h4qo#fWQFK6%om@QMjLv@",
    "(Jt[y[)sC5U6]0yFyS5w8v_L,W-Q0PfD^d$0RVywKnTb(nJ[@OL^hzE!i?C;:NG$Cq5@42h#Pc)K*.b,:sePOW.bQ%8uzQ9.Hd%&M!h!B8,kbcX=CMHZ4N^K",
    "g,xilbb!8tiKWO!72C$h&_gcK2,6T3GOI8eu,BQiwCz-^Bj[Xrm]_)yhM0gNX3)zmQ[W-wP=:bds#&(R6AKM?4S5!]/r9Jee*p[XNJJk%GS1#MtEeM^9u@Mi",
    "6w6Ik3RYkuWYiLrQ&0fbbJ,,VyjH@rVXr)o4Y@Zts%WxmsN51pVR-l3Q*91JqEHM$ZvKAE55oG[);;)-pfQh*Oj(bVMy&?Q8YP$_8*.*)07-Rns(7fI7_b(S",
    "0^P]$a7l8dD%27*!7PlGe+8+.TSPDbL0Gh11u+hm2f(6PFr%,piBcPnrAPp1[tW-,7HcI+N(;~_h;[VIFo:hDd7_?rB;38:[tW?/F(80K@llJz-KEdg=$at(",
    "h#E96AYn.ufrTxQ&mtBe[tW*-j#8x@cuJIXX8/U^GS?@h5uROh1YMb6EFg/72Kj?l#,ZB1SAf6:7F[oALr,.#(7]sxDB[8)zBNjA7%QOZEdWFc5QP-lT_xyj",
    "b8,-n0VM!K"
  ]⟩
attribute [irreducible] payload
def recipes := (CompactStream.parse payload (CompactStream.readMany readRecipe 40)).getD []
attribute [irreducible] recipes
theorem checked : recipes.length=40 ∧ recipes.all B17Unit22.Sector.Tariff.checked=true := by native_decide
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Block001
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Block002
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
open B17Unit22.Sector
def payload : CompactStream.Payload := ⟨8768, String.intercalate "" [
    "0RdA(0]_$88VCjjL@]DQVE_@i:jPkhjzjh*1^HPnm)zD+w-ir+ILb%uZKlB8PC_9Uo=cN(8mwwZBbv6%Nd30+*c+!2Qa?3L@6F&~VAUc+S@AdA-=AQk!%ko]",
    "5C~s&!*5w(VYjTbFx%Ev@,*ShhZIpE4FUSI[Y*KprvMQ&4R?)s%n00D3+_jq0L^h7J?(X#aN:j]zedAW25$fvv7Cp%Y&9+mgP0n)0txsq$e0;0tzk&D)EJUD",
    ".UfO^4MabyRe&D/06o7)hrkbSK?]:YM[,M^mH/un0A~Ij9];G/ge2T=LBqP#Z-!-mqQz=9.dskXRE-8Bnzq=4t!x&fxTCpREhJ34j/EK4H$3+n[weeHGDXBw",
    ")/&faTP.naYikpC7dJ*yyQ#zj@ZriRP^Qi?SwIK%w@4Y8WmEx@g9Rc;t(v#TVg_/ZAZ2)fHn/Y-91U*NTx(#z&,7f4/WFR0zOM%Z0GLBEt$Uiv6lfd]Fk%P.",
    "@cfEj2(q-riz[v61&kX25Rt)Z4.#0$(P#u.7NADKH.Jm3)f%juScJoBsRP~c.Py&$;b=^hEk&(;IOZh6HM&0Fz]DcXud/,w;1SNe)/tF)-;Qf])kb0FV34t(",
    ";rSIFKp;@)0x_6mfI&.!$2Fi4poxHrqSv]s5Ai!/[c~gwL,*H%u)-3d56P;mpT5=S#2VEdeobNzKhHTZn#t(6KM,qsRRMw+,Agp,BT/n!l=W9ojChnCySc2L",
    "rJKx%5ps/BF2/AkXW$bGp![0xS3RKUHMYO4Kdok%d[vo&+N++:OHP0yi)zfk9[8B-7CozxGKtK7%tM7SXb,:$hcJ(A4klnF5XR[S;_,i].Gu&=1CaP1HPOkY",
    "CYTX~#=MiMkl^ktjI.Lv9EF3VgQT~Isn[:pPSE7Fx7UOM@2B?(60;x~gaQ*VW$2hk39Vk0$caD!g)uUb3.N;TQ3L/49Tou^Jmv.hB$dx,0tO60gP^mZl2tnb",
    "!.aRMl2AX!ewLZo80-n_0E3=nya5]V5+49YtK-pLKoQF&]sQ(=%mldTgIl$1iaJYL7(eLA?s6q$S**txRX[yx@snWaar~)p6m,!6U+oT&Nz%?EuQ,5Vqg#CZ",
    "EISnb$O(Li1DN?~o:3l=i/4-gB/VEbnoh?lockDOC)~)ewrE)D6j)D:ZNZTJltDpZVMcc~twscx4dxjQ6ck]PuX9-Az:T9(6z~$LKz?t,f(C#humPh8F*H!*",
    "IgGS_lnbx^gT.JgWEWs2Py%w.KoWkHxvZiLrj5q8$^AN0n#r)JQ3%evbs#=dXhjY_(G)nqVgUmLuNcm,9ss??PsPHJ1H(~Z=diOE=B+gMb^e&lAcY@T:-z.m",
    "Vvw77c7l)^8~@U*W&i_=%^LzuM93wjs+-Vim=zcDE(%E^[zZl2X=6R#f_~&wNCy/]wOYk!FuYj)9o4tzFwO]^Bm-[EU?Ec&P4,d3?@s!.WDWuYR5$.x3BJla",
    "01/otq)kxZ-$?_VwU7/fe_Vj=f&SCr*+@]G3ls4,=gN*lumKYj2qF%sXr%lAI+I[kjZup1xtfKE/u+6rPRghiRt0Xg&08QGB*udF,Bb)nAN=WOAYwG?B7F#r",
    "F@yVMAQ(Z3U_S]Q6/IS5VrWPQlPA:]ZC~v22$SBm0@ju5x8vVB%.)~,vSYTY(Oa!k)_#Z9%Msf!a7lp5b)CGxajmGuCSGU09nZRmB6?!iC=IBS7Sw+C.1XfD",
    "KJ)byH~-^1mW2ET2ox0O.*Mp)YqbSAu^ZCGU=oUHwCpEgBe1X^nzK?~9K;k~(mN;FPGN$/h#(MMAORS^NPZO-b]3P*-yX?jq&?E33l,t#LFc4Br5MnFo!%,a",
    "LIDK+Rdh=rgj0yw@M=1Pgt1VJ6l0hOnD=/9Qd0mdE~hZZ5C^_?kxqiZ5nx#]Kp.mK=D65,$b0~1ZZ_Es,bn0U7CwR+luAIP1J9Kfr+EsYS&K.O!c12YwlU]n",
    "?7L$~PU$SpCrdgYTvwG.P_e:5KkZu&8IQX/hqMBB.]0KaU=Lvp%zX+(NWLs@j$[tB+EC:tazfHm/at,uqL9^]%B?LYx^(gIiAWUU?%pCUU_9wyeg=8Y3VFss",
    "zOXz)KoJ0?Kt!T;.pRbGzyb-&WC#Y558=1jEMfr$]6Uxv=IWBJAH*65t&9Xh89;I!aiD6@NYf$4lYxMXP~&$s@5:=h@N_3ULyZNv4ltWR.83kcga$8A;@rP[",
    "Atr;5M4AvyW(=-afEGm!IBOJ%p@&GJ253Ma1Y!+h2$VI7.5$_N0bzp3A=vGSejZ?-*z/^UbIySk&d&icuna&0zzu~$?RxL$ego(L1J2Jx4gd]cx#0LD0W.)3",
    "Dif.MI3JX1hUPk]2b7.j5,/aY1IiRu1ej4zfI(Q[14K-V.ad$avjq2#I[HrVIss/!2VS0t6Yvs%bMavJ02*-:FD;:D%GRnR)mmf9CJksBR7hT40SvFpY0(1/",
    "fsfOs56e_oLhwbEnaF$qfrgGhxC]uwMnn_0sYN6JtbbSmSl%cRA[@=Bz(62ifp]V;03S#!05vGGqT~(:$Ff[#5(gElH$OSAAV453qU$,4&]0v)B0f2Q72;a_",
    "LYW8zKTes)d4RD.F,Q;1s(JuNew]PU09a)[6_4V-5gi;w4$O,32n$Wn4r1UCMRX],dnK[E#2d]#Arh(pCDCGgzt+5aMOaWUF77DqSxZS0?_hL)(+0]tyFblZ",
    "5elgYK8%V6;viBYG5KUwv~m2$5E)9a/06OIQ%oByMtb#REQkVVvBBfn&E,~E*B)+Nc~gySU0Or--S5k/A6BaP1*RKFj5I.4QJ;;@q9O+-Fd7KUBU%mk=*Kq(",
    "!$3*ndFc.Lz:Fg.8jw5~d0@PAMve!$0t?5^VCuvg5d+hZ1[n1XfI2O)hV3-lg=*05O1hlF03Q[_3Sm)&5C_x1.PKo6VU8iKrerH8P:%=00z9J%dUA];fs3ZF",
    "1Oz~TL4?neMic/0x*$I35uVa=unRDP3~;JOKc]w!byAB@4ZJV$a&58?2bJ82t5DYRUB/rbcMHUb9xq0LtaXRIw#pu%JnT43jg;mh?X6G,,U6sVOteqwFV.d]",
    "&1CdUmR?:.ma^MP#vtb&S$jdKk1AjYX^w:0@,i!,!%z[8(twG@Xa#]le3)4]Y;.T/5FoMxWI=Cz.t;@giyDkINFu_mtJbov5oH;LQ$_P0(%Qg!;mWVyx4N_+",
    "fl/u(YPt6wW,LsuBMiF[hk,*d/iGONO/x*)IrkmGplT2Z@61QuM@n%PMFN(vyTjEL0wF~N2$dE_SVUO_jYnJn))pOf3_c?hBxE&0,X?i3STKeNAy#w%-p:a=",
    "pp8-p!26O8xbzG90*6u0@F$43G6Wsb5k6z[9.t12)uujrk(ki(:I?pZ@r6[:QrEx^5/i~F4I!wX]bdmqQ&6_9fC!jGe_n=z8%zX12ndiu01!b406]^lQAU(l",
    "9nED3N%~YLa6^C[FzPJAi!nPUV,9)ugpC29:IO*$6aWSJ#98kF]ZBu=06&blp[FcTlmb3YG#H:lFt7,*08L~XvmF!yM$B^U0T2@T2%LH_ndKFzlU/5bW4nqr",
    "hY-_GkQwR(,m);w9vh5;1tbX@0Smd]YU2U40Q_1EFN-Ec3MLm!i&S7_2EYj$Ff-=bpa[a@P%Dktp6UlR7zywR3Z!#YWl=u!7++Sc3+mN:,wA.Z:ed;4fUpAA",
    "hGR&;hA//NBuqq!n9S.cH^=mE(otZ&V7(!jq/^=O/*Wc]sy9ERPL#$[2t;r!!eD9-HFMs*nS~&JCBikpGN%aD6IX^aG0q4COrS*P/_*Wl!&y]l.~rd=#JqBV",
    ".@4h?#E~%&1QFs&kyyk6!5n8aYYBItx&22l7&)y[,bu]9LY0K5!w?galg6^gyAipPkV]QY5,%8%,RXfRxJI/W7G/GBe@0f)k:[o,Z5owY@QE~$KkZvDw@PAR",
    "HIx899_%N:q.Q0W0yuzTgIh_KVb2u)EC4Y7x0D%Kq2SEQlZXZ#HM39i=zc,hzylH#5FC_7;gC1jIDlfUT5pKZuN3~n0RBLwOkZ9Qs00]F@/.MQLA)[/tPI!]",
    "iu?I3Q)eHQUE8A(H0UO):4#l:2n0QOg/aAg:;v~Zyfqs,/^!Bhr?;rM2UWCIs6c+VQj&s-oFEWTRtX%$2FLh2wF=8NAL8KZbD#plNxYgXOaiwjMoDSR7EFJI",
    "?Qry,]_7@3wP2yxM_h$Z3Q^Z+C.Olspi~7Ys7goxe6P5OVk+B^86@[V$ztj+Vk&f,[lS#?kPmYvloCHPGBy(*qd@As!PO]$)omC]GeA^r4Ms8W3WwWElG%e)",
    "K~IAR4N52-LLDn+Jey1eM~DcRha5#6!S/rEXAUT0ileCYo8tB3xQW.2EFMelR&e5gc&RK8NykytAcXuFQY~-S9Rxxs7N~uYF#8KcejWghzCIWf!4I@6X3,/a",
    "f*)rqP:RGgOPrEtFltexkz:_^GjtA0k5_+;9f_G;huUi2T/Y-8fffLyU-]g6DHl8m!C.fe5hEpsMTFv%KzZT/v-q(T6bBx)S*wtMc&JE?F91*-0#=@ERVW6S",
    "AArt=O[ud@)cvff0LB1FpTkOGC4dD/0FlJ,d[E(/c&Raf6XF!S0+0ebG@uZqFttj46SJQ6,U@yd?OTc.N~E#)z(2zp1xVv#s2Z-4cjV@rA,OPozzD@y7#D!*",
    "Faa2XLC^&5FvJTm,r#cru8kEFxq/Rph$#/+kV_-~=z+So0Ri47LCp_tA8W]d6ihRMK=h3-1Pt4lr[&,,5McyD83Yg=)et_dY~%5+5V?$GalvYviw..;5C]^I",
    "x/vs-8@6*L77k%_=Os6qfJ@BP9WQMafNq+ToWb,nil%@9Jwos[A%dX(v#nx)uNB3:Bo3fjKA2TatS^9?Yyl,oh+P7rEo!YzZsT[^$@-H^Wme^sk9YI,R:j(U",
    "8SGE%!e:N9Xfh9q$K#mzAoZ!yIggNo0UD*-s7!uqunsvoqFI7wRQrlC2]Sl^IE52nL,l9vday?9CKBqcR/8x&%q7e.1aZ?:Oe2B-tG!$hoz5I-qpq8i29-ix",
    "1Of^804x]]f(C0#0xZA)0whT2gaQ)+33iy1Kt:9tgC)XX$)I5Xs$2jF.]pi9C6wkQ-Q)oCz9c3Hhr;8lA~_j#u?w8Yw#IRgK#MThbpCS(5b1#&+Z/NN(2D6L",
    "0s#XDkduP~n&FdBP+^?v(TpFXF[H75X$fXKYz#!5lfH(H4B%z9wIlC^aK[!yz(EYkRI1gzA;_$XYSVt=:xK=+M~pKmJQ)zqaR9=#v~e:4nPPvM8OUA3Ono#g",
    "&7z*1UZT%J5-;wodf9-ic!FfWjM^i=*F0NUixnbZS@+iAM,_e%;?UR&3Kcb8N*I7aRFldBk9VrPm[j9@Xt5[zR37hDk5KvyfO!aeMN33?2pF:jiY5-b2f~XG",
    "z*M11p,*;JcdEo#i&&vgs5%5kFjTKc(eqdYrEL)@76A,n26J;MEEcW?;?TeoFbOOk5l,1569%upw.ty.C:wOPBNcb@h;KDNEIw(E(2s$odaMR#UP$/&P4?)j",
    "f,EvV1Xz6*2r14G=uDmcVw*4m:a!OS1[Y$/bT^S5Ob!9@0I*.2qM~*=1WXypkQu^kuKtB0oLfPhy-dVZ0A~+,02"
  ]⟩
attribute [irreducible] payload
def recipes := (CompactStream.parse payload (CompactStream.readMany readRecipe 40)).getD []
attribute [irreducible] recipes
theorem checked : recipes.length=40 ∧ recipes.all B17Unit22.Sector.Tariff.checked=true := by native_decide
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Block002
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow
open B17Unit22.Sector
def recipes : Array B17Unit22.Sector.Tariff.Recipe := (Block000.recipes++Block001.recipes++Block002.recipes).toArray
theorem recipes_ok : recipes.toList.all B17Unit22.Sector.Tariff.checked=true := by
  simp only [recipes,List.toList_toArray,List.all_append,Block000.checked.2,Block001.checked.2,Block002.checked.2,Bool.and_self]
attribute [irreducible] recipes
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow
