module

public import DiskCovering.N30.Lower.B18.Caps.Force
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B18.Caps.Force
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Caps.Force.B18Actual.CapForce
open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapForce (Leg Offer Price)

abbrev ReaderCS (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def readLegCS : ReaderCS Leg := do
  let a ← Exact.Certificate.CompactStream.readNat
  let b ← Exact.Certificate.CompactStream.readNat
  let x ← Exact.Certificate.CompactStream.readInt
  let y ← Exact.Certificate.CompactStream.readInt
  let c ← Exact.Certificate.CompactStream.readNat
  return ⟨Fin.ofNat 40 a, Fin.ofNat 40 b, x, y, c⟩

def readOfferCS : ReaderCS Offer := do
  let tag ← Exact.Certificate.CompactStream.readNat
  match tag with
  | 0 => return .none
  | 1 => return .first
  | 2 =>
    let err ← Exact.Certificate.CompactStream.readNat
    return .free err
  | 3 =>
    let lo ← Exact.Certificate.CompactStream.readNat
    let hi ← Exact.Certificate.CompactStream.readNat
    let x ← Exact.Certificate.CompactStream.readInt
    let y ← Exact.Certificate.CompactStream.readInt
    let off ← Exact.Certificate.CompactStream.readInt
    let mult ← Exact.Certificate.CompactStream.readNat
    let err ← Exact.Certificate.CompactStream.readNat
    return .sector lo hi x y off mult err
  | _ => fun _ => none

def readPriceCS : ReaderCS Price := do
  let word ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat
  let ear ← Exact.Certificate.CompactStream.readInt
  let lo ← Exact.Certificate.CompactStream.readNat
  let hi ← Exact.Certificate.CompactStream.readNat
  let edges ← Exact.Certificate.CompactStream.readList readLegCS
  let offers ← Exact.Certificate.CompactStream.readList readOfferCS
  return ⟨word, ear, lo, hi, edges, offers⟩

def decodeBookCS (p : Exact.Certificate.CompactStream.Payload) : List Price :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readPriceCS)).getD []

def payload : Exact.Certificate.CompactStream.Payload := ⟨4767, r"2;0^:+5]z?l/vCX5sJJb0^::Q6%z&pG$.b$a8yJz@Ecw55I8?t.BWz1Bp@e=x6$erOkbKGU;4Sx?x?qD(rOeCUwR+6$VY[tApnt!gaSw_FKi%Gp=#g!4^c_aYWEnp;ee#XK=CKs$en]&$ObTF2+SZrUj%f(12INBCX)Wi4SqBkPG=:,fp]SmAGb0wmH=qT,tg(&m+b)I+p262,c2B9!T0Uz.V+gZa^gt~2*CpI+ih?bPv;dfN9sP_8D]o.Mh$blCbpjnF=bnYb04M~C6)la(cbW351xHoXAq$R:8B^$)QB&QS6o0E?I:%dzzD$tSLP?arBfcpDhy~ot+NsL.?ilwypz!h-Setmrn:/1Vp3QF;QWrR;YN.LAPgGjNcfCsYqd&:ZM6%(qLCjrav%gWDWpI+D2M;KfnpF2=.==e:^z1(E5Z+hH;(QpZcXhhOd8h)?p,O-AwC6:%)kqbM&64kJuSmE@W4[HaaxyFsir&)(J3bXlLRS&2TPdriMb5[M4FGM[_lmHeIr6[NN,!vfYx]xVM9Y95FHbl1Ev66-x$[$G4DMSH=G]%Yp?Q;U!Q@,4vJu(03!%UK_tCxNd+k+hy-#O1t_#Y=um%8gIxeVZstvqAYN2TU,,f,D#xiXGY[:.38cTa16/5X-QwTiU^s+QUbq3+m=o;fZ3:J/7H_*Lc^bmsz_m2Z0?8f),N28a4JG_@8rwkM)xMBi0[rnn/-5qWU./p5;+WIbt/gI$IMVR:$r_cE$LQXr#DT42jhQdsb[UQSyL.Kcp?GR)zqzZF[n?e]#fk%32wQy+Jc2,8y9NkC-)z-*Kx/mrLqd4K)haJ1)JoI#M0:cFKqP]i0!k?Q5GELePue#&fJvelQ3=#P!+S;gfKcAj$pNmBA&,GH:.^e*V_CTmqkwDo-/Ta[kPHkDU.;,!4@C$6yS8:7AiXH-p!!EUrQ+VVg~6;;6b.df#1IJz6!;t8iVa~e#ng=7A%TDlz!(A&NdbW*OE4G[1HtL%9l4RM.^T&V)VU*It*#QAY5.ruB%/%9fD!=$3_tVbnFQ-NR2a~F/EKA8Nds7$5oTl1gdkvBq!A3jj95e~.ur(,#1Q_;d08R:afCn!gbR::uwlOg1L&=t8K2;WdMl;Uva$giVg3gOfz+-dQZpcrYmm%]4AEEzf,?!C*+j=4y7Wl@BTP&Kl1zcvuOyHiFhsyRZU/heJFX)d-uq%Ner?N0ptG(afKH$O@!S]Q0jvs356R-J@*]pl2/FP,AQCBQfJo(_1V#h+;p)TwKus7AM_X3Fc!$Mkyx!j]0k7x#@eeR-z&LE76aWMXl1hP6XUJ]oFc2EV3)u*sNlS&xpCNaqmXMDTT0#LLP6z~!%c87c;ivnv0nBViX#;3jgKt*yVAi:XVOmK,7!!z$0XQe]L.Hv)J2(=Z.DK!:8$olg?@/Xe(=s)gsduECP]4:a.(8UVDHtLI095]Pu~jNd+(d-yYrvy^,2cE37AOzg]5ytnvSZ56B#Y@2$3OBHgR#&IGU:;?Vzd@^-b&Z,xYQ[abQmT[OKreY:&GLO7$(oVoc-8+QRCkPCeOO=eHZo@y8s6RQcGKdbT#J4]Ely)kz%69E1Qt0mB#[1Nvp3./-?9dqla)ofB,.(Ny^YtEo8V_!MEjc;idI)m!*vX^D3BAb7yc]$*ckm.UA4M33puOxa-NDxf)&wvs=?oiA/WHj076qnxS/GE;p;5aw56otOOd:P+]siyyz&Wk#c#2FWc[&/_jtaW!(W.AlAMn6uenL$xSGL(ZGKPEfmhrOte!-kF9#W&.HiC!q^Y[]n%7UN:#DEl:coG(xONCtBvRO1c:rd$)jOISBy91M0;DHgH[Z:w]DN^IolO(4X_*8h7.QHI!d?D),?Zg&$[%mNsT5/]kNpp5#ECVrN0@oj63*,+m@=qA#5kXS%UxV3~wZ/]h4R$YVGD76[?J[HeeCPqjlF69(ophdy@(Xy!rOq.2En[!5$%20rVsS0X[rEU/jcVkO:7yMkF8?As~oIk%^c+AfS,^OeSF/GZ+u+2,K]!N54C.,qOQ+u7,+sh]K5iCl3Q@a0V1G3C_44a3;&7JLd*w;Z=~:UIC&t/suC]aN0Mmfq,josX&7!f(!_9goI)fA[%h?gaSq]VId&AJLKbrO/f6E1+joOaz;=IC@/ZXAs_m5Z,mga3.wFrUk.3m3.N^B7Z8913^(Lh1Pla35cISR6hsVP2[C2)R11[lDK3DN0tUSSs3JizXJL^%VY.C%8,*d*78c3D5Uv($t,3C1]z,s/l1Yo&BtSTF03Z1&=^r^/DWpI+AzUljdvskC5c0A@0OJUNh&0C[1NSNovC~P$77q9~tF8g&j_]k?5)ANbEP#MWyZ1;?2?9lfOjwtX1%g17lHQ?_Mxb1z!jWs;$Otvp&/gCS;D,3p,59PMd!T2rc;/QBc4k=GY6,#C3/!nGPDsXD!]O[flGSe)=e9=rjzkRd5ogS2=szBskwWhxnz:LNDPcZ-1M^,3Ab?C9Sg=M6-DQ[$L9aY6F~h!q-)-5j:vjrdL9O%IGXU#Aa*APt%WZ(QL9R)$lIib&f]H[8dxS*JUx0O8(o/X#uu[uS=1D;G7s@cl3a-eX0S2^Ub(C.&I!bBma36+OFLNOf?pz5^C~f3jDkjIWvP29?xi$6jy/]WaFkx9KVMC,K+DvD=gR0iN%)D$N8exR^.qr@c%y90$.:hvD[&zh-Ao:Z_6#yzqcAApFK+-&M$HlMbUVUSqNvMD3lL%48V(TymuR*+u2=f=i$bHOoYYcfuifzTv2o(oVc)_i#hzXcXl:+57aZ6XYz(KCBiX^lTSIAty:SFPPAm8zh$Y75j+OoH452@BWV2,DraqGO$d5.W[lO;/)7&Xvj4n!/sUGy^iFxX@9aQk!GYk&@AxM,Slhm!pg?N=Glg*ly*kp!B:eGvx)v~UCs6X8G=&F3!?YHjIP-yeNk5=,-_&E~6/:TT**mx;J774i%4.JFH^ie,,/yC9x&.bKF0KKlb/:vR,Tp1Zs.mu6.ec&3s265lR85Nm%jetO$Le5RPG8tf)v5NlbOFWAfAq?6J_o#uQGRm&b(WUG)&VKVFGdd$HW*rKvYj4LESNV,G~iqDxsk/(x_l3+3fgi2bQ@joO?MKuNkTo?Zg6nEzeifYaigwQzC3_zBQYYqZkcm_4BB!g$j3DC#TD/3W96d;)FQa_U1*Aq_M:#iuZD@jH[imOAZ&e!V(huN+.e1@xqsjggJ(5Oh80tUB)nbeq9-tGjq/%^qZ5#RuS1Bj,nJ))]ai9$r(q(]6aAOs;u2tYXE0xEz0rO-tNZo_8VZW_AWNp.h(F]3~4ybvUj0fmNuSq8Acj#m+~ASz+:h!4CX.GKY&xb_p81[S~!STZya])GkDkdFWZL-!?rc;bsz1V9K-VvvAw]/gzOV8bI(pB)CckUhA(uo%F^WVw&*WI,u@21F7,](ut=d_gxwWA16DZ*X?j*H(~y()WbG85s!X]DhMjFd0[dOfUjsA&C4T54QF&eaeFx3pf@cYGp8MgsZQ_NQKA=TtJ+V3CP5VoV17p7f6FZB5nZ/B#0[8!tx,h-fR0[Fr.+HsFENA(^_:Zt!64j3P;o3G64&BAXU6D42~!R110!~G~gsiYd^+J-bcJ2428g7aKuCi$3#O/v@u36L@.,qL.9,PL@!I)L[C3^-Sk^Kh!QEtjuqmP=Ibs?0KIVsM2-2J2yj5W)d0P5^3r/z1r!Oh)C,hSsxE)j0tUSQ0FeMOOJS01eR[&];UbR=4HUNmM$(/-EHTP;6EiPY8Fn%iXpC[RWbu-LQ2o4x5ab6BI^7PL!I;@Q$$)NK+&Z~Ya+VQ#-68X0=:Xn+m5T@WD^e*+z#!MU$!n@]67fkj301.Dz#!KI0DQ~WSUE[^gp[sX=lhfLWx^#Ulb,^$2XTC-SJqnUyHF5oo(togUNfku9,[#rijG):Yvp9Cvlmc1vPpWr(T-wybb/fQWS6bFmUWATS~5OYfn=,Lbd(G0Y5=nqQ,t[Y5w^]Te^N1ml0@K7EH8#Biw?$SN^e5MCPVQW=:?NM(7(W!7YnzTG:X91FvwnW:wgjOnMTA40pSS*Ekz/LVq)8^-1FxKs6i?8;s69=,%.RXPc:A7=)#y2((Qx~^0UzVDkk(_)$e#=fI3zbnpd%rEPg@/apm[:d3h!vY?7wBdUq:7qLMJ/O9,,&A2?tKpswg_#e@?$JMDJL5NrCi?WpyBc%YIjYUPj@5Nn6IY=b~aT%egIa?-W_NRNlPh!c/g1Pw(r=HDq!.BEw9e5jECI@@0r5NlmvvCv$QsHl[+k:p~dS9:0%WUIEpa-od)dg_rg&a$#e90$-hQZINcONC?Xn?&~nfP,3QJl9L=pSe@m)L!i:1bC==l:%S@T56S91i%~BY]Ew_fiPb8x]eUWomU31s1Riy9sLieq6Dzvinao!.-JmUK,Z08OCEyYTr=&S:Z,P31RCRq,I@4)wTlP.t@b5J2pag2ue:~=]wOBsPIv%sKumIi0S+o85DqAaBX)^(k+ulq6@UgF7D5B2YS.8gHkaB8Bnud-(?kMhuYcXLU-vE)PZ/W52vHOu:K8x,iWMa[!LNuv$-N?JRH(6^P?l=q5&S]:fDppskpSU]AOtX[h(I[?3GoC0t+g3QU~6k-.5iErObo(E(js+1AQ[SjmS6.rBS~DO9~RFsdp=J_wHACEKq3(a%!2Bn=q8G,NMoUo80zX&m[D?NU.BfU78~kjYavTxHCuCk5eBt2Zlu1W7]JW.VUOTt!NL*,NdcKOPDmM(t^5j1Ty8NEz%lmbRyVjikZZRJA@EJ82n=n!LTnRKNG8Z8B!X-$l1L[W1wb:[X1#[Z$Y+dz39!!q-F1Zl0eB4c0hwW*jRBs#0X7wQkp$W0F9Dvv)dqcZA!rQsCxKy_DgmCq(/0Q=kTchT$0JpN11yLPfDqy@kpSVyAOtw7S?&(lobU03&!:-1%oyrOPge.tgB]_D*+D@99.Ne%Rb((TXuvaEbH9PLBP9=8UV^xPUR0(ZQ2yh2rUnMGuHIipAaH/pl3)zNc@e@$W*z~ZFbvlfNDRs)KpEGfJ#rcGEQu_y65un_0iANl%q)2:49KPcGuMhpsD%a4Gl/QJw9;8D)PRAmrKoJ?.Z+a+;^wT]ybPw0mCK8=7I(ciARyO=QuULZTLj5Es)P*UNzbh[hzXEV0E81]hzA%%n/6Hc#S2?BoLEZ@FscX+f;.L@5QWcY]HS8Zjw9[2y)Ll?N5?N!8YSQc!uP;fu_x$eK.h1wAdC=Us1@kq###]%0u6e1!v5X%9zw+#Y_1Jss)!(aLgcZ(9j7bqI3#w9.g:ROUHcY,1EesOR=f/EQ*-.9&/IZQ8CvY4wiqav5uM*thDb,yxi$c+oX0(:Qr7U5sbt7f4u(^q2(,U[Z-+?$M*-bN&qo&t?r_/$XwSZ4.pBn~P%PO;vIVl=,&iYVroch1i!6eg6b)ForV8TKd]7W-D#tSClMUxC2e]JsJ8[wl[sqz8tR/HprjwrU@zgp(@Na#eO)A@5(~c6+)~[YJ@%;tbQ91^65+EE^LIg&Y!c2rd-/~wl6;peRw;;wq2X5fy9j,S)]1/2W#37,CWQh)k1^9X?&l7ADz##.7s*4y8C&.zSVc*7w5-vmB6(C3c(RqUWNsN909sP/d%XdWfBE$VO;2RbUOF,5a9G[o=&yY^9N[j~$VQ4Fe,/P74P+AJ&psqk*qAa~,P6.Nb..-][NbWjCqFSN@.e4r)8Sfki3$a[[Gd##8us9FHTA~6ul=?L/W5%whwgCpUXz$xJ^KLg&i9jKXlaNZd1gnT*p#gbWUO@hmO1u(40XR"⟩
attribute [irreducible] payload

def book : List Price := decodeBookCS payload

private theorem paidAll : book.all DiskCovering.N30.Lower.B18.Caps.B18Actual.CapForce.Price.check = true := by
  unfold book payload
  native_decide

theorem paid (r : Price) (used : r∈book) : r.check=true :=
  List.all_eq_true.mp paidAll r used

end DiskCovering.N30.Lower.B18.Caps.Force.B18Actual.CapForce
