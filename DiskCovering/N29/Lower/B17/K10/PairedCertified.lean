module

public import DiskCovering.N29.Lower.B17.K10.PairedWinding
meta import DiskCovering.N29.Lower.B17.K10.PairedWinding
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22

def payload : CompactStream.Payload := ⟨2674, String.intercalate "" [
    "1p!k,2j~:;2L%HH9v2V=Wke)H0sv$Hq7WYI52@j+pG-br1TfGp7?(!s*bZ;n0D!=700000(8T_%GYO8~Ct,jqB[j%A)&55h+x=]+U::_!00000Mt_eS7#)xS",
    "(PP^.d^Ff5Q+/U,B+H7wZ68[O0000000000kH~..-&?Tk+on2%Dx~^P;bY5n5AwN_AS;MT000007/Qo(0a5uNM4a5t;:g)xBA5l!A%Z2r9Df2Z00aS[00000",
    "LIV&0/]zbstA5A~EJ90XglZ%XW!/ic006+-000000m/XX,x;jh%VcFQfQC1#a:*PD6%6D.0BZV100000#Q*:R2=c2zsoiRJ/YFbNYUFayFXYW@eCIUs0001B",
    "fB*mhACeJ9.ka98mWJ,O1t&-?Fht]BXz*@TfEO[K00000F#rGn-]).yn]Ke#/5yZ~;0^M(@O(t6mzc5F02mHm00000F%_:Ivr%#RE_H[7Tg!trjm?T-7qFsx",
    "YnJz8000aO00000]Gf]vH+G32=ei6f,i_1p6LY/+=k;r&0Un8P00000hyVZpcy[1?j%)Pd=2VC_8anK,bqHP#*iCYh0009600000;2XG5vCbQi&NreWi,KrM",
    "vV4?!J3j+*00suQ00000L6#?0::]!G(?9#o1%8lcO2CX.uE?&g2#4_B000OK00000]HV(ih;hv.P%6zNl[X,+%0m(9JeZH!2LA9E00004hyVZpWO~45l.m?B",
    ":2X9Nk9hSWI5mR(9+N^~0009N00000p&JwcJR=WBhVCi;IgEXG[AF$j%1rVx-rl3G0000M00000.$?XKV~vVON9n%nZKelDGqtwbEjqqo6.1x400000KmY&$",
    "4$/f];tc*l5DX8SQl&dWPCKv?e#nvi0000Q00000%p,Duk$BvC0tOz3IoLkMLA[vDR;j2Q0,X5k000006aWAK9iR-xNiXRVOTUl=5*R!ToMwF4I7k@f0001.",
    "00000BSysl;m)+A%-C?5AQ,SiEF+B@eFFO$AS&q@00000qd))v2Wf*wQi~hGSE%y4*ESY6RJ$pJX,XSh001B^00000%~qp8Ik~9p)3Y@?jKGW9?d(^EpHIg%",
    "1@tjJ00000wkQAqK*wil)Z!i+gA$-2/*x#k5!0C+E/3g&00000KmY&$]IFJ^$fVIgt[ly!57M$BLC(J[3iT1@2cb;!00004hyVZp(fM$#!R5l;a4r+Uah%BK",
    "PaBA2(chE33/Gi100000TMz&MK%/x@jO8A@6#pSB,mn6P%v9JN7We1#00000pa1]:9.mDD?^4Ps04dGQR,~wv)NRzHq!FRU06@k,00000R:c4SK#/XAt*w06",
    "7.m@-w1W/izHVH81iX=200000C-$KeJ3tz;!8;:1r&.(&Rt;(^,F,8PfUa%R0098s00000aLtMUpW$KoZ.G;PJkea;-Y1X_!R.4?JWTqC000CB00000?8uR:",
    "Tt)+.(P2ibHHGXmzZ0^tbS;0O8h/TD00008AOHXWM[/Sgr_LV=nDgQi1(MYIACHJ3%h+i*001x%00000W*NCaxSSq4$mwf[Vt+Zc(__@B4UJVZ0RcWz00000",
    "&58g3RT0_zseXJmZG7mP!.V3u(b9AQ2q7b-0000CPyhe[c7ir+rf)bX-!S8IX3g?y)?rjF8(D!U00RPE00000HQN*b4MRh-^N9@ORA[q8%Bg&=I&NP22ppA0",
    "00000*q]IaCm)y&S^hklu=Bke1cTLsyA0,MUGcjV003-M000009kBoaf.!+u?7MvZkkv.KksNt)7n]YqD.N)*00Dr)00000kUL=kw9puKSgvmO!uh=e87utp",
    "H,G)70s/Kz00000+mrwR03+6cn;eFeZWXFh;$*HNhAA]TV~lz30000000000whq]!g[f=]Ly,o*hcg29Z[c#E[XX/R001M~00000hQ$B;n85tVQjUGV2J#(f",
    "F6bH-ay6Ko=[n[I00aed00000p$&)tff51vo=i4J6V5SsFq_T;.n],11O0kZ000O800000wBj2OOOqnQSM^5BQ.Uo!P.f-hLqvhR000A4000005Zs?urb[]Q",
    "zv~0oJ0GHE,]Li@vT@^!00$k$00000#Q*:RNcFge]q8EbS^!QV)!?vx=u4tX%R;~#00INj0000095yHb(gr.40d)3UJ9+V,F0o/KJSBIcnI/Vn0000100000",
    "+M6wkj:lwyU#X/zzF%jEu*0RAbA,+q00aix0000032aaRKp+pzgX.U~fQ3j[&,q1vSkbM:,x$ZW0001100000n,bW7E66V&0PqLYzNFf-l*QX/uT^$1[mGbd",
    "0000000000J4z+7N.Vr^@FZ7/CBaAXQlcO52v_El004kE00000VJ*r4]A@]idYg7l,Cu6pCY^_7PUJ.y1ZXRJ00008Pyhe[c7i!.x39PmUGOPRslB8jf5KO%",
    "8PRRU00IDe00000IchWj3Osg%JNX=!)mS+qk4v#cET?dk0K~X*000036aWAK9i^RjagVSG/2^r@ZZW5p^5jr:i&eX=002Pg00000Vw#Nr8YF_BF5/*FWIwX=",
    "X57D;mCEoX@;x;8000-Q00000/LI$(A/HWoI*iP,9_4X;jP[hky4([wJ7S~_0000mKmY&$4@u0DSIf.TsdJYSLaBZAxfd^]7Om7W06.a:00000+hTwK9yE5w",
    "R2R^QzqC1L.!A+w[Z#BB0r5ou000016aWAK1Gcu;8eh3%SHrfq46$HSLxHbZ/8ENm000-R00000a9dHJy)2_D5wQKG1Xgei-P#e0r74~iJRVG40009500000",
    "]OGpCC;kO/8g%sP$oq9v9K*HdzkQ=j2eoKF00000hyVZpA;tx]gj~-1:4hF0iy)WJN@1)wxQiJt00aO5000003v5sT?o.VPJv2cD?kv/dHMwBQma((-Kq1my",
    "00000Vt=buTz1yuM.s8Cg+&:hN$J?ctl:YNA)3?k0000100000w:KLUU^gc([oqh~op+lspJ&2Nj-?8m01y_(00000V?N;0@_qSU(a=0/JU?C9+sdE;AtEL_",
    "r^5O[0099y00000=W#Xd#NnX);)Nf+C/qq-?byBS2h&bYe4Tf$0000100000+3_5tApF6BT*et@Xv~JDd(mO*(2g/b00-*l00000jBZc:NeGVI@6b@7)_9.H",
    "LYXijHg=o:U[cv-00000Vt=buV0P;dp,f(!u46#_J]uZAvpp6Oz/Efx0009600000qK@LCXF(7hM1&oAlEiSzn/q6+j&#sl06;nr00000*2Mq,u+Z(z(g4nq",
    "3-MhlzLD1-++a6i11I-:00006C-$Ke$8T/7kN8qWAJF-J7&8^o21YN,niXyv0000400000/+:h?:qyA#Npb9U7![X.Ql^T7%C?;U00nNX00000w.rJr%17sh",
    "zN9ap4&H:67sj#6RhIUXV^,Q601!Wv00000jch-w$Cr/K:!BksMp~D02DNV2#2a2Lrdk6j002M[00000pc:eKCQ29[JzthJO_NiA:-6bI4WL;~0KmU.00000",
    "*5v:I-Lz:RwswY$Ig?tmzdg:h0#YfL01!J&00006C-$KeN3RC9Z?G@D5RRPm.[7^~0j[t,F-8C605Bzs00000d9gqM&NMrFMh,6r9Pkmqbew;HJ#x/;00iys",
    "00000iU0rraoGXQ9%t!MLZZPk]g*n/p%=!qW[KU8000aQ00000JUOV)Z.sJU!Kagvffpl(/5P-S9+!uj009H200000&B@1(Vqy95GaxZ?yyg0]AVk@lOq(Bj",
    ")M4,,0006@000001Dg-4UZg^x$,li;$(E4wIekFDUPW!g+:$fl000Ob00000Xh$^6Iw_SSVCt]@AgIGDE@BDwcSZMU000(s00000Ik[XpR02JA3zeozx^g]&",
    "wYt]8d-p4Nu(J3A0000100000+tJO6F,UQt+EU:wvKr]BCqoiu,;:!/00082000004]T5Xpp6d5nS9P5IL5!bP:+Oqvf@voK!5q%00000Vt=buOm/vCsMb]6",
    "Y0;eG?0U7$-5Ae]![tuB0000100000&yQ,flq[%6x~XD]W1M[c3RaDBy9][O03ZQO00000dvbsPD9C.*Y8Si]-fE7z$?Xp5Wa![c%KOL^00983000002/:GP",
    "[dPsJ=y*aKMOazZ,(K(-DVS6Iojp/^000I700000+rjOK5%.xdFj]2,JLA01@KL!.O@C,)00054000004]T5XLyZpK$7AfD:zisW3UA4+67o]@U^]XN00000",
    "Vt=buW7Ki[hIC*c0NNG8i)k(hywcrYztUwB000MP000002ne76h%6tGqcdXdIe-s9/0Fhg9XgT:kbN9%006+F00000J[fQA:KY@F@jHod@W&faG?/;wTD$NF",
    "00CO&000000a?e61@x*YS!3UyTos!Vd.5yA&+tS_Ehtxn0000GKmY&$KSB?0mN)!FYv=S:QvTx^-OlhWq^[pZ0MnSF00001A?,pYY.9RH[]jHf$5U,Bm83O,",
    "nm,8zH[,lh0009500000x1j+Pun@_8ljc=Xa5E@VD~ffRk83RN00.Wp00000Xb7MHc+l,2:3=K^9wqG]0O*A+XF;W!0dl1v00000C-$KeN9%$jZhFo]H-f$,",
    "v=K7OBtD1Rn+-MT5Ea~i00000L@h!l2oK)[ER2!bD8h6[R~p!zY-AznV-?Qh0025!00000Xo!FSxbXcT04!%W:*wHaMhwCXfI-m1N;6?z000A800000-E-#@",
    "VgS+l/y*V3)$_4JNjRa*5q6hEiS3!~000CF00000@2D59XU%^P+-w.pBEAl6,K0EySPBG#9;K3j00008AOHXW$LqpkBw-$hS]LEwJEPyys:fGRZFK5%Fgz,%",
    "00000#6SQ51[pT,lEdA2sr)SL5sH@ci!m*31Lk6/03c1Q000003J8DzNDLpaYA-NMcPfNfS,olkQu+I4NDX@G004lg00000ViXYo-0y*op!1VRv#3uPh@_L1",
    "9Q,$q2j!OY0004i00000e*7pRxj#U(Iyf%G#RK5+&UA165*Gd60*]z500000L-wH)82yM-6&Qp#jjfGo(27,4uAlUfd2SD!0s*sB00000sE7anz)^_k.@BgD",
    "aIvacXE,Ax=utefvhyua01N_p00000fng8-mck:n$ocphb03EnOjY)o(l#iW7!V(j000002%rD_1Rt?sy?94^U^^)l!OfrTI=~O(LvVaY06@J=0000077+jd",
    "w*).Ab[bpu)Y=QHNb!&u&paaTY2Bs?0003200000?Z~3QJJkk5y?sPUJ?=4:[:]0ZIwJ.U5/iM:00008AOHXWJ4@nFbh%?:es7)rQ*KokQzD_tZ*:1r004jw",
    "00000Fu2M9ip^mMqWUWwT;KLv2SU@V;T3wL2+91d000085C8xGqxOMu+W[mR-b6g?X=^OHnY1)7gix&*00cz(000000w4eY#0O~u,8PubGl1[QL2aB,7c@)z",
    "FKv*Y00000KmY&$KWG:cEfgjk&/qJ=*vON0,$EKn8g4O5fuvp?00000A?,pYG.wu9k7G:Kcu!;DX+BI,ehNSpT@i5K00IMS00000BVa=TI0i=Pcjbso).:x$",
    "1^PxQm-ZaVXjv8R0000G00000mNo/H/.p.V$p;0p:YcDC&I=+72W*E#00PRd00000k(2,cp+nZ8PD/ZKtLNZKAAu]R;ZE_1I!jC~000-m00000;Smp9VUmSM",
    "aMrLQ[jA^r,-n)]khAIUHq]ho00000KmY&$j;#vN9tVu0VqW=^Lu%6uGhs[fh~63_002NZ00000*fb)5/jfn*:tu2I+-iL4-.qO]1gx$)ii2#s0000200000",
    "]kUjE2AU]1kk=[HSGNN7-&AJ=fIady0icS800000hyVZp5736t3-Pran6^x:v;neLw0V#Ewxn3sKs8@t000002!H;pp#2POjppdU+vMmc((pf)KJe=(R#RjU",
    "1@p#W00000(1,v42oBQ*.wc4D:mAI=(qXr?rt]NaamE+h00000fB*mhe%v,PNy:N,&H6shgGPY$x+EAj8JriT1M+6100002L-wH)p#8vXHA^=YkfW$&CU!j?",
    "z0r6xnWLJ-0t6tf00000-D[VK(UJRr4ru:p4aK24#3PaXXfKyPW@9,201OWg00000A-Ay-d;N$*PXpj%M1yiFhclmt.*12+L]S$X000mS00000L:q!2vNq?D",
    "d!Ii+BXt;42Wdh;?-S4s0D*pC00000IwAl7Y-b.$efX!.IoBq3KV5uF#l^W7:K0^o009Hv00000&~!uqWw5~Y&E^cVI&N,q6#toYpi[QS0XdT$00002hyVZp",
    "k;WxFkZ~b#1jMgk6Xd$R0[FtgQL0-L00-!^00000Vc[$_jAA4AN0Z5~cu?iB)D5]O0K_&SOy@k%000OS00000XanLPqgF-ony+o~X=jBMYw,hwIxk,N03bAP",
    "000009_z$Rek4D3=DT]e-#2fQ2efqp4S7e!V,3@+0005E00000=IE2]?%Q[9E4TQIL($A6g*KeW3Z2JhCHz[I0000000000sKb0jYUilO;!+HKsIaHfEBEe)",
    "*]rQbAUVP-000001V8[)435x.g.e5L6E6Go5U%d]nXv-:UKh^@0000$fB*mhe(*pd7@.0b5$vA!;:^[8Q$;1tTdFnZ0P60w00000L-wH)$nEHW08%;;D!^l&",
    "Ci=.r?/ZB8p(b=H000C500000:ahrjDVy+N:FZb#.8WK]]1dH0AqmP,00IEI00000L]I.#oetiJ:[i0*N2Z0$%ITbjdUSe^ES?Kz0000WfB*mhAHEQXr4;!=",
    "(ET!R-7I8,DjL)1!BbS,fctF8000005dZ)HLE2#9NpCa^my3gW#TpGFn=KeH#o3NJ000aQ00000py3M8jlf~r+z6QYvQXGBC8h4G(RQ,z2m~ti00000hEM.i",
    "3Xj(agK=([^G7xHMpbF$XMVF_9*uPZ000z8000005eR;)-]+eC$7K3qTz(7Dctl=f-B]l2X^Mj%006,L00000U;LF!Ymy]C9Q(1Yo]b3INpnhQYXZ#jun~;C",
    "0000100000e*8ot!3va^L4WU_SjWGhYzQ6S:qm2m12S3u00000L-wH)$LRxzfX:y2AedNN@6I^D2G[tg(N.!_AQ(?+00000gg?iQRDO~-jtuM6bas-6^1Vqv",
    "h]hdJJ(f8/0^QS900000h(rJY1@$XwPcR/!NWyN9+x+J9HKBgW[t!mN01yqT00000ID^j^7#wz*6ZV@lUJB3b)O#Zrr=^.)0l5$]00002lmGw#WA,93;?a)+",
    ",L,qg4YtV!1&EAOidSse2pC:600000Vjutj0f+2@qy0DU@%=1yV(9gGZ=zv+nlh6#03aDv00000h]QkuG!PHprYQ%UJ!9Oxs+=S!f1ygoSNW&P002Nk00000",
    "0C9+bNNGU*%sek]FCa4gfmEf,wMxb&@7Mm60006300000(nlDGW.;7RNQ]PW]R0pRv,W,RbY%FOBQEh*0000$fB*mh?(/9SwfbSuQQNh*fG[d-6mkz/3.G,p",
    "1O!)I00000Acz0_z!Cc~!@hEd-cp;l--NTUjk@F$FyPU?01OXi00000f.X[f7lH%!hP87!N[AAA]WF:))9/Joy8Grq000OU00000KpcV~mBv~:%8gEk8VyhE",
    "qa%^dU_dzse$6450000000000?byD+C5NJ-hD*FU&x.Fdj*BMM:$kF21X2N000008AOHXWJxd&dhIX!G:tXpSee8r*@@CA:IodGL0RiDk00000$RYp$#Dny~",
    "j+O)wOSRF/.%AHtp21-fXynZD00.BU000001fn1SdIbk,#i2o,Dz~dasVdy~UEYG:5Ib]W000005kLR]9zAL$-cEm)pUx3(%!Vl6W1is[OMj_.0099G00000",
    "*h(S*;D(*L5.~OD;L!OsbJcL]VHzMh&Ftq@0009500000/p&Rw[Pan./NkqP-_4gEz=5==hd%-rAuvm40000GKmY&$euOzhmaphE=eMD1[!%QJ3lj;_GucqV",
    "0yCqM00000L-wH)hiOBUN(06Nzl6J8)M-liDzlmq%6_$I001B(00000VC5M/*V6&^GI#Jh;%13^#9[S%qZDeVqqJfK000aD00000rjAh%b7Zj]v$;TTpoZsc",
    "lH^wFhtVIT008-700000CJ@Jtb@6;m)(d1^Z?e$tpQCDge+VW^fL!@f00001S?xk5KSCVAHg)6:D4C_r/qClxy0XT,lsEr$0S8]H00001A?,pYgY+=XE_-YA",
    "FmVa[qfs1pE3-0D-.N_*7!x=/00000!XN+u5.5*C+Pc^a*kC=zf*:=:M/yX9v?AoB0004j00000)Zxq[Q2!!hvQXM2ZnUQUvT;XXPgflU5DydZ00000!XN+u",
    "CO/OcWcqZd##V%,@n.[76hIR9A^nLc0f4Ar00000P9gvRe1vwiLiRBRmL&/8/ZGv_E:2^A0fN]e000016aWAK.M!fljxqWmgIofq/^MfmbsFA8Sy7/C7!2sX",
    "00000-vfJ3#mDXh@w[fiMpHpnU,%6.Q16j*TL:Ef03aKF00000iNrtvl7WuiH[f:37Kwi^NQU]+%V;HI04owJ00000R)7EikI/@BhxH1FA^_8pm=ZrK2I4QW",
    "H18eTKt&W%00000h/2e9=a+(DSba-Hk&ihwi~yjV#IbJ=Zt0t_000C400000Q,;T+o?uzE,~m=byB8?=[Rg8A-mV0GU]c[V00000h/2e9=clq=gZo@/eU:H@",
    "xBVxBU)2pBUTuKg1??nr00000IEVlMiw=Ms54z^X+[olaV]W%9&;HfH2HTC/0000WfB*mhe&kRx7/,9:mIB_[ae(R7,Sik2e%gDb0TWHp00003L-wH)2WW$!",
    "y!qu3kGsUH;oe2!CavK*;+=?H001y200000iaG:91318Tk]wC6)%%$mTXVi8v[i3!0Ra8o00000phN%wgh%QFry0yfLfx,+pPG&7cEFpxMo~;M001MU00000",
    "Is[xf@&9!^6(01KCRa!aBkc,5oW?;8clbwT00RKN00000*rY=N+AxUyQ_V?:9P0xhu8Vf9.:q6R@vs?Y0006500000(ML##Txb,IxV9mgVA-L/38=pZ%+=%2",
    "003#D00000bclcelYsRY5E~$9%&-X6jN&9*vus**;f@J:0006700000)JI5&+HnXEn-?WNFn.3aedOXNsg0tyA%L!o0000$fB*mh?+.GxaDQI#YzP4Va%sde",
    "PLGPY?ZRT-00MpF00000P:28kf$]snmKxx@0Jx!p2:G4H*F.H];s&QO0004x000004xtbLW]4i6Ln*c:)K4MBZsG)e&Oym/grTH-0000000000:Nx5V3yP3Y",
    "VAoVpi!*2GMQr/IUGK]*3.t4)00000p%4H7xE[qv,M)RX/v2(z,eXQt&8?TwquK:9006+P00000nCcM#oze07,mo%9,o[3_uqFNO+#V@zQH#fv000CA00000",
    "@rkFd4Hv~j!)%#^x$9XNFa;$W82Z++2ctW600000AOHXWJx3j4?NyAflAF5Ojccmes?+c4MmGEy002F100000)*/7?LWA?y*Wk@&J#NO=b.dm9)?~+?*pB]@",
    "02l)7000009bzB/bSytg+Xc=$PF?kKxBCA)%TZQiH/?qA00Dtx00000!PX)Gk:LZhhM=2)rK((xzl2Flld,X%01-b,00000jGzDjDD6OXdtZdGHD4LS*%f&~",
    "[f4/d,6lUg000C600000QypU]4&*#P9jr:lHNP7%*,2Onui%t,[W*Lz0000000000?+DDmcA~:WpL6-PkQoI~uOkXQg-xcT6$FV!00000AOHXW2W:=y;@OrY",
    "phNvIkAu$h8mVM5E);Ge000mU00000bSxP@2?a/DDU8+IdFc(SR8p.uGHX#+0D$ai00000fm#3nI6p_p%9UI;qNB.ctPZ+=iub0Ts,([6002ew00000*dhP[",
    "BSZ9^scIqC[K.^/,[Spf=7$/%!%A+W0000H000009fBYLTz),EmnZK_u~MX0Mlt&wRlrxTZtRZa0000100000?ugF7%U9-3k~X6:j@lTsphGT?8w##@5i%mk",
    "00008AOHXWJ53#e**n#^[G]r/:La.]edU3wrMw$c00Dt700000=z?2&I3k1eApB/raJD[u43A;0PonKN0g;gs0000L00000Q5_LH@O/W/*WM-w26$@HA2(7w",
    "8](lA0f36C00000V9Edh4G+_?Wi7.mj,r$=Qb@$9B]C0oAp9+203a0u000007KnfV&IKO2AnE,;TDvv;+*B67UG8)yR5!YG0000$00000;dY?+$4am$Wd![W",
    ")?tUm4-c@!22g++00IE$000009iu1!;hHFi&+#NRW0Nie]Z+a&0TT=8fWi]X00001$?ZZW4?xL^.h_PA0jP-H6;%QxIKu$bOWdRw03Zq/00000c8Gug-E;=1",
    "B+CB*)-u)saV@Du0Bqs9/Sv:400ssZ000002WW==7ZQ)uGS=5F*K_+8,+c3BCiMIB/EQ*x001C(00000M0SXPTacjrq%Lsf$f?A+erz,:/opUsGOlQb00068",
    "00000)Q4z=eTD#!/hYq5+j_H8Hwi,$,/v2iQsH@t0000WfB*mh]Y,X.RzJY@a]+;jk^VAk0MwcfanDHA2QWMU00004hyVZpkJSfgg@LfLIGNFMsAmSbfQHbf",
    "Sp$cdAR2Dq000002!H;p80]2&vVOGK&ZS,cQw4*$@O_b[&vgZN0000600000M.1dn2+9aMmK[B^0?WA$6T^0Ju5V)K0Ri4M00000dWrx5Z3_25va!)d)z&%(",
    "n+%lo);^P[00IFE00000LD&EQ2z/QvU#!et,zY,Es$F3Td9E3F000aL00000nF0sk$WZs#%/20#2fJpLc?LlNb+HuUH^^hu/)@vW)CC]Em6%3#H%KuNhh.[U",
    ".g~ugINk6G,;@o#qY,Ne:;D5w?h93/s,UZX)E(I1E@9Zljhi7Xe&h!?j76*;V4;f^MrAHDXUdM1fol:2en&d#[rL&([-ZdnF&40mf/BQAGS~D24!;WQ$-sQL",
    "EJ]xqdnvUO;r/hb#9G2P2@L[c:j-&K$EN5s7I9T*:lT=W3SD%LxdDNQ5o,wF6n@7sRfBtwb4u8;%$jRW4&.Rbnitp^.ONbMMXV!!f&2c9Zw,yGDW?-[hh1CX",
    "aRdGVL](*;m/mK67O-)[$M5.v93FCk%9gf@@L9b*lo13y-q=K&aB-RVTEaK(AHV3t=Oys[X,?RFr5![hcsjWt1=zk-L38naYY5,De*dEpJdQLRCWt]p@(3a+",
    "+OMo]81VBD2heLPtRsHr[~HkY4p4A[N&h/_GX$FcTs$rbPE@B*9_W_5u#NkW=A=$oL!3ef!W.]jd4-Z+XWQ:4Wp-pzL$T;#!Z+;.zv#qT%U1]/TI4dg[Nph=",
    "[J8Xh+b8O=L@EUd2-aFu^DzFWjW[?BoT@rCoRc7ney8L$u*wTiFlc_eBYxxs])^Pe6F]-1M[H9BfSrM,flT:/-5#2H!OFvGjr)[x[Y]%-*h2?JQ!0^*-:W68",
    "PqaeLS96YkR@jHlH^][M/)@vW*(=KwST/Jxzw00-1wj.*Qt!B/nzeCx002P100000hzx!JE&^jk8f~Ed4q(_1U%#VMS3[Sd000Bj00000VPV(+08&yHaInKo",
    "m:4O^8~whH0~wl&000005C8xGwc4%9akklP)[.4/NCDtIK!@~=cmRq/1-[Nq$pBo42;8JwUl9O(fCwZDKvo1KmnH:rC.$@4@9X!y*9cS=Dh+agb@D?S!51nK",
    "%&.f9Wr80@fLI~+$w.I0Ah1NR62mbg3^uMUA25I^1z1qH]J2%i(XuQQeUV@Nr[i@?hF$;+]J:;)(zP%ceVK5@$J&;,4t=!Mz-(nK&&,EheIr8w/h@$!h+VOe",
    "]LqEW)3,DreW]TL2iuwu5[Gz:(3Qm,PtA#3eJf)?3tJizG[3POMueUu#EgR2rHKtK&I(,EeaXQ[3q~ClI_J[EbAr^?1)n,CbXoTYr,mPNV~B#$#f(p5&kS7X",
    "@^wA/+;?PFec9oMr]bL$AhdDuL*V=aF!0mkbHi6UjXyp$Y4ih+#,DU_fN_SSK#(mS@~imP&ka5_4qW).?aGF3pB#M%:H)]yNFg45Pr;!nK0HB:bK]T;BiBGZ",
    "cz_8I@sB.^7mk2/go9EfP/n,n?dt^E(2!jKeQ?:82i~C^5ne$OUGWvyaV6vtHP=0^*b[lOlwE-EUHL[WkyY50(lac5mR*r$]sCp#.^JlV7hRckBSQz-h1wWh",
    "-Fw*hT1JKsmD,tJwlsaQU9qLo5vALjkKvkLUSd^p!L]3)#oQcS-v8Mc9bL)QUD4&-.LBL-,Je^mA6;.~2/oWz1:PWCy+VEJUFsFp7!6+[dn+Z1,l0B)T#0&$",
    "iFN3gcj%X3D3@3lKa[1id8-I%NY[SG*M5z5l8tx:k$Gs:c8M2eDHni^7nYHDF)8@pcBxlcDOYTjKZKQdc_pfGsaKelYK4PYrY6fdrd^;dUTS6GdS&M(*3M3T",
    "CtbRAsum4got:/dop=:1dCAv?CqJN@p;Yg)c#0Qt3Kxo=SE8YMilujIrFhC$dP,NK%9nVlmyW4-rm1:Lt#[[Tc;#E#D;gO2v,yi9*PynVsI7Wxsb(xcQiX$7",
    "tY=nlEM7]*URuTFYQ?R(59h32UW(c4D?KbywEfbWPu]DhURufPde!GG)#xo//[CK0Enb;]Dc48p.Dhze,D,#vAYafN9s*DRC,^p?BhOS22owBtTjVF^4FG]X",
    "D.z5-AwGqDC-E!tEE-GKI$2Xxm@VH~RMiUxKTgh-VAEiM-/+[n!UXFXN+:Nps*/.9::y8ipNe@W,FWC-KOzDGoFeK10*6erzts6Tl@bKA9sKrP0lSlq00000",
    "jsO4vfRDnxO0&K#HP8XBycJ&vq(-R#=0y(p0AMj900000=ECvqT=b.A3!(Dje#oB]vtO=8tgxmm3-:.R000003]U@7*kJAO.9ix53l9.gD6Dq~fbv.q1ld-9",
    "00006C-$KegS9b+arU6$r^8]vqJx@oXA=)zNT4CZ000OU00000?efolnG@X3wCd,CkyR_m(Ap!X?X8nV0s:[h00000@Ba3lOG,Tos50Qrf9wjhL[FeesPi[a",
    "*pL,I0000100000kHWo.7%KsQ81^BTP*6[uz&%megI5I9KxfOq00000V_Jkvz$5UlY@MRZ,Agp+0wF.QO#wt:10W^;000I400000L6#r=0F0sO,(b5_[ji!L",
    "8cJ=OVdKZ-2&~O200008Z~y/Rw0aff;H(7N%_vT@TpI=GVeg[j1@T_E0005)00000s7Ay9Nv9a_pJCn%C7e-81)vtit)K?u1Q*M*00004H~-@u0zV4ymsLDQ",
    "3kN(qBT]n&&]340k/74q0047v00000D[EfuljM3:Rmdar/7?yiVO4N/36(twE@C/+00096000009))onjFu?^v02O;/XwqjQ7@~$?:cxe0DuRX000008L.EW",
    "]f0d*VhAC@XRxb;BfSj6g1%hV$R#bu0004j00000kHWT&(#C**Pnk3w=RnnHSWdND:t1*wV0N@^00000*nj]4[5u=K-idpIUMc2Ck=tE2rK1b_Is8G,002M:",
    "00000p-[w35-wI6@mNwaPJyNhwVsUBTs5OQ5F-pt00000Y(M_2Jr7KXv)&%G2re]:5Jtc0W5j0:5qRk8003YK00000(5$0;Siw.aFo$OJYYiQw9[5gufRe=7",
    "7#kW^00000wjcliz(;kU02rVjZx:q:34/J1$+^+iy5Oze03bHn00000Rsp~O.!_,BU$FK4y[.BcrbB_1HgL:=3=Q*J0000E00000(@)(t%Yc~!?*cI:wqD-%",
    "Ho0d4qNN%97##Ch00000*x&#Fjv(^Ze3oB]N!C1&d,(1$n#^~Zh#7W30006200000:A[J;5MK;!&9S..qR@Fn5jxMR#I%T%3.,D%00000U~m8co6vd])SAi=",
    "QaNuXN8!G(8bSSLAo23T0009500000?ytRKP8Q$b^NhJ,!7np?bB*4NmL4GS1?~wI00000s5k%sPs_^Ex8_6_iGx~M[hS4?Nm8!3iyR1^0001i00000dU$JM",
    "Ax+aTmEolS]Cn_+qbkj/A:NM000O;s00000O&kCKit8SQSyC2r89jOY(~*:8FdSWn8iVKZ0001h00000J9ss*9XHw,D:Us;,+BE=H9yX)l3&M/0003x00000",
    "=y&@/K:!i;YoQa#QNj8&@9gx@Ri&ktv&ff,0000A00000dKDmWgub6#**%+P]X,xU*H3zk!)n4K0s[3,00000/EML1C_8c@BSA9].+,&0u.AoXQw;;O1ZRN&",
    "00000C-$KeN9YH(lmt%z-ZC(!5Ek!I3O(Uw=hgqH06zBy00000F~9%,z!CUV4vObCG~DL9-aEBf@3*5V]G~s0000Td00000![l!5JpqHa]HuMB/&6ZUW4q)v",
    "2E#1f025/B000005a0j+G*Ij+1VrF^-_4!D&.Etc3)r3D0dB[!00000H~-@uK0OMA:eH9m].ME-=m.VLz~Azx6+kL-00Dt600000gdidS6%J&2vT~7^dy4]X",
    "U/BK1afOet01LvW000028~?^S3:_3)iUq#mx+^bJ[Y-P9SeNfDV*#/l0002M00000N1-!L/m&+!MF@t8=%so..:f*#XSH[t001JF00000Q]lh:gzypguRAC4",
    "LzUR(D/uDG*MZ@.79mdV000CG00000dKCC=!l68PRnWq:&y.tIm*qcvtI)4h002Yb00000L@[1p!v^@(HPyW3$f4%y@(VLMaYXUW4q$:C0000GKmY&$JzNqQ",
    "PGOWjk[cUy=.P?j7DJE3n0cZb003A%00000pN-;kgaD7iAMq5q!-d5#]9MW0uMi~O2Wdx_002NS00000zX/F]RvaoGpjM(IDtIr9%ihvJ!e68Pz$p8S00000",
    "2LJ#7:&Kx[Mr1P/G6Bj@LVJz5;HubAE,A+g0000h00000/u[o~iziUAQLrT#)#NVkFxj5&MG~J]2nO+:000000B[?RP&j%O($QA$OCv*JSPn/9YDs!keDPbz",
    "00095000009)&.0wO#L,wP81w@C*p6+^d4:oy47w007B-00000)DZvxS~2PX0IbkHrA9R?baH?cFQ&aOqVNZU000OF00000dKCb05Og9OpOd,x#H%;tmc[?z",
    "b.9W=0s-a$00000KpX%7:LMP6*C[PXZl5Ws=3CFrrbL@2I)Nmv0001h00000J!BRUC]s#K3v.;(2.W4iW?aj9UKRYL00GC900000pN-;klc.kEqT7k/fHRg*",
    "s5O$vw/b@Zd9qPN0000$fB*mh]RC;W8/znarHx19lC5DNQq[QlUw7:%19s~:00000hyVZp-p-HCtuNyQd~dTfDNx+@A3LtYE1rst0004p000006!:re3!sF0",
    "Lf%[,eLoF6d-2lgadBCc0J(Om00002L-wH)[1PP*+w=:SJf1OIx5wR_kc5K^uC6C600scj000003VJvI%~%#aVt8yW*MG3M#&?[bPl[I6fjpyC00001A?,pY",
    "BlID#P(mbNGXe9F7v=G,;9f,X8v&0/7y#:700000A^L.&!UwHGJ^2*wTq6wgMVHCa=s!OMV+k7C0000z00000/u?SKDvr8Q^KPg?NJZGdFmV&[KMNw&3/iJq",
    "00000p%4H7fFt(79@T+q9CAnmv([$=6$#4dRy;~&00.a)00000DcIlu#yBAKYyD)-0EP15?e/)KxST@&1OA-z00000H~-@uxIGGVi/90*#RYO0WCjbq.I%,2",
    "g~vN40005T00000+%@Tr76/r2LAg%a;#0J,DBT2NSYp6K0OI.s000018~?^SvmS*xOrIiBjC+uj:,Ccy6[!+t5(YhY006+f00000AlnfD(fASS.*Q0m$sobd",
    "iJfm/Z.a5y2,@j#00008Z~y/R;0OXFI8TiYlG9nQ!M-1x3:09!!]T+@000BE00000g*qGnP6kFE=f~FHURk%Mi/g;hTcreRzyO,=00000M*si,*9W0a4q)ZD",
    "8nJ0eei!i#=(6RZxby9m0000B00000/u;rv2qhJPb+Q~~!b]3qp-OQ[a8J_=2nUKN00000(GUOtfF7caRN)wM+.0EK[V*J0s70ZEQo=dS002Nh00000p,zVY",
    "[P9*eD]Bkp4UsC,4hPrC(I.KgFcYwk00000p_+tDs6psc:+HBN8#h.rncUL[o%@J8FR)qI000OB00000*J1GxZk5+#7d6%v0b~^::&$m%wIcIA2ozG.00000",
    "$lw3~d^31-&T+vZ5^D2QS(2t&U--pq!:,5T0006500000JqmI,:kpv1,2Gg(W9!idXMhNnXWu;!0D%fb00000Kq3GD8kBnQDhUs0Pv1y@robL/+nVaq*N-gi",
    "00002000009fdd;@kk?9a5$i,=B#EYDXl?C!p$h)006+z00000VNM4CHKT(E$o=V);P8Eh0T[uFqQv6f05C8]00000ArU^Tv/%#9NF;21Qeb.aaGnMB%e#/:",
    "0mg,E000018UO$QM]h(S57cxQ!h5_!#HD:+m/lFxg]L$k001yD00000@*0R.!4r=Xtx@*C7rP^+JY#-8yaS1w2Y[v(00008Z~y/REOr#++hT~AAg1JBl3OGH",
    "0XM(j47PVg0000100000nm9tVnWQXs[4vTu]w;~ILVsCML(?vQ0Rj~R00000IvfB1TMQkAl;xD*SbRb1NaGP^rI@6pfHIZY00000hX4QoNJpVgSTP)8EUies",
    "NLi]69~O)!5^BR$001yA00000/u;5f4D#V&lO14Lj+*~HbsO4+F[.K=1P,U500000-BWu]oJ4vQ6avryY4RBcb1QN2x9H.)TpSAU00063000009)&m=u]S~)",
    "E,Q7:t;+QD!+P/mIc=Pl0Km~400000P6q%0y~szQ+oiFx2jM0SqL!:Q^0TC-KAbZA0000WKmY&$kJpIA,5LUbmIz4bibMF=u[6_H@1oFLAW]ON00000h/2e9",
    "4j!,(t^g6a?2f4S+e#,MP]m-tC#CPx004kf00000p,smCE:OuwFJbUjTE#AH,j~cSS*$fZ01=?@00000alilo$KmKx%$kpw;_4$wx;c6%k$kFXPQ7dY000O9",
    "00000dKBDn4hOJ/lIzM?;Q?ROkqt6!-8Id30RzRE00000Hyi)_$:$!05Jaygkzx*ISz+APMEQ0p7T7I50002M00000+IZs-E(##QKgm&JLoJLFl&&cRt[K-~",
    "00am000000i3U&rpw^yrE;l@BHM$PWOx]su,0vZ*UXEnK0000WfB*mh9.mY$?0zZBGV_d(oUI-MtbyW31%DaX0D%2Y00000P6q%0Kp/-qWhry-Q,pZ];svj7",
    ",Q+c~Ff:Ug00000zyJUMLFiL~TF#g*[iawrE))t09SMv?jx*U801O0)000006yR@Gne#+;q]S/=.!K9pWzn4CZ.u7R0*xzn000008~?^ST?=xvJ@/^&BX:Y?",
    "*SmlDZS]YkqFvK@0000o00000pyUw%guubt%z&XhZSmUc7wAuyc7-pm2m/+y00000Mo.6%E]^D:#x2:^bYax!C40;X8xiHASEOBx002O500000v/WGbW2z([",
    "NNSyv7#OCUOC;Uh4ETv;z.ho~000002LJ#7@D7*k.#wbYe$1664B*XNoYo!%O]0[c0000Y00000/u;5f]U=$*hrx]%Ni~p%aG~IzkRXwG2ni_%00000Q4jzC",
    "S]^kjpJn2h*&J%594-@z0[xnjGHlTl0002n00000p,smC3Q.^dOkD_TN1BCu#tCydTgEy?5H9oL00000gg?iQh7Q(/O=3EoyGYS+;g(Wuc,)$e5Ekd$0001B",
    "fB*mhdelrJU~gD3oYuqWl)Q+4-Y;Jg+u[980s:7]00000m@z?oun7IIh;b9mlmAv8h@~-uDLEg.BFv?g00siE00000(J+Vrw(zmrGqY+HLIO=KoG7h@kmwFL",
    "1O][U00000/x@i4bOe4B%rIxz)SH?hOR#u3dcmHgeJR~V0097e00000W0*t$R#r!,SQObtr+Sj042keq;1Pl&K3=OG00000KmY&$c9J/S2zZn*!u7~+dzl53",
    "9tW0x/mi/800IKk00000j$xDlUSl4n0j]s^Hn;-SW.$s&owRJ2ST;%W0002M00000:Tu/_.!2S):X;zmCEwvHd76HtgoCoH00~9p00000VGsZS0UxK1K!XS?",
    "nwqipI52NAGgMM;3?1Xl007M=00000.[Dn=(81b_fEGGut%h1SsZi-Aj6uSN0V@c/00004Pyhe[cBVOodzt(&P^mGdJcoXcG0bXmS7Vr&00RJ_00000-&GG!",
    "uK/Ug8l7jG(.nWpVjG.*#.@i)7%gIW0000O,~a#sQ0yt#LG^_IGDXvTaTUOpqzQ,.XVrA~0006500000JqmU:]q0mzq1nZy+6Y65ax(U%%MT$50D*/x00000",
    "osIwi9Hoy!3AOw]ouap_JV2)w/%38Y0CdzI00000fB*mhqtK?gzwlzGT6kSXZURg?APSvlp/O@,00.oK00000DcIluj$laixiy@oMT-1G81+p7LbB-.06Khq",
    "00002hyVZpf$M/l9=huk[AD;QFSVir0L%]C+J81H000kw00000B7qP9PHUsrQls*~mYu?R/Mp28wTex-0kZ#p00008,~a#saP%qIgrb6=VhpjTxUZ0mLt^@^",
    "NTN&T000Cm000003U)XE)C#?mKg&@;NNX9+JVtVU9@w2LfWqM,00000jsO4vhYv!XM2N@F)dZYnQ.]1#906j-qv.Iq0001d00000=TX&d4&wkLSt7pkqC$sr",
    "?W2nInoodQ0[AQ+0000OAOHXWJ5(J4+1pYW+[Az@Ea0i8)ZLadYGZz!0096Z00000p,9RAO9ip(VvUc&59s/cUuEAQ+I,!v0xFe#00004Z~y/R9C]S//w05o",
    "4U.ymghd/V,46H6?3SAJ009E.00000g*@YqLjztO(FJQGgFYw;-Dh;^KnL[JK!2=)00000M*si,RY##u1QT]y[Q#N+c(gcI]-bS(yYeEp0000A00000o-pN8",
    "xnMAMI9IK(J?HlC(eldyjG^s[0RkPl00000k(2,c0UxN2hWkzk7eQK?8lGU[#P&T4J1ZT=0DwUs00000Plo?i5Q:MP%Dj+kXC61X8L*kf2d(]+BjBqc00000",
    "zyJUMQRq^Q5tCnvNOL;A&qgMkIIO]C=85j201N;m000006!:reCY.bgk1eXx&uk50e#BOtsl-O+0R.,$000028~?^S0Um[u:Kt;xXG0f(LE3pd!Eb1bb4$=%",
    "002O-00000p,+bZNjnIKFD)7g9IjTNHwZ?e?eq/-Fekf%00000-lKa=8!@lp-YhU!W^;eRbTCl/fD@cH35$[*000aG00000wSut@r_%+[iLM?1]3*sGft~?]",
    "kP)%g0015c000006?Nh!qX8ej/tbf#5[-lLC.qX05SN4qfCwCN006*H00000p,-yE;hgP*8XoLu9Y?X7+F.0]eTSKyFeI4/00000=xTB8VUg%l.N?R412OC(",
    "uNSOG(uC&62@N)$000aR00000dKCO]YwGa8rq]nOjfpW9UR!z+iaG5m0^5[B00000KO6u6f(#vnK&#;PR3wVI+(H8wzWQK:z/x0M00000WdHyG2Wg^MztZ9Z",
    "g9Yq0fZ)v8W~Tq$DvoLQ001Bb00000/u[2)3YrU])j(/zyQWLB5amNff_fc;2oKY,00000]BQsOhy-EV5v1[9VRizu.0N5[W$-$LCq8!B00RON00000=UTPx",
    "[ygQLNtYTov-L4B7hB;GTA]Cu0s&1_00000gD3z1Qawo:yG4XPOdQZrQfUT$(f]?[B./u3004kX00000q1Yk,lZQjpE64hljARK-=EN,aNKi=Q0QfSq0000G",
    "AOHXWKT92gJVrnQDLAfTf6SVLCTyMV,H4*Kf%IXg00001A?,pY.J7?_)E(FDx,2wmh5:KC4-7EpK;2.4000N.000009fBYL@TD]Bu@H=a%^f^Y&B8Rrj~]a)",
    "$sIa!0001i00000)bZFN134Q*/;1so,yz_mBE7UW;GH@a2mn*N00000f*/3=7CTWLC@-mzi(C6YIfB_zRi/(g64gE:0004j00000kHVi0J4k?5dKo~6LYB+P",
    "-N$66V;rD4U^#:]00000h/2e93:~!/S4(z@hNylw5ZSQt$cbR:&NXiz00000000002VqZ#5DQ[h!;]9!Xc$40OaZK4kxzS80000r00000d=UJ3GO!ps]B*)/",
    "fz3,P]sB^z.Tzhj0e~:t00000pN-;k:III%$Khb8oj~VRd;K2xyV@W0AS].n00000.A4AF;E_!Kr24%k)k3tIt;_O)fs0MjDrl2-000mO00000PaUElrXm7A",
    "fO.z_4nV(5l$+GiZV8Q*fYH:!0004j00000)dAWfv0^bldJOL*Mv@Lo*]1f+Fr/##5D=#i00000q96bO0zXk5QF.!!8[7mgeE/)se^0:r#W=*R0D(TF00000",
    "+9Ch^h9lJ:Zd#lpq(]4-zEE?fxSVY*%M8bF0000B00000QyroppaY0K;Y]G[OczKkqF$#Cc$U#yfyhVC00001A?,pYL)AgreiW8@UIDt*.*t=m;6szn,pwi3",
    "00-[S00000AEF/t5E45@KJ:Lk%H:@3OP&PnhqnU0f$b%b000014gdfE1dhO-89A0T07ff;H=kBw6@LxMZxLHC0001B000004.g1r60:IE1d,tHy$:,U/8!3o",
    "gDkN.))BvR@5Vg91AxI8P!DtH8YIFwNaabDxgcI~%nBRmi&#ee![J-7LHyom$;X@BGzD]H,HJTq!04FW@b4udVl81C7:]4]9,Oyzl~sReQ[M~nzH7!$16nX!",
    "Z[?:s(TKH#nv?^%a)HH;W^/@7e^3z@y,^vY7Oi*w5x-VS^3)I#2GPj%lA!~hX/%GldYXW+GYe^)4[mdzSVsNK*Zmla5e_z/nw4%_j.]7071ZA%&;cqrAT%Ag",
    "Enyq;4[1^R8:;oa6nUe:m&#/aY(a-LI(Bx=+~DNfh@!=oL@L4ef^KExaEavv@a$$E#H5c==f6Owzj6b$Mk3Y[.3RQQ./k4KzyywXsH2mb2)BFY@*iXLM*YkU",
    "]TPc@t-NIFiES:LRri!&+GGlndcaOEIo%!$VH=[@U,V)vwaFci)V=G~X.10t%KpzIO#;ZlfY7+3wS-fnJ%7/N&U~.X:#a)N6GmTejnupJoWY+;a]@RFBGwVV",
    "(DnaDy8~tMlR)!o4NbP-XR-6@ie+Al]m2W37:ig&r$g8M*3*.^-q[7_4#k^;4AB0K(wBS%8_~3V?kOYx$E6QnHPnbL6sqSFMHzU/J&D=9xGg6,gm2uyf6.7w",
    "lF(2+yqKQ_*@7H69EI)b2~,MY1D6x8))BvQ]r?THHZuSSC,imeUKP!sP[+_[s0]aY2ThWJ00000umAu68JRHSFUsa~/wbV7cZv=PIpeVQ000%300000JC48r",
    "MXcWm3b9DE,F76agcd8o2%?E@0001BfB*mhq.+s3pR40(lYqBak?p!g=el]s;L$Dd.lq83-C:EAeGUiSP6?K73BKT*s?FVW-F;Yec#a92czkK#ao~6FcTaYF",
    ";k95KCu,n!YTpq)mIrM5M]f7zZukWjV0O+2cCUh276)kH2WI$2X.(MFV3u!&mXC-SRtaX]326AIWa5=;Z-+k^$qItigP~tap=7hxSJJXt;gwJ%UX5gRT/odp",
    "B%;k=Vv%^4UiL]BC8Rz@W^ex2UiOJs-C0Rims:e8Y;*ecW8!u%Pm-1~a%19lCO=RMoqB6$W@C^*c297jwt^D?@exi&sXixYYWeGEl9isPK4)z8[Ku):EItQp",
    "YWK;Jr!79mlGFC7tv[CIZ1:9P/w6/3+Tn!w?8tka!hQ./dW8CbNK@W9oeK6/3.iZ/y@J&H=K.+2yRrros9[v(3HhtTHK*hQFrM]Y9Rt(c03"
  ]⟩
attribute [irreducible] payload

def readPrice : CompactStream.Reader Price := fun p => do
  let (a,p) ← CompactStream.readNat p
  let (b,p) ← CompactStream.readNat p
  let (w,p) ← CompactStream.readNat p
  let (c,p) ← CompactStream.readNat p
  return (⟨a,b,w,c⟩,p)
def readChoice : CompactStream.Reader (Central.Classification.SeventeenCentral.SourceRods.Word × List Nat) := fun p => do
  let (word,p) ← CompactStream.readMany CompactStream.readInt 11 p
  let (paths,p) ← CompactStream.readList CompactStream.readNat p
  return ((⟨470,false,0,word.toArray⟩,paths),p)

structure Packet where
  c : PriceRow
  words : List (Central.Classification.SeventeenCentral.SourceRods.Word × List Nat)
  deriving Inhabited

def readPacket : CompactStream.Reader Packet := fun p => do
  let (prices,p) ← CompactStream.readList readPrice p
  let (den,p) ← CompactStream.readNat p
  let (owner,p) ← CompactStream.readNat p
  let (ds,p) ← CompactStream.readMany CompactStream.readInt 17 p
  let (a,p) ← CompactStream.readNat p
  let (b,p) ← CompactStream.readNat p
  let (c,p) ← CompactStream.readNat p
  let (ws,p) ← CompactStream.readMany readChoice 2 p
  return (⟨⟨⟨prices,den,owner,ds,true⟩,a,b,c⟩,ws⟩,p)

def bank := (CompactStream.parse payload (CompactStream.readMany readPacket 2)).getD []
attribute [irreducible] bank

private theorem bank_ok : (decide (bank.length=2) && bank.all (fun c=>valid c.c &&
    decide (c.words.length=2) && c.words.all (fun w=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.routes c.c.form (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges w.1) w.2)))=true := by native_decide

theorem checked : bank.length=2 ∧ ∀ c∈bank, valid c.c=true ∧ c.words.length=2 ∧
    ∀ w∈c.words, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.routes c.c.form (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges w.1) w.2=true := by
  obtain ⟨size,all⟩:=Bool.and_eq_true_iff.mp bank_ok
  refine ⟨of_decide_eq_true size,?_⟩
  intro c hc
  obtain ⟨both,words⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all c hc)
  obtain ⟨ok,num⟩:=Bool.and_eq_true_iff.mp both
  exact ⟨ok,of_decide_eq_true num,List.all_eq_true.mp words⟩

theorem unmatched {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim} {D : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A)
    (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    ∀ c∈bank, ∀ w∈c.words, s≠w.1 := by
  intro c hc w hw eq
  have val := checked.2 c hc
  apply exclude P L cap c.c val.1 w.2
  rw [eq]
  exact val.2.2 w hw
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired
