module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block015
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨6495, r"4FOX@2k0]2)~J9Alz.1hfCJp;0lwad;zPH*&9cA&n&p5yuY[bi*TR5b/GmYxlIVaP2Lk]mARQVBL@.U.1!GrrrKJKwSq0N5cGg1PkTd[UKrH^P41+)bmP(KSAYDkP#/[7*%2gx4n)Zl7t&%lhE#o%F1OKT~6(f_5?Z&F$U-:XrUFcr;x%?tBZna3OYLU0TZrL)WCQWLP%ONfsC2,G3VT/G5l!]jF2GRgo5CnJur%C[8&1C%!IRFdYcQum/REQs8YbWUX#sZk[0PX,0]B.?yyzXl!x/NP,8mQs[0Jxs/NI@_jZ6m1=4Q4Itw%-LuH.FQ_0]IeBeXks1I^=o#!UFgJ07f7nN5~3rN#wWyn#ukh9e?)89nEC@Vn~3ejDY^L!Q?lN09-iNtuicdU-tc9j9CaP1==2t5GLA8FUSNBJOCDOZN7/x,$a,f:4S8kJ5GJUkQbS:euZdPpJ/vh(C#M+;4DF*yCjq$+r]^&!bAcAClerGg9alYvh$GvIN3lci,4#w/N9#%-z/aHPzgMgBsL5t.xgAY3#bq]2XDsdJcEuF1D/aGln[2_9u+bErNJ6!@?P3!2HzxZHeE0$hZVpK.FJE(5ov/314hm&Q85ru:k5*X3fS8zp/bNtuHm[iMMt3Sa7kP3]k#MgTl,P]].6Yf1_aWNE!:D?+j]$kQh%F]h&h=5](mD&:aobFEAlcjqSBj6Zzh/Ld&9QcoRb%.&;*ax)XjyyE7Z_2:P!nPT07A#ODKR4IN(fF7HyE.+UbUC]+@MFRyU,R#E1X;1-BV.$?8KC7;0BkJS0zGR6Ur5Y59[a*71UOM*xOw*h@SUg/z.AI0^;)96ex0IwL7a[A,5E&&fV0mYO*HJ/s,YGYeIjzfuY)xR@D=ZS*+6fKO4.2~)MgIOk!e@RCUo2l=L6.=I1Av%fT_-IN+8mac6QKnx+V*#+-SEHrjpU,d%d=nh$6C4W!UT+]$1;?v(JzZrDY2*_y~*4GOquT$TVU&5ys[rG6a&Z![8a4f%yY(y#&ANBTtE*R5U4Zg%kWUCRt;)P2&[*G?lz=(i^O*UW/BcAn[2Q8drE*V,=k05,~Zn~g5#B[)1=YtGJOA$n5YK+HmY4cz/2,Zd2Z^0ERb[I9fQj6%d#/![L@$ptJN0H_ru/[F~?QT7&I&ZytCDrM]A4a+C49&@S4Lt/SENROkAJfy[9(L!kh65Rrr@p.IYwsGi?knD,#bO!kY61_nDU,YjRO+2QBKpNHZ(IQg&p9Z:iFA7efXj_ofIwpZ7=SWiw*B+q6(RC5DGfv+.iEG!hYM]#[B4C_!.^LE:A8TYRvVb_-&W!7u_.:voRh;dD6nmV$@X9d$UoLb3!TCOJ*[7#ulwT#vdzw/]Bkb/*8uI_5#o9OaDydEl*Ot;unPuS-_#1m?EgI80Q];)A!2&~C6VK:U?o3WucI;_jlzYP01r%#86dC#v65L0l/U8TOD^Wdden:QFFC=GRFld[rp#-rbKJ8D.*^-2!zoC=.@(%h*Hi?@jFg6LFww&_%OYQZlu*q_k8n9U-2:!qgjeCo7h3-t60i%Xv10)vFFI7B@xdYv;MqxpuI%uSaegqk8Etk;:f//*0EiFAkTRg@t4QpB/00VC#k:+en-RoGVLL)8PM*gbk.?8@F4O)oJji@#27;.WYd_i;C_$2.]Z~Xr.l[9e;+#A4t^j2u,5EiPz!:jF;zs8mX~d(35[F~DVlFYUE1#NiGX7U-5O~Nvrx)sgxtsl7WJ0=fvTs]MMx8(lBALWtkaaPJEVZXLA_MJA-:$vHiI8rXqPTvE[yz%h1&cRjaO!GAMlIgr=07eAVS*(w*vpP7B1l*U1#e4P.DftAHlbuV1o=e1TR-o[e_Mr20$g+g(]_qLcG?CmA9ZOu&~Tedfj_=CLJJsc?9K&VETOM7Uk3pQ6mqbWkAlGfwVNBG*AC-@NedUVy(_wUT+fDa:;]Cu4H+)3TFSKk5Ws1-]e5QO$^HL]zywU,34s9uEoBB)IEB^YYA6B/,U=!M0Geb[om7_CmpoVYdCOgTIE,.x0,cswTL8vkPLiaCkh+lok:sEie-E~q2mcXi%S0)_&SIjj[^nYJ0x(x5+CwLVM.dXP!MTh8:r])#sTR/z#ktQGM/bym0~;,,m~Nul?/RZR5-j#Y]iS;j&@.+WBJC&Fk7Fl.UCm@ujHR$=ItHX?^BiM0rA@tV3Sa.=M?kw)&gQaz2*w_;AwiUhwlNmWQY8mtMaB4sMN(2Oz(*2F9l[;mK)s(3KnTnd4RC.g.RDpun!(hHl#98nF=Rn[AYYsg1atr[F7a[Jk6MAysJo.GHI!%rE9TmF/Cn(eXg4]lHl/Je0CSY,EHw[Pi=hY6==T+1Fp&]vTm2vygZVFW,oH[+fY5QWDj_8Ukb%K0HiZ$GP@%#[,K,/C*Kz2O])lqWG$50RTHxlK)L.b~9BO;=FGowjBTR[IBUc4r6Cel.z*r&(nI++md.,B44SXakhYA8]g1o@kLyDT&3O$Hu=Ng~xhWQ:Ga?e6[&=3P!Ts$M:)[#2UYP+t7jnd8X%TV/wW#zzy.xip?S.B&r![;^a/!gd6fHfIK,9$Ka/Zpht8irQ^yJ?D53n5@ge6(k*VC;O?1k/*00u3f3+H$bD#4VM1^NlprCIIX,[GA?6t&&?%3(Gld:OKKSTu$SsW2wL=/Fov7Bt7f-ptE1UfS][+*C!kh;2n;A1l5%tV&~#dGiWdp?trzSzq4S!(_Hm7t!?/3y)e4=]k@7noQ1#tkn9Ltn,#s-;?C=$&s0whnPHcy^NXr;5paQX7bl.(1ncbRC1GQ(x0*c@V]eLaYa/iwQULiFydeq.OzXWh:Ah;lao0x~0$d[RHj7tIE:X-0M2rB-ltv_yg30T%028jsazMkBtb5%fq!0QcKd:bR:L0_T&Pe(PKnMUu4b.KXx]w!leIl9=uvtfS000sY(;/K/g-#F=pzJzq@yR+&QfumTGNb7C3yX.m?-fMFbY+(9:_ADK.[*l1pS?Cf7;A(_LxPT!V=/OOvxaOxb-k,J-)9muBRkN#emfIzFxj_M8KHjE1MY&/J@/GzDbammitUNu*+ywsF*NW&U9aas(K&/*AZYe=#n,3P$%wH*L;C.S$p9lq.6iW(#L0GvJumZe9x18%nG!]2AOGiEc~b+8n88~P)N*Wm7^pYxzkLr,B1%JR!jW#aTtJ3^zX&;~Y44MhIUbz%-rx0/E42Y?fB(VC7S9gIR4tK.l=Y3/)W#r$6SH*c$*epCYBU#jmRDb~k%TwE%jC2I0f?ZGfTiw%Re?v$J:qqj&nT]fJODHr;,ql.5CKT-k:_PVKO]=qWllWh:843B?SuG9X)sB1*T&l@D$yL&4:;vx)=&IuI(M~P5!T4+I+QaMOr8jZIZb!G4[tQHkeClg9[wR=aKa[1L7pgl?:*bw.-*BBI/:&0y8F?01/A@]5kYm.Od2(*R4HKeDF46T%oOZRWP5-3Cz(2lB%[I6Tqw^qF$X3M4xCX?uEw(@n1ER4dr&=QB;/rQe;Y,q3Z+D6X4:;l]z4_zLMcc89j;Ggd7)]M:XSP7nssqY+Ts.a)Iv;W%.;i:*VLS#WpJ1$b&Qv;h6U!M!W=eA8qy!Om=PNSm1%T)P4=c*p&X=KAQce,4Z+3_GbsV[V%W9S.eqkhYaNY:yX^[b1UK03*^~;#QutaOR5?q2%y@LV*uG4*-T1^X1aoX1y7%LOgyNzWH.:@C])!bTgte6M@K_lUiX^1gS~cM@r2+IL#;Lt[lv#wL#zdd4b-_Po?hla8?SN20%Q.)/$W~f*r5Kw^LI4~YAQh1TjX@2eGpPac-=CA+WS(_0:z$2;J8gRagtyr4*^[T!Qh3?()VTxj%y/y.Sia0QVHL[;1as?iy7yxN3FV=eiKud-?Y7=c:BpC;,o4C0DHv*i%LI$mpvGFkoEuUKAVxK4eu_L.G=UbH4?wz^dAu?My%/ns+,2:R9Pb!65=WSEj(=N1GdGq3ra%I1p]K*Vaz*FInO.V%)I1?JWR?blj@76-i*AgUR#L[M4pqdIN%L9mbC&mqjT5=3W2q.WM.dHr6t3dWTWz3.KZTK%co:]RnG4/Rco1]xE3OX-4J)t/@1i;Wa9!,$000Q~A%aT)Y%m94F,bTiygT/OcFIRr4%:pZumAuEH1Qf8HdcMA.x[8bm4ZQ~RS@UkGKut;06ruOfiuyY(GLa:6t)E+$9lMv?u;0J7$=27Pm@-.lBLCz(nnsAbOu0FL?S-@t#=HIwSCssYT?sG)E9]dumAuGFa.-pBz;u.!Y&L3,cg#7FqN2Z3r]c%Lj=!?$B#O]$-~@!]tsxp21o11j89?QfHl:sEa,Yy%+^AIYNUW-v&i4,km~=J;MFx;M]1e=E.dUHiQRzUU#UsDfqvIi4ArNt.iX@M-4HTl81!cY-#Xzq,=_^,EkBSZ=Cbd7KL&GKe=jMfE!2Bifj#S)z*4]gBciivWL#ci85#%LpMQojW-b,&;3+Ln7@m3k!JuAAh2X5q0Sw1VKB7s%KZc]=Ml!w#1AB1H9a2X[eG&r7x36=RbhT#^V=)_N*1lV*ig_.H54-M82V-wkf$Yl~:J;]2;1AGdbHkTW-Qec&m,jb7-lpZ#SX^#=@R!I^NV@R9AMKywPykwUIa41:Agq#HuvGd%c$y1,fqqi($]Hn!?L$J=)LZfu=^XzA$+;]M(a3VRBrW(m84G;/wW7n*I6~ix/c=1!-^%u?*f~I8:]HoqI%xur3I@+ug-BmTeU-]7-3)Pb-+c*FSMG)jseqsXGKmjECl[DRhJZrOc96WGDtZcIcgqR=mVq!;5]liT90^lI3:U:WpaQGe9!-=-)D%.[#.;c,1T2s,+l*WGq*BrX=BluNh17roM.s,-I&?o/0Y$(n:8]l2Ma~2x)@_8U7j1qW(HFcqIjYaj2?3%g02hhx3Defvs*DA*0dX]X[[?gG:WxUMISQ_7v@aomU94gdMx.f(MjvO+Uxux+xoIt1F.dc7%P.AtiI2PhqyP)FoPYsw.x)D4I*_mYD/Jo^L,:NWxhca;vhe],39#e.3-:&im/xjy1ZM)*Z~%]_1Ui$+UUxN/$?tt83uZf,01m?ELslG8l$4X+5-y/Zb~hBW79SV=fCA)(At=9xd&p^WQY,=c-Q_^w0(XE8kEjG]B1xbCte;Tf(-Z8:NV_TJWd1Qp1Z6$VH9?#frAa-H/CXedcz[3$fTPeBFz.vZ=9sJ&3@tAx7Df%v(Cq,u]1hTO*3KXy3gLw=::6~P(n*3Iv.JjOBI]-QI68][V1692BcZ&nf[EatH2:aWLILIe-#[IefHn]~93W7%vxi3JG]C?caN;m^!$6?WF-QtG+O;aYE40zN4*mJ*pgIBO1BMb=0tgcz&vFlj9M(@P;[7I#2!Zc+p8&$g2jLizmhxEYR&oj.m)._80OZ.(Q89Aj[v?]_$muS-XU5Tgj$CldrrXOAgayfvPZ.=1,&5SpI(K$Kz]Z9,F3,s=Jam9M1aII3Qg$=.uaw32?B8-&cQ?9=0OKbH@72DSAO~qZCz1-$Jq3T25~Cg-fCMoAv:&Ek2I9Iai?%%LOn.qC%290e*h/9Z3LuPF*sD%m?-z2-8#sgF;ohq~LNk2HKP9)F=uINCJbf5@b_O;^f[EwunX7/aLH9rk=f&JsSe%8ozmyG@mTG44PiCw+.hc++dZN=((R2U(obB!)W0Bf:4#5d^SZBt[jqt$eFf8ZD8UAr2=c6IYC*)ftmaXbbYQvZwi!*_sMH9gXl1te9FayNjxpV_O@8axVerQv67E15)qox%0l*lm-Zl]s!Z]fF4(F+hPg?o#!F5/5/UK#l5/5c;t43VQ?HvJN)VHW=(6Q:t69+S+G=??M2qpfH6yBu0#iDjZ[Gq0SB[&P*$B%dYSGk:5,Z_W@M^Np.Afs~k#N;gJ3:3QS8LH6Y1JFeCRK_MuD1Iu-=fk/ly&%4Iftigty9L^y3@OLQiG)aOcebEOOz]hc=xj.U@q,&Ktl$3NvXjNOBNkrgWLCf.CM=4[RKEc6*jrw*wv[p)#TsUBYR*4wEpe,exjUVK5FkmPbcq]T5I2Y%T1;8;G0+x9xy~;Y0gu:fCl=CD1g8RPR.QaxqwJs1,UQVW22c-X-$bbLfPr%Pkx7%.S(u&SE+?O_$HBE3k8Z2[lbYLf^nIC~oyJSTUu.a/8vfOB[n5w.pu^S1qz55TaWP7=5Jpe4K,uf]L*sbK~!54!0CayQuO%R7Hlr,yi*H)K/3?1g/s3F2&o[%QHvIU?FF1~aOjbcC1f)3WF)*;.q9*BkFl(T+/dr0uu,gHHU9IEC4;PCtb1d8WzHnd-Wm(2E9fUMXt/;PlQ=+?s/0S9eoST+@S&YMn8zo7+u:[f?Drp=$p;hadb6coojO_j*tV_@rIbSVehSNVH*Whx$Q5Bu.%cyB&c##E$E=V5(LmZzI99JUj6NB#e-0BAxf:/JF3kw8?Vk5G_YZ6j8HbE^*^QoK6h-[WuMr/~qyxZp-4vI4,[Q*H:G)!#ec]#F[#0%_z[6vvBI[d!z0kpdwftLZ&+-i;NFCPKW/XpGPe$gfz:7#DY;,[ZlIICK*Xn%!e74of.[HntSn#K~rvj74tMvS6YGf%#p:tqP~uK=f!EPz@v;tBXe&*AXd+W^79U=ce_8!Y*9u2!w3^DiM^Qj8~r*EDYcRWOw@y=-W&eNWN7T,(2robW=Cs0207vj3.-pj?iRgz3ddF#Dm$f8$7C:1[z-&3v;R58_qggX#]lx$Gbi_#ygX]dL)3#MA9)v&_ZoY@ezvwBRy0))0CrGo)l,;vN8UDpbW_cS5O6cN-.%4H61200SwR-I07LRbOL%L9F/zsK&ijnYK(B)b!9N5(4K84FU%qkcCt;ENR%H.cwlYPPIjD??s?Wf4h4H/*elioITa&+6*/D6*Z[#yCkTcW@^-cc0kIml!6kqI?)(-_d;00J:!59Bxn0,Sf8Z#000004fsKyXSY%fnTi~dAb4/@sLG]J;th6;4Gaw)e/*=seZ*KizMy,Owo?h-9=3#K,gw6F7X&(Oe*NI9B?f1AM[o58Be)km1]UjE*S;E6Nd?BKY]WupZ00gX@q6t@4=RzTV9;=Hx-QRbwt#*KW$yT:p(5V^6)gy^aOQ/_z=lTJ75r[qWlRR2RJIrJ6v/mcAm[.&.er;=?[Gq)PfB-Er$Z^+?Lx%/:0%GDy4t-npK9$LZwxetz!!l/hE%Z&MOK_6v2prAqd~_nAFf-!EMX$ug/y*Y+AG4Wfd(8Do!D.d;4Ia4PU.4LK=z(&!@OIK([D(H.[)(DE,BzIWI_9~BQ]R,g?W*7OJ!7,(vbZ^yz_v8m@ueG$sDk#4FsIyxO#W7.Jr%2lS~i;~/)Ivi3QzqS,=E])RnsNv8(*hiXFwbwrk6ScZ7n3br%pNo?(MICKUdf#i7Vhf5JBvim9faz1jp/FAZ7s6!Une(-ZiccyW4OjViqiyRN]9cV*qR,gz7]FT~t=E=rG((1-!1_(Cyodh4vO5)gl8u]b#vtlTIKZ2^SDh*yi0T;METXNdV^zp@GdxU:!?Y0v2HDoSfE=cN6905Kv[~6x;txr))S?h-*.5031V+XbW~wZOAIwo4?1mkhhS56KtG[kuM8dvOsBaGz.?DKRCe2hi@a@.)mm:U$D($r8OwPv.1H*b^PbdCvRu~&-X1@8vwZ;a@yi2T3HSOdzu=&BH~7*zyul!@-QiV66nHbZLKs%Aj48AG%So77Z3:GhHOZUSOjAzlR!c=$y*!*06ROHH6krI)80c/iB/#HL~YKL!w[WUE5[(UQY3Js1!?6~B+]^wRy#.I6686@xhE_;RB~[G3_R2x4a[3%uq=!(3kQrlYopmnp$O6!K-@vail1*&8fYu=f%s5+gCo8^fWijIU++[U2tB6Z7p39?0EA(!01#m?D$LO;i3Y)ep9GFctk58EH02/Y5R.2#bdlwd0*P7(1PvW1BX3#nItcHILXQOMx#TP~CB&eX[1m22iHHK;VE-hEo13Q03Ms_OmDYF~(Uu0wqk?L5jcFiIt06t]au8StykKEM41V)y%i)vg3VT.T[RX6q#)S]=ApnP@$T6ILHi0~NIbh@v.dwc?s-DGTMYE7#4TZ_v:qZ~LBh^S2f:_fZabv+E=P?o8UNX1.C:L!=^L69bBL*Ztn6Lz(s!PcqM=lqWV175$n]Pt~1tKfgHqe6%3aUaoC?@4tpQT7i$XN3tUGf$EV7bveLRU;2#Hd(.Jwyvr1,)EfABMuBBM1A6E30(;sz9Q&gqoX$Ix*r=N6eLvyT#u*!SQi0gD*xrs(n~fjC0~Q&8pj?^Dw[Kqp~0P(:icb9mO?NiPJjYgqF6aiheR.jX^_0hR?nN/K*EF6(FjFbi=ZIc5SERZk8O%ty&HYAy2YY#/#;E!uDi7eX7n%trMvU3S$Ga=HS2m[l8EZCyR_Qe?=:l]yu!l&W^[t2RhL.eceTm3G_bmM#R#WJ=tjc=Qco30O/diYIVfoY~Q^#Ef!qblvDNjjHp5)2ELcEdlW;_6st)UvaAH%93dpB(1E9:-1_]l2[66?&ak5Ce,GToJgdnd.1f-HIb:Uqoys)MQ!rZ?a.D9CgibDUk)MrhTUi17B]Q$!%wg;)AU5t53jw+LP]9F#0/#R9!g)jjw3WgHZ1=)3FjTGf5nTJCRBQjFs2AX=xe_S^vSkIGez,J;lMDQANh_!,]Wm~@+eG%b)-$s6+V1!DtdX29Hwt%HP$+(d=tY1e)Y0/a@--t.+8GPEq~L,pjc272E3gCs#]EtTBk5wKdjJf*6W^e2,l^X,zn@,]HcEY,3-?.)9k2iZ4G9q#/8x4JOnoG!6T~R:[E4Vf9ZzKE5y5K!sS]^hj%V@y%M^;]A(-R3WIeJ:ru6y4unPgs=gpJ.Yt#Wp&Sb),OKNqDt:D(WYOT_BE64N@ue.ZI0A$6n5OR:~#5KxUmJr0ZxE4fSa=~Dmwaf^WtZ;D&f!AWqP0nUof4(:Tzzcy*u9._jKUVW]=(/Phc.DG~Kh4WqYe/6r71-Kp(_([665rV;WfRWqB$+q6j/uyhfT3.FXq5U446$^4Vqw@M8GdW-D1+FbS+e)mQJ18LcFr!GNEYW71??fX9VF/(#18&ooL4?CqT8chAV2t~-I19cok)O!khx_3[~b%d:Cx:FQN[SjxfU@HS?]H%27n;aQXmFEz%@p=V~7dMa#m1!i(RRKcuhO@kJ=7?TdT/~Fxyo:/0XAxZCrZ,C&)O(-r8Tl8Wsoy.mRc~lSZ0*fLQI0HBm-$yi/UCAz%Wj%YV70y*(EC1&m7DDrKIkS)lk(764R/LP$0OR6/azP#p&gCHysDL.9KIAz%dS+iOn&B!_Ijjek^4&(6rBLSLP/bs[g,NCI-q#mFmZ5)wHnCI[-8getT[I2SHFHTz52M(~vG*kTsMZxx~ez)iA[FA44V*^Y#V3C.fY1z)jfpP&x=bvjvUqR-;b9E9q0te&*3YQ@R]TG)qa*!/8Z]bGNih/5]8v8fcI]/U2(i48CbA3gvbXQd:BU/z%uB3TJIhN#6Q(bT8BGr6pjMU]X87vL4#z6uuzK-sw=u1)_2@Gev(2v?q%Sp%sOsS^F]C2k,w,YJrii7$xbX2u6T]G*5gfp]d(F4(q,a/#ci/dBh*S];G9i,rg(CmX=Ee^G4%Oc8b&NRC~SNTkk,c7#~Jq#vVgoWWes=Ejm)e)s?P5P(T@EQ;^:AO=h1O!5?iM:(5xM/su],R9qLp%U+DSpM6/B_J7Sjq3M]R#]VnwC5I[C8!F3M92clzKOuXcphmr;g$%_gGgIp!hmCP7oZTqzywhjoPbQGV_in~P8.A%AGFL%WVnDZS(]Nb2V/9$z)wX0oR#Yu%g?,!t3:BYc[/d%ySxaGpi*bqB[_~#2fU4-aMI)[AO[?yXn7AE;&UtaHE5+8u(4._ycj;l+i4o32IC~,2_7&~Nr(gO:kL4HBfODE(MN4l3k?TtK;Dz=[iHokj+:P:GGWs4b]t95qh4:40$p6t:b~jaZ*N,bCy_wDNn~b@$WNn(oT8;[sepd%vU0w(WS$!m?th1#JayfWG~los1R)#]a&~1b4)2/2Cn0bBZqzv!l$K4!wnwCSH-gscPWuBR^Nqze:ftn8z+e;^[!i-3nQ;$Gzd#t[$f8gZK#5EUY%.l_bGR70(CEpw9,Ty0IDthD.6o=23nOz@&oPIgAQJ=rY,j=^Cdxb=2?c!D!.JN~vY0]71lNQW!3qt,urX$X;Tg^uW0EEnmXCO[.)S+Y,s?Fy=mmT*5ofsi1-7LkHw%TqBd~*-mxEzE@OyrkKpjRQSy8M]@lKh5UF~$nM8/~3-GRd18Bn9E^L?rmQHc;M:x=L9z%)Grk]wIvHMjXnt5IvZ[qT=&Qws$]oux2z:dtg[CzkGTMP,#-92cly;Y.i^H1$!*B1dBeXNObVi*3%6i?gsheQ-yorB@t(w=29=bX.]BD(F5m,BXRve1J4]QTsWE4Q3ZO.n2lh(f&:pih%ui]Ft[gzm5$2in)=;DIz9pBNuCZOewO0kQ[iSUsgcmO#+-iI@~o*rIyu~h4zCYqyPTD3]~=;]k6&IB=Vs)ym1FNaK?+.5(M&7J0T^w57q=hfuJ3VyPhHic0#583P5h]l&OuRqmDr(IR?I;FiRS;]wSJ3252/V;yv/AY!SU-)cV+mWAcQcJO!a4tT@MxX6UM!S0)_n+Xr&[CVj]Tyc~u^0_wVZtxBaAgY/d5b*B$h!Jt@.Iy.p7t.AXGx+?cl@qw!^(;gSiA]1*GylS^Bm!JqS7W[q:BR/lzB?EK15#eThA2Zk2ex3[FVOmpoFpnaUZjOXV$BP.dC8e;aV?3YDWELAs]-bVML.#_?G*kw=7[8B]HhvYVw758HS~*D;7gOIGKS!IEKQgN=J(lztm0nHo@$rO:SZ5bW]?:jfV,V@^(x6]MO)pole1=F(9Lvavj6IAv&+H0EX0,)slt*#3pm]5ivxlR*JygMmV+Dek73^iT%bdk.]C!-RNRwb0yVK31NB]kc1Sp~=o$-3Z1]&b^3lHRzU5&%K]O?@+.$ck+br#70d-Nij0zd/1rLG#z,&isDP(T@uT]~!)MGc+x!Y)]q+Y.P8kg0)@!:?PgS3Dt3Yd7iqHCix;a/rrVw7zSj:jp&6RoANOWctPkZMS-N(5b:oMSe7slLQ+9Lth.@x^b(M]gL.3wI,.@MB;HB23v$t6HM@Z((dzHr5LGhjkKt)3zjEwaJcaji!e0C?6H)eg+ZvBE9P]:g]Zjb?~VN.=IFESN!;q=SQ#C%6R6XY6h#0Xq0YlEX;#~aFbwOr0&6weYol@$#LqOos%mS7Mu?qddd%c]LdtEow3E-&8v#ZBoevWPCr3ly@s_]Qsh^Ck-sLcLfu#xMLW%:dv]KTd:f]JaxsGzZJX09UJ^!X)11ReJ)y:h)]mwJmzw.o$C=yZs,SLXm:tnfA&9R6JLI_aD$nQYZujr!$qxZA*=CuZF8+;FmdLEja3KiK-&[/N4vFkMa/4RahcmZ/5%;E&O=UU!gXgZM)l]Abvk^sE5mdHwF!GbY5N41)M&2d3CRxWl.MAtF=&WlKnFgOL^w9s)Ofd%q?mR+d-a05@BxK.ih2xB.p9apK8HUI#yV1UB_*iED)+LPQHCgFHS,5n7.02mG#HalPdfPxqjtWOkRxINDB6ikCNKxS;NngIX,)&X@OWx)s]AgW7LyI!53X9RXZL&]5x-Vu6d%Ge@Et4U/TjqUO??mBPSwMBD9X2bruB$qxye73~js;)wo6r-qjA7B6gURVN.x_.f)gsK-Z,U8LZpcu3^ngb&cJXn5!Hs]NWm,f%xI*gR6x3ofZm#Cc+P(;7D0S,lr1F+38!oY,P/BI4aMJ0DYDWTQ;@U80_Oa~vSYk]wVH?;:~7n72F8efEgvPlx9t33:C0?3FwCS!#fU-]k=t%dAM7SHiY9;5l3L]Ja40Q9(ajT?O,E.m1Z0U1wN0Rkt0@q]B1;L$-$mB3(p,bt=zczE!W(p0cH[%fK;=O3eyZnW46$N/W(xibE*YJqFJbqxF/d_Es9@]YJT.skbTI!6D4a(hCPE?ALw5%8jC@jG49yJ-7c%GN-foe[F3X~AT:hUxprBu,vFR*YXaSZx+?80S9&vZLyQrQ6,sH%WXh4ow8[MF/IE01Xp;-sOr7+*YW[j&^kMoB$Em,~_[plM3jEZc(4@s&)a.x[Q)=YtxG7GG1*/QgOk$gfSUd+QT!2eaqs5LIN3@&(0A*1XD~jRMP.nO*E1TJOm&TD^-ek3j@ht:=IQ]Myy4~ECxxSg6zy_#+Q!6umCrvXvJi_FijOK!7aWG:cFA[PaK?X01#td6uA/%-+~N4%8MFcc4RaxNyTHs0vpp~M[B:IURNG4-dyxF=).(HMTTtd2@QzSFlXq,82w$/g8.9o2m[#5qZCGGjwoG_wV0v87~COo-LHlpeH=o8nEG,P(/BW$na3?8vRq&/056Nr5j,VYQj7o:0dekvUqslz1C2.lISRGQq#SidIO7n6)gwP~;t68nF-L9t(r8hh+EM]#N*Le)N/4k($N(/oI]*Y?.O5hhE@=dwga^NzaO414Cb+,:0JCW~t/F226o9_nMd)A-0C0VP[J_W,NO/wnTBKaqc:0b$v34U@a-!2xCYU#[fp/$L;U!s-X=IR7U0NORj4RhZ+6O3$wP5q3$i);MpP~AWT(/th2pC9!K:47IKrmu/2,vy+0^*,?U3$[@Af~(n6bTeW0h7)cKt+p4cC-;O((2C@wpLa//:e)Wk3oWE%I@94/Tru.QI&e9V98(79cMX[09ZMP(4dhr?p%;aOeT@@BUwQLG^$n2EO3B32.DMw72)f#vw1A?=V]^D87!DqAP)-2)e#vk,RfU^eR[=*Y7u=4epaJKXTYRbWLe@c*b97UvH!l;q3EEQ4bT3J!mNmF0d(Hk!?cPi*[,9jQ7Ja9Oi(8W5HO!Mn].l/Mk*DC$ybI,@@n,)fH2_:3n2HpQt#GQ^NLxuFu;.lg92=SaK;_xlZ#Za&tQ1Gp[^GMK%Y1$e8gSO6Fp-^$HF1jaJD-=3&cxV7oZXFeiJa,Km,MGUzBRemdPN+Mk-ic0#K_s3G21h0S,7W,8Z$BN=SM?^5#e/3CLUjY4w4IG#/!dSFNImoVWn!.u%D_^IuJ$bQ%~xu0@1!AReJW(L.#*3!^k/S_GX8V*/8VTHruJAP_HwXnp6A@6@;Z?$ZC1Fdd976R!;_oFg%0,Ux3$$%qBo*!LCz4;sBcf1b.CrUh)sKvm@IGng09GJzX$uB+zr$/A#KT-z$DP1^BTCmqe:BVrk-RyNs61)frUfB*uknhg+v2B[MV5f%mh95h=WE_%XhZM/(%h[?RqgC=6FpPKWD=FaYcTk(eTo[(w0U-p]O1XyB3gt~vq8I@k/7D=t+cb,y/1zgaGd46mSO;wU-58Wtlj)Y?lrq186VeJaipr8nGoO/@:/O[.UG7f+1/3T.xdF7)ZC+)qkl%05HeOC.E8!c#k1:#Dl0F9jxyhZU^^2.%j[2N~EPM?D;x$X~BvneHf4mN*.$F0s7dhe=4vI4.TI9I^ngx_HYZre&]6AEl@o?k-jXFJHCtinAb!!OgtLa1Wf&NV]v^1Uyn0zo;/S?fQk+H10]VG,koa112Hr4aQ5O/#kr+X+(j.VkR8C$^hya;awx2OhJIQj7?Wy/09gtv2+3,%AT~00/qZFcc*OX)(7;#B,uCgT6FxBscXlkLBskG+*ECZPes_0!gMur[OA71^dwT5ecuUqFtZ,RL2rJd$*~3f4G++A]6?VknReCl0*~eX,.6Y3HU,L94b$.Y:D82UsFf5CJ1M,,.17d0aUnOF[9D.QQ0,l2Y9K5BQUFau:3uU.gt#VG?76i-6an^z:[f7]5H7./!9FH+gcHC4G41X3t*~dH)q~U.~Ztk!Axf)Pb@AT%07W/n-4%hh3MMwwlMX&@x~S1ghtR$[BC1P)vhUnGwM]d3O)I#[y3Xh(RqBzm=61Lt.Nnq@%.V8W.H-ev5-=?agD!&B~vRtGB5[q?4wMjDQ/uMv-fG$S6Cs_ca3Kx5G6&MIj[=RcM/heKBQE#;u%y;?sIM=X+h@[cEI,1^6dZ+1swvR?C0NjgnxOO,9My0,4s:f6ZzdAZ4;8enulf7c-VynlrYP*n&H_YPEnDiK(X(.0!B[8uuP&7MUW@h(;M$&rU0)!u!nUd:mY)2-w5UJK+_t$H0vcl-)P^*Fu];8;N@rd.o(dM[$i2].@AH;ub:wfx~6yf&/HnJpcrAIR.Y2#/!3Ytpby^T6CG#RPuRE:SNk)I5iI]z&1=-oKsXijD3m9Z6%rxtcCQ(gCtP3zwT4o:]89qD[2O#Oq.D#/D5S*zV/aVS!wPaycT.yKSgj:8FRk/t.p]DI]i=R=9FXN)v/Dw~])z$E[2tb=BJXVm0pM^R?9jxaF#Krb:8u/jnj1@m$~g(R@sFVZ[kVjmW8Cyo-zjcjsc~j=Y0QQqsrp!jQ.p,=$o,Dow:zTbP-fs*aj(hzfLsO3jYl]Ge/vgsLzWZ_Jh147-l+0VdTzg;6!vg^02-(cFhgJfQ1M$j(q%kfDDAq/6$-ztL_(r/0001B.^AXaq%sd?q0=r7W=62pbNSD_W![+~wPK5(f+utX*xUQ~w1lY^S0LJrSLD%i:og&^:63^s!Cw7[?xw8PIF@Eo4sm6&SF89dYo2Tosx&err-N6xGo~Ef00H0rsRC923@V8A,clvk@&S;+hEU_)cXPhel_,4hTnt,x?Kq_]x;_h8H9osgJht2A.wOX6c9Btkr&U,eMV6U+%!:IcemxO=U.w$7ju4t1N,e2Ur(@/Tcy)zhc+tNM-nRHvN.M0vkv$)6sfKI$KN:Z5&!*E5D*gTWi3)#C&4xc9;0!YkCBf0LXTM%YyOxKI%&X%AcmZhC);RQDc+eKikBeXSPYpvUFy)FxzlaY~t3]*YqcqB85D2(OD*L:q[lV*PK%i6Nsz&&[=,b;ugq7%$1aEV7q*ff^uNZB22mGA8AoQ7X:!Ouv7g?ZRd#i^YxbbV0IpSA9wy&O.J3LOA#,zbGN:iC9I.5)~WKS-7Tl%.&)g)up;Uhytck/PkQRswSJ!^rDG)4.h6^qKj.xn@B0Y_ge]h2zEO.Q2)yKt?Og+#c)xBw47Dum]W(d^am,~3?j.+v1KV2&,w7RnpxVDJn6qKddca0ajCeG4:T7~tGF]8[O,uq.L;4hz3IlO9;,FgO6x,XV9yGDVRXt(1l=qT*bFu+iUjiZQ^DREZlB5fMe3Qb?XxHpvR+,(;%e.VFbOn2d)^LxrR-YDl-nkPfB]LfQZq1[[Ki68h/1uV=+O0F73hR-AX?@Le~1pV@_muxeug&-X47SVT~sfrP;h$niK*u.-_!W2_x&TBKdgNPqy5Q3#Pez9dq=&[5BAERber:Qg5G+_2PSM+^hm$OZZU5RVWzM8Z,e6,c&9aveyoNUF6n.&[cSwUtPah8KxQgcz^s23#OJqX,jW0M:qi5!8_Q?SP][-Kh?z7^4,cRI6D]R^6Ds4nUidoy_x1V#)wJHw-9i-saS/UYrG!017.,/ocaEuSH_i?_s#Qri?6V+6~JnJEvH]gqlsXOv7^LB;vnQ&#qTV.0nATXDjrH#YrUMlE(lbHb5B&y]Z,vTaHjAP[E(dmMtjyiI4-b:/v7YSl6aEbF3x~fcYpl-Gsi:VD9&ZF$:HmI]?g)A]wDo0Adao&.KF(!z2ViMMk6,sme5BLIBZomrMSj&EyEoibd8&PyiSd6apGd2f@~,a_YboY5$&*5_#-DfB8_ZZp]6.2AmR9CWgWRkA?mnx%?PO3zLxlDDU!@1afx~*xW=g1LXe.]I&,rE[R?^(TkgYdsc@2yZpq@DTtw:LVuQ*BxDxwfQUlpbbNA.B~H8UkbR=d(l8X@032(G7ZS/K&:#:+[fF1PIaWiqx?pW=9?ejXA?,n:wNV,^a!N_ki9]FqCJR2Ys@,(i.7d0[A8%)D0^*3cK:)ddEqB/WU*ZGBwyB5slq,I0S=z=L1xAjE]2_ZrXqBE3!WH@*@Y!fad)QUb&,S4]G$s?(%5%I.duLDlqeKF]X[$+RQ:t0%r?NNyc0:RET1*T&7YM]tT40pohlXYM#z;f0[_]wPFZ?Kh2/V]?/=O.0GS1z73qrSx^4;2~%&QXEru8mo]c28fctkID5Oi1w?#xzKPN[]gX2*+ak6!l56rc@w5wFzUQQ$v*mXE^RK*/EUQ,D1~:*6)w+!Apm:8_/E=SWDL=S0qyCb*~&K$F+#:AppUAZ8??qBC%+v)OGBLKLg-Qi_,U])Pzz:q@51Q3_hGD:f-TNa5G~mc4yUa=RdS822eD0q5Bj8YC$C4kg?Zr!][Zw6,WA@cYsId_q1hg1[]yrO~[^C.p;l#R:*KCyf#bMu/3nTUBq*EmZI385zD~-k_h]O1]L3=hgl8e$jMDPbh!=z_xhonZIk8:E~_QJaYI_Woakq.d*eof^![QfgrUWAa*cSxV),mkP;&M2y5(~VDb[=BFLM[FF[u!a-,d8RKT;eN~V%4CR?A_)*E1u*Wl9aUm!UGTF(Olb5ZVOyZOKl00H7-M4@d2:-RpM?kM^tU-rBph7:SQecoSI$+P=*Qz,7cdM]I90Rh,(WEKDb21.g%U:pQ[u;RKH@~tAK/RBg2vnkOTU:8oGs;a.wPM_sPGQDE-rQ7NYV(+CA08vThJ~Uag0l7nzp=gDVKOox$%93Sf[FGFGxGJ$2c8BQmnvcpx42fLlMmMV,U.uXds=@%^aws!A=BA439K=t6VaiCY:9j5eEKF0?5n6s6j@vsBm]Jo6G$tJ$5z%M:jBLjsicy_(jn/@:F[yVlOALtATMDXFd%6r@7Pwc9=7FzlXZKvl1d)=i63D=(b@~(X:xI!maJcKm:Ih/D]a+_B!g,fMD.l./)OqdElw5mIrF99-7TS+fCnI:k=:&-=V%uW?T[-bEhko5;n^qQmDLI;QH$cT*Xfoqy]i)IK]i57[L-LE:8?*&:ly)&35r.o_P/EFl,:Z^u-NW*B1JVb:1BN$,#/&Bt4jEo_FHi(@f&gtkDjS0Za[[YaR_L12.%$j#%N,b(0d$jl;I=5~e!&rMQnWcGd!)f&nODy=6iyaTI*kQ=wAu?KT-f:,79JKCIx]cH/@d7,a0plc7._;1OuP*$KtW.-c_~tEmo;Nsxya]MqFI76$(gjS3dtNs!u)btM%lG5ku7M1FgIL1*B&]B052v;ttAq^Gl0_)SP#YxpaIy;H1lWeX]$hafcfJTC]qJ5g/hdSgMC7m6_sZkD;_u0jds#MN4FT%8x%[K6rI9g&D#nGX9rR#+$9*,2*P4XLVX0E2RKlI!UdTIj:ZwUU=sd-%Lb=CnHa#:*,-48F&SsMF$bq?AT?XF5rkr%0x+ZiKR_?;1Ze;vh%8^??9XC=fL%Na0Ctp/03Us5Q@OWD0PJ=)01:Gm:^wd/SYty7i,Y0/7/Wh0zvWR8v~7g.3EMrOct(MO]tRJ#t.ugq9=j8%#IsrLs3N*03][?zIpT~kNE]P3AG,Y@e*h~AMlc5ez/5)~v.AnZ1gZJ*i6sa?4iZz@2voFy2E:2x-w@sOU]vM1..Q_1x(gd6s~DkB=),H=(N8Nf*pUaFbiZ6W6CeYLs09TGm@[)JJP05b136xZ#^UDzUNc4l]coXmJHL+/=kk5]jnlr-02mthJ27(N/ucP6jP[h+W4oBb5H-(.Wk0*=Kt/);O~SjS:qk3LZbgRg&dULSS*l+2bg%#+N3A;OmRrw_f8J(XniglaC16nj*#.vsx#EbTZVd~H4JIc5m))ua&JV+9]_xAJq-NF.++Q~O@T@_v$~kzKkU=t@3c4(fwdFyFZtOLwiM:_!n3!iJtppuQ9Vn/)&NmGfDs=c*bp?b12Yf9wYqg/AD[b&4qBUmApwohIH^t1%Xrx=T@x@:jT%3i!1L2hvhPu[~[!Zx&yGhkaVIRpMbN~DwmI0PA3x@EX&&q?-GK7r$X1mysBP^Ih4FV,F&0ow,o8C9pN9Tm)P#Kh12i.DuWdd&yE-H+H6^dqflz[j?Y]sYvFENrh0*]VKiF~~OjUaPD9FLD6B]2ecI]]HKX%n7p1.pzOHnBs2ndvK]PU!HB.iZ0mEbnXS7XSbcSak:;O6bsqnW:G!t72[MCwY^EWoAW&f+,7$SQo=$qI&#qjpxLxYGz/n^Chw[MkGc5U$WqZ/2X7WDKJJN#BgJ88B5@X)G5]VH9rDZp^k-?1:Cx.uaH^Ol:)@y&%de&PVfu,WNI0M.1IaR-=;Xx:hLI1)x9UZ)oyuJBBLy2c:L@A(a]tDHgpj.%z:)SN$^[4eWD(MkNq]9U+W4FBS,)IHEKv)%p:Ns]9,y!u5,Oa$78buzH_Pxp)kHc4i=E+sm.z^XMmjmtMhnocGG.iIiRu1vLFBT,GDRmKwE%[y6bF0f692.;/TpB@h6Vgr5e^dIP?qfm,]6Ea7X0dh28RTr7rPBf!)KX?JtrhY_O#10]_,HB!W,CHC[vfT7pUFh6Z2n?nN~fQnr,#uAleAi=k5a#!b1(3b%yve+W:vxHa-b1Lxg/H[Xt9[%+SYpNlgthvFe/n:68q!tMuHiBw!3XD$!KM)sAi7^&Ovdy?JnZf4yRLi([c27:%x:f9U3i6~pRHfLn6Jqv3TG)_NmAD]o:ZxY)MI[BX:zMLQqcFrXweaO1;&lK,RpM)1bTEInb9k8a+.3vDBuo(KXv5C+@97PxI;*:kVvKi#/()m5YD_j$hr#A_slV[n12:!KV]pg#!LR[^%[-,EQ?eZN%#.+c-(g%52sfXn^3uEtkm;%xqlSTxxcT;fH7XSapf+7f^e_&0ZEf!_E&Ae:dRCQmLr+uIrcEtE;v^VrpgA=+[h=X4f,:tc6[8gCqSdT~o[t1bK^BX.oR^@;XFD9=gh+Orf=.o6O5=%fm;Do)AB4=rxwb!HrsJ?z8cTuc+BU;tykTa=e]Y(B8S&cQ:G3RQAl_b(YuIgpSpt*]T5YS,Z1!ue60YnpuW9:+bPQ4fGp3#6^?Qkh*d9EEP-@dcR._n5h0=,jHHXjZRA6:PEBdxy!f,!I#Dr60ETn$0&pdqowe$7-/5CDMaqT8qiV(*dwoTcH9Zti[AB93eWb1Bac[,*T.Z-~zE3eUtrP~BF!/dvT?AxE9A4Bd%L%S1wj71Ob?3pVNLTbU:7PLL-+BAfZN!0(fFD$F8B4]Rsdm8ABvaGte%TxGtGgUxdzBW.?Ia5wi$U(@1oh,@[=;CCvh%.HiRZXTgA^24cTDp)f_LI1v&QwP#IzHg3W4a9_/uO*jRO49cbVxA;i+d.#Wte9#y+!x))sQJsZQ,ZFk42*9rn!KRNm~?M=1Rd_z!ThMtT(!gU(+!EJ91_J@VBj_M9&)[91PH_)jfAp.fG255%J?wrqmlOy+F2GZ*Z:3uv-&L~A#0#v[!?)+zn4~k7s&R&05B9y*zJG,V,!eOiSRfA*d0Z&zq!hJnK]o$cX!dbSOw8)LI9u(d*U~QQibl%5~EU+60J%,HQtm+egY2P]_HgR?xhmQ/&b4]JS!S,uPJ-4HL8bfY9sCJ0yyNeKn,(UFnxdk#tJE7A^8%8Cl4YAAaH]iyAjP%.yYmCC-9OfF]6&qtZM!$50v(gTk3KlelUK/cageT+!AO?t,tP!=LLwv/tT=Fhgbk3KY59z(4d@k#%ULe+s/seNQwNVX[EOg?,_qV[H8jD!xxPugTL+hdUQ+P8$tq8BMLRJ6OrulbM7^0*x-kAPiH10+zV)B0CMLE#qtiC(vvv~emrl6:S61%3.!BJ2n;bNa5rU!&*(F7[2DPx02onS*zAl97htqbV20mZhY54INg$O6cEqLV16-FVccggwfr/dl3V=WiHDi~Us8yaJwBu*C-3y$k04BGNfo^]YlH=BZ0#KI*t7rqp]^*(I;b.J]LphY[4nM/O-!Vstq?RB6e25eys?dZS]I;.mXbZnz=Bjv(mlsfZQ-&N/-,&*7@,lXxTWV,LCKb.&;e13T#DlIfI39dH#aW3)1Rycz*^?:Kf(HQ8g)qP%ECY*E8Gu3vAPDyR(6B%OX)17GP./4wg3WJ&or7UVi1.Bt3jirWxAqfP6;rT&EQ0EBNe*UUy=NHmumI$S15_Fel9DTI&2M@D%^#x9AT]Fl03[-acDW=BC--o#$@2*;cxliqFz#U]V~$*LeQZRHX.b+~A4bS4aWY2]:FGz4A:Pd.Ws$T(j!8EXHXS_mXR(AsI=!Tm#f$(WI[Np;m.]Vd!Pco600@^_qV$q2]Kf.eJeaP/)3IHkJ3&;PV6!#IA?;19jj(U1h;r(Qb6GZ]!$~O=44xtL1(*o(NOS_s#tK[B+mYnj52#;KDvOZB%JBfaCjs0^Xv9,t1AroC7g=G0x-g/tcU1DM0[Jf0hjUq4TBkFSmdj]2&.*^uuaWB;E@Q),T=vHhF3Dfz%d$y/[&!7)3;x7,UGPc.AThGL*6dp#1C5phj8N[E5F:49PLVtW!1Gg=4#K6S&tsdT-&Ytq)=FhxOZz010#5cFMa~inLFGD40_L7%)/qbCO-fp0nE,74@rUl@K&sWdAtq9RY,4Yt9dn281Q.9#TKuj+WV)y-Sj3]d&;ZeVr3~Gd5Cg-zR[[sUNe[DoB)+X_yEpa$]oT;fIq,u=Gy/zo1dnP0hvwX!eeMft#Ont6n;i7KICPd$.D:vs-1&d,3r_cZo!991fLh1n+=^4&vikW1!&d(FXbP[0Xb5pJK]!(==tRf6[1lsjU*I9fZ26%7:Y8VZLPccFN.2JXR1i8WflGsFVOJ]/jE,!avIgpzvzinK1=si$&.T+6e2!9apcV[/9,ukO#^dz[B59;eNzh&^5.^RTNmmA(@fm~HIzJD#E&q;tLL&s?eRyWJHrypzPFa*z!r;@n)wWjj3;JwHA0=0IV3vm(jj)mSPN!c4JKEmPVGdNJaY,;O#yO1G0zqnS9QA*qT^*-!PNrSTV8n6WVUiRqtPysq0,9xD==S-Q$bmI@N#/EU6E[qt4fr+JkjD6Ni:)L)#Nxm9DiSK/SVOF+*a9$e*i?mhKMD(%OG!]M6,USVrj@Ohu)qL,i&JpuA?:]O7*1GS?h.g85kEgpEU,=/Ts&Y)BCitFQW2QK&bv;DWh0diFLR_0#E1X:*dQ:lY*;Bj%QCDd&%5:kUfha7,leo$:rDA-s$k%*gSrQ!N)XojrIZWXbArGalJ,@RDe5~HxS!/Mc7GWwG)B8j5(w(Qo0rR5lB0pq75]Zb8sgl4Iw@BY,Byeng##K!A+4qW&D]tFRdVfW)0AfT^L31R#SjQ?I^XtEH#0/W+(m*H40rkj/:T@?4*VPIHYOLE(NxCjpo:T$EFdU@nJx.4lDo_KEdgs4L-nB3(WHQOmA+-]pEjql8~lDxKF2j3:dk)8No~qcgFHaz;~&82P-uBC-]R;[%yi=2t&2KbG2kX[Y%%D$Bw;Pg5(ogv)J[9W]:*:ez!szG/md!5-0G?kl#sPpBeT/%/ygMqq@TBOH~yXUC3^o![dqq#S/8~wTJ%Fr,!@cwP,N1O1q4Jc53(,/:5s,0j!vO$C%K$_Fy-_YwHHkvhsgJTyKCq!HZke@pGmdSah=$Sa^37%P?9AS5UmczG&WA_]]L4iC*o-GL(TEvd)zlnmOF/bZK0E^FW%wmV%)[s;uFG@ek30AQ/COC-JGmMG&~:%4UQlP?gX~Wn,AWw;b1aFN.a1W@v/OxuM%G?[l]Ib?^6MUq:&Y=p]mPAO%e?zafMzeSP~sC?VUi2Lw8nsKe^*0W%VYR[IBJU3#cbB#;[phTEp+YsYk^)kTeAx@!WN.MhY^#3y6g9yh3lv2ACVfP,&YyJ0/!KXX6[*hHVaS8cKuO2i#u-7SR~(0Ecl#rK%CIn!WDzc#%B@lel4W-*2L2%cNUMt@m!Mq:^Oxi&AH9[=ir5:u?pA%W.w8ZLb,6;^5]yu?:&8OCP2MvZEV/F;3H*Qecav3&KmV8V=N%l^OFulrk?=]1JN.MhY+#4~T?Dyh3Zr0,PVfP-H+$KPD1GW8)i*hHVaO8cK)W2i#i$64e~,0Ecx#p]fzIp1tnze33Z_lel4WMJ!J$M)-9fv[Ni.2NlcfuE72A:T,oazq-:ja5h-L]IDr0Y;xg&,jG],9G]u5K)LN)Nnv=]v0PuHihvigp@i:)c_yD,/5I17#Iyb!d~Ws8M*qVy34NB]p,5yb)kTdNL5G+qwh@~JC]Ui2K]~GNsHE^p@ec1oCIihpUI~E2k9~+TvBH3m5(NOS9_t[26+F=nGy1No3qIDe0SExNttKmGAVw:*[3J~Q13fLYLj#KJ5DH.g1_K_]05A:Z1Z1kfVJ/E?+Un#hxst(/,!u_aL9f)(0000_gU1JKQ8S&K+6k(%q(4pzG15bb7AM#~T.mkKX21m*sjOiHyDY04Alv5fKV2!BwuxPHiD&^9/lK2nvoDrgK16Q3,:#]gUA(&NOZ&=DBUxqu,EmQo1l5)VgO[GTL+k(p?PdA!q43S&&LRBa1r!LawMZ9vy$Ac8ubZHEcL1;Ti:K=8MJN#Q.bc8(HHx&,JGB3X#CtzE,W6(7Xt@^4VZV,*jX8dLI6A,]%[G$;wmo#Xh:n!#O%j?(yH;A_F,G^jv6&Jwti5=7r4Py]g?@BLuH.]#kOPoab*#mBYg*#RJSl.QjbT~NpZeWr]qX9UbTZbB6z~ARh,xqJ0VU(I:9wf+7^3+8pe~]=qFy]OFX+FIHcFu4TMU5m--a[i#z^-:r/LoOuQY?rIwH$oM*GuF,)(FR;Cn03]^WO^3cZ,6R88th1fITM)cum@CgDOg5UX,%=kZM3(kh=Ud,@[Ou)pacQCVT&zty).=W0y1P7UnXdYrFVa/;3bsX%*%cP[8WO4JAYH6Jp8*WmX98GqbJPD(MT%hytrg59PK]h]3/!oBj-Mlb*yaYgCLvSQghj@,NwoM)Uz82H8]7]c6_W(m%Pm((L+eltSFfI~/8xU~!g+2V8+074umqZoweWeKXt4ii.&khhQm7]d2iEV3g7P$S%m&/Fk9[nzVTs6/4~A%l+X@R^y0DcGo=%=cfJ+5&lxNT9r(50U4![)B~x0KCX8G7D.Z,J![CKlp/csMPur:p[~+)S^eE2$p7/0T0HIb6GdX/:^#1DP(AeNknf8Q&#)yLTFfDi~u7XH0U,$/#jtz0dbB_04][p00qL3zyP:X@8%ghM9PvQ=wLWKp3uds02dHoNZ*Hy:4B[YZ/3ur2a%uw/yz]NubRJZg%+hS:a7CmZ5HO+7RPy!%?dzM.CnS(:_H1xLwz7_h5AJxreINc7a9Qk.78SDeq6$Ulw1)b7qG5@0Bjl*-1DpG(m@XJDr8]COcqvBoG/hLC]0,VFi2auC)=O(0hueP1@q9hO[cYuc+f)*PXrMgoy.5I4LnG=3Z=w8M8yGb%q~E^)lhnb1t0AjhNFEj;asAQQNas1x2^ZYpYue6IS/]-u?0%cDZqa~AG@^XCL7)]u_,d;LZ^uo&irj+a2TU978[=[,+Dqq%P8I63Mz71yAvh6dPD@E5@$gU@~gZh0f1(bK~XHC&iG_K[eqcXze?K^9P44?^M~NWkj/$U6L6WTm*QYl4h#e(?0@;T#Gr$89EdPrLkM94fTUET)E[6j0Q1vA^Bb,&BH=CL,fDi&.9jqc2X?;.Bydrg!bYRyIwCC1riCXL+@pjGLJv@W=Wz#9ce@..^4%4kP2dP%lr0FxQvFQ+wPUZSu9W0$Zc6&lFeVmRn!-uTHazUR(/F:lUR0bV-pFok]]C*-jUAA-=Q+nJ=4KHYEFWRZNJ]Afc^M@L]DMueL?gku07mQr$5K94wrlC(n9hW]X_&cWXz:hW5er.(:x~:6n?_=6c%fRKqiAA^De2(~1vtSgb&JlBun7/s]a67TqlX.#66)Ej)M95kF@ohDb1kF595yDEyJ,,%qIVQDo]l/M]*=_Kf!z/~vDWo?D7Ll&yby:*vT]c@%]])6]tf)nN]67ZEao2JdLQ?K;M11!,c$b:;Jz.iYLd9^9[-BCn[7$*)!PZTas!;0tI+^=4t@rfQ*ToY5%~z5%9[AH-0s^R;D$7rU0bmHa2AvPoIN=RT0-gWAOHcJ(@knh$DZA]XXF3$AsBZB3F8)qRv*to;,tS&2O60UVLY_?pny:l9?L=gTCWy3gP:hD0tJpic~h*eUKvQ_/,TwWT.o6O$%=]RKL4^aZU)jI+H$v$ikT5(CP^dta$CR(O##Du?~np7(&)(),$;a~]5!_H7T2oW:KH)c,!CS_mDmCYfFyv0=b3d/fB.@TkPxvA:)1u3XS]N~KTamPJ?qF$000L90t_5.L+$[2VY.u$JikycYtZ*#gtDW1fNoE3*bv~I-eT^!/Rdr&X#[BIt=V?DG:Gn)39-#;iC6[%@G?HVJDT:zmN$6l-m$1!A:K45PfPeN7XH(GAN(PsfM@ja=Igp*YPo#63&VMiyo?X9q#u)vi/%SZ2QoEe^5oY7g[C;j)SFeJU.S[5*@PmC19*]T6V41db:12$+Ffpa))JY9x;wNaSf0xago~!1i8LR_ms)v,v0LsIO:FSbi/o,zJjE,r,PEZp$GyM8jjBvE.y&v]uBH_eqfw4LYi07Hikko/URy*/,[L5yOdGEuz9fY@(U.![ikk?@V$=8WB#u42bV-^lF&50ebrXfgxCN@Et5jiIHZISsz+EsEluD8402rKWPVJmfO2%(eg?e?g#?gRZ8MlWM7AaOpRYb?!QJk@h8~~_hID~MTNbJP.vk@8Z#WXktC*mZO7o3_qY$AoCke.*gU=bXX$vv%fT5z3%2Wx9gcQusI:eJe!ID:zH0O-*g#sDv&M4Y+HdisQFR$8P.IC~yelh8o4=fZwNsThKydrqF#3W_Q%qomJa6.yYnf~upbAY_3tg3@JB7^.a)kd*ELM*$nf#P?WO@@6:937*0vdj.;2fJPQ.JA=3ev.Hp/06U3ZZm[~t.N+8^BUA$O=9(Gsco)eqOXCLSFfR?CW-^iqM]*X2Vz!5RofhI+O~6=_mt:O!ccWDw7)XFdmpVWQFk:]2XPtKd2pcF0xtA#cHl&msB@IqSt2F%hMT.xQ2R&#&T[N_EF6q$=fjkd$Bc6pyh!!WOR.T8_8e+2xzW!a$*]k^6?!h/C-E?%@.[T95V5C3?iNOLwQyyGraF7QgIk*fgG4.,(O2*;*(*O]#F)O=e0dzVeQyDHO(Q];K!zjw9/OKZDIc6qqgI]ncHP)#(6gHG(HG;%NS5G31o-S-(eaxv&S9Drq$4CJPEF%U(U%vQ+c_ISbC756-*Vh6NR?%q0mTqmianYlmP^]*xSmLEIZ_#Ho?naXBvoC]BGd1w4ZyB[wyt$r1K+9,!==r#r3gi0U.=ud?$4*QV3qGID:S[33G2!W;p-H8)kP~STBvrB:&M_;P&@(E]xOoj,Et)y%4LB.d+?ug)&Z.n+f45^u$-ey(qo7=d9tzWE-f5hfJMq9;F@p^@Ki~DM:No)yqEkGUTgI!LkqERpuU)k(/-cn#LQ;[JVl077fSxGT7H/g)1u-5)FV((*Wvgr#KO,-&tE%,q4Ck+/K:$gJBBr/(E0-v=Bt&3t8BRW!$hqxk.W@v?nU*#+]%JbtfwZcXKvZ1h1c-*LNf.!5Nn2k:V*Cz80-8l.mQic~-J66DW7wPLcCn!GGq6iF1sZ3B^9U_fS&0w,G$YZ8426b0MJwEb2#$i&PQz:w/B4QXAwrgGsy~DENasDf8y%y:fbv:UiCG]enUPPbBTP-MGiGm^Oi;xDRukG)eE&hlrgcvEBT4&NFqK.b5;+6gmNaxq-WJ,qhU;(yb.HY[mWtR.F$niK]*(0lAPCw2N]ffpIl0399WR,Xk5s+1?#6TV%I]t!Y)mdT[#!7-4E(*vW0u+kSfIksb3b.O6Gy=]v-Y0cEtnv&nW@[9mP05Qf9aTN+R3)U@9J!ZCa*~bstG^m?Fvzh1]R&,I.m;e#6e5-l9w!K1;/t=@CQPQs3/M):L+.iuKd[)zsk4-mPdw8#s4gM,fEN;paJ^L1ONd2-=8kw)&[W*p(V-vAV=oZ;_dvGYB4l9730Bv^48let082/=re-VT&i@:L++eb&_**Pw#B1!bqEr#(0A?Bf+81cRK4&Z,H)2vpamr+=[YpTTh*)@JX6Guby1%@bg40X^6^iQ0;Fv8eyAa-6d%~AcuA(iRaHD;@@TPq]$t(-=ie3U0YBm6G8[z[;G6c.svfFMUn7l/KGgWBU+/7v=e#xy2E9[7X4G;E9Gb1@[jXaM*]Q7aXqOS~i23YSAOH6e0iy@^uHqHS2~=Mb:MAOeA&GWr;.)5K==cIANCZYVCxW&BHOFzO7~*G24W=yMXzFwQt#v6I-/!e;6NNu8@yJenrtOV(zzB:)P6uqjvR:IM.)G+)=XU,w.cs%y3*[~L+$I.$p:O*u+L:JO4qYXlU9R[+g)UBcUVF9?u6?7@/$K)#])O--4Z~6^0Y(#wC+HPF6+3[jTMPM$+b]+P6T%OD]V9~,fs8rMVG6RJ-^~sS.szwziXgKuY1YLE+kokkB*C:h.Eoe=E6oR70Hh;_)CCv,+y+V2A(iKFnHBM/OEIu6KwhV,T^-BhkQfjf!/9&d.YefhwUckXksPH-19sl~KL5@OcK(vsm_EgBR9d3[2[[KtCX?;X@;rB]@awUJI%(n?Vo*MqfsiYFspGNkp4v7F/!rp/We(rE@m[d%QbYQRRQZ=#OrfodAUFM*y#:9^mm9?kSQyXg]#UQHSt3#Y8A74*NPDYT7fj,GqN!_)LZ]B[g:??hPgZe[9/$Z&L^Xn%m9l(1GjE*kn&N_C#lMq~&vo1#Veh~*Y:RRFVNa)0Ruglg;;$RSVE[A5e_Z4264j51xS+v/NDO:j7-#-IE4L6RmC&d927$m+3/&uXI^EdV!LUnWVj@-?gQaZ=Scj]^fB*n?j;mcEsW,N48-&7bQvNkqXJg.F+d?NQpzE/Jp$ymu,v,WrE(K-1)XOky.)$45s;6S!8DKwQb2+;2QRp^#o7QjW8+qSR6htE7$jgn^8j4)Gk;+ZN1DGDl01&*VK$U.1Nj16pp9Nx(e;&^G;6mDzK57esFR:z$PFicdl)u5G8=w_L$m$tPyClceJd)m#2DuW8&WU9?xQGAZjM0[e(d#FA2jPDxg(insh-%X!UFANKuvaqMUL?chcxhxg6Ld~3[C(c_Eo.~9%*jYBdvWPnz6m_*ua#rXE7bXgIG*iGT4AuX&+R$M!6sih2?9bs0BlZp#tH(SpnA@@3D667Hu9?CuvH?COJo-7(ypePA3,CmD)sOl+:DV_teVo!r+qW[G$.aXW1oP%i1id$xz]??1:FfPP)iu1Mwlpc#B&LW/c)3Dy^jm/.,6IInY+46L[A8c)4%siG7w5N;;y8+1x8UaZhZt7?HJ/4vJV~p05HMeu9V4?:tm^+l4uC[aCELY.?l(*mMbl8x%&HZT5th!@auqX-%nJ94dj:DGS-ZNEja8iknieXZqp]$Xm,XA;?D4aFp#w20=H-AftUx]PRIj48T-[IrfgFSDGoOi0tf9a,JIAgFCB*k0BcE&%wYZacG3evS=8.~qyTq,06t@cX+Q$,CX&c25#bI-+]V8e^K%eR)^Tyyd!]iG41]1T+N4YnI_8iPM:VtnXds4LjDy[v&HgZ7H(BUC$LD:tT_Z;s051@YCiRevB(LH!w(.*3te!E(gafm/5*][e6lsW499KIcmT+TgW[i9@z#_CpKuj:0@Z&*&NSah/MqvXTJU_lYzoV5_fqCVd:L9YtFB2mgelTvZi)v~Kbg1ywEyq=ewQh%UlLR!glp~j9(kl58YEl9(xCi9RB$9FcQ3MDZCiC^mARx]P/_)Y%NB^P+v8lyNpJJ=yH/=7/.-IXvF;e0J7A~tW;o+_zs$q:3byv-&X(SF.v~xHCkum?[e!D.Gb~,rY075[)Q!G]LpeaiD.cKVAsAMyM!YeR%aB#D[xwK_?/4CP.87;3NdS]3ZSn@+P0rMkSiIDansPMKDg,EBcOk[yB*fKtODI-7yt+iZja,$^&S7pO]NCGke,9m%MC:q&4:EW8/hWjOltB(%?U]A7iiVaaL#7jYuP]LvWd8F2H$59@G5Adou8xW5JIVnj1t(Yy7ymY*(/.3mEFhnQGqRy$Y=otW:ZsO@mlF0Ow$g@eDNF~wH)PrX@U!pOq;#!Uc:L=,%aWXIMVCA]HI3fbDWd0Zo;Hm6qE7Tp=$-exO?!q[=2NQe;fzod=M5X45ky2]pKmY4oI0Zl#FfVA4g%==umF[0wP7Z+!LV(Jm7@w6W03]#Bw581FxJdEbk7uQ#IuxV(ep6V]i56n.r/lini~:=/D_sPYnZYJn&![sKV#:7#?a2ln2;?R_1wyl%]([;FIfQ]u.eILQPgn$8hZp_[kzXccwl[xCp/aW-00OqqxRz0Do;1C*#7(YtmE%M:&9Bw,,%!_H5C8x8)HzX!B9rhyMDo(/u&E:=d1VPs8P)_XS#Ns+jtcL4=(OtfFpFvMPS6FJ^4rp)RTp~)1S*?&u,]GePdbiU]-$CFnS[Mez.(t:x_A%IJ]b=^2S1gXAT)GL3&yW%;g):-ih),=UUXthi$Wblo.NQVLO]]~+LULpmdTD.%8aj:PdUASMn=H7?$JUUC_:P8eWI%D*7.,=eX4=V-)Q5@xkO-^]&S$10PKhVDqN8D*AT~HoeM%EU_9)k4K0BGL+K_@Vfj:HWO.=,CmqGF6+=j!fY%2&Rvw4//OVTCcMo(,w-,-v0zeI1bz77GiyK4q,^KKHjY5BfI_EL;[ZSWtIsW2jS2.C(q[20:1jMGQ,s~;:acFv_uULzs%B&*&PCsVQi,(@90El0ykmpm]:b~mzF4cwH$DWRfHkSQ=bxIAo)fq[8/Yr8leD8*bROrF+B865ZLB~ZO/G14FM=SZ8Ss^UK^N76L&xF#Cok^LLvaxLsn.^rRne^:jtPtp1op=S*L=WMl(6+@yvLj3qLm2~d+a-P%B^ecP8~?Z8Kj;Si=Y;C,B9wpM5#%.CmB./j%@^[.Awz7MFbKX4bjC;f)/1@Tr~[;ZBe.%L*3zX7x(T&7wYGk*wUeYjaE0uuBMfN?B#Xku/]t~e0w[03:rZJ_HOKGJpsV3?gC8b*9pYDKo=x.oZ$L]Js7H+~I~Hx[[G5t=%NZ!+U3[!4:mVz^nKLdya6G%$9gAs]rPfOYITTJP:-W=y]T^(Q]mx,hi)rRk[Ojgshi=uMHrYm2Co#QK8RAMX,z8TDAyx?hC+2xkC9WM~DIfZ)/Pz])kbuI90O6GMVNnE7=7U]4-dMR7CVZfyS8szK8D$mXOBj_FjU-bKZRV&;4aGYaDC6-nkMGM7E6rVeE.x)cyVsdBVVrn0OAQ=?o/~mUPB.D+2U.1+1:_/E?Y5qiB9Hmh8T*Di5cEjG=zC(09O&STd-8iO^F$(LQ:C6B7KXe!JmH]EqCX#HzaIpEhK6z*LeRU1NBMle,!H()$~7/9-?3[B&0XOy^Dvekj_AK:-&lZ4v]i&1J!N8JwXn9;%Jg;o#3x4WYXekH.OFKeUvcVC=aSEV,$bn2xfFRG2:wB4UcN+Sa,oBOZ)1/NSP&2cb=Zp!rFH,b^NWpLCi@R79&f9hFiBtlyy=fu&(!Piv!CQua[aJ3Njv=100000AY)?-;M.Io/B1KIQwR@xEQ]ZYAoPd^w;QtYf,@(Mq=p;$/QBIHuP&Hx.yinMo=!mWG+x(v(BgNO-eZ(6Bwdk-Y/Y5@z=5SjI-J[vUQld(:E$3??k4&S000NNDFOBX=rGa?X@a+4@jC6KPaumBenIgY,KvX%Q6viTcIAIYMPO,rX@aUq?:hZfgd6)%![F6m8l#_@XEC%zrNk%YLlHS-U./0dd-*#sA(ZCvC,-bH:5kmiwAkD4qTw6V4^?5pFRJL_NvhY#/*,4SMs7?L.t$RDNFRV;L(~7E9RXI0!~tY!aCGfgUnno!BC)LxZ~-(xd_ba3u]tJ.&@$SngX)ki1Yk),b1AJk6To%E-N..(9sGbDbxg]3CBv3..ae*TzdY)O:mMpimn/c0EYbGCUsDTEOv@IzreDTysv]O8A-yAb*_6,54_+2JWX&A?uSL1I.Ov8(V&c@16SgA&35gPJAPjqTb=AV1ScUbS:r6w)?GP,MyL~5u(~9Ofe!gJ2f9hC!2Cp::0f:HQ),7.rmYHctcSEDL4Z@=8X,L*2Z=#s6F/8Zf-nxgu1fvoFD!;U_!5A#T)Tt83BWwe)#wA$#6s92]7m7x)K~~BD9fbgPRp[bAL8.tjv-,Swk+-))?wkw;PSz6KCAk]]8_962/h~!DwMd-pk%),yabI0(UsBa0VIui)P_0U!PhUo)-#b,lr[TChc*vFX$yj1e2R*x*5H)-cj.ON%07kf/At*gd-Ye!7#F2qZ04@_#adOcZBLD?M-)XatLSQNb0:[+SFpP#E.Kx7/HIp7VLk#hEoMBq5AKbqSoKJai4^jA6)R.S)!;aVzqw*D~Fp.q=ON(f:eb8/G5*RV(Cc~Fw(kU)Co5k;2F~8#aHdla+k(J&Kg%,,.X1Fjw#:hx0g9(rZ(mE0VA[EdyngloYp#z0rQhIMekg1RJYOR8VO1[g(Xz2ic;s&Ke!Ew7=@tLJ7fMKJxTwU(tXB*=/SP?KBssa:D8X_rVf1[8Y7YLwHCOnhC6tN(Q)B/SZy?G/@pPR/O0E!ck4FZ1aXawJ3(GqBw@0H5nD1VRNLb~/gh?3tR.DOG!xU1q5BtsgWK:~**QxpG2cz]ltnfJccVeH8j$],XEo(dEawzI(Rf6V3]6Vz#eXW8@?F(Lo^MGyrSwsQ@QZOiB,H]VTJ?:K/_X*!(ftK3LjUG:aN0Ln4wTn:%VMrzz6G79yqfQ8P8?Rs@WI8Q[S]TU.1Nkq#MiAZ6z92Xb!Egipd(l;@!?sZn@6OF/!oFN)#iG:nFOxJ*mH8$Tabp+kh&VwY?/cyIk^L?^t/;tBa([g.wm;[Jz7T#g;.,8yEQNcY*Uz)Y,55!(H#t1eC4QU_-tsg.]gSsjZMh&N&3XI+fz6Kf*;4sgKO/+&46Irw6R,tZ*ZLe.ua^Kw!x7a*rgajl6Uz/#/%W5j0uhPT[*bBuGmkT]uE+]l6$W@kiRT3Jp3uQY4-Ben9+$/D97mYLTgheQ~Y^%6nbthJ^N&G1sm&!qoLNG?01u99-fc1(rzp2dP-8GA;C!557V061F/ueI2SJ]/.I_]rt-FqfViD4x=U2OjAI4KC6!f//7u11oQF?=koa9XlyCs7CRJuMJr86McGhzGya1xZBmO%$~pmppJ];[NdtH5cX1?4W]m9kSn[qVJx8v8(4HFm7o&Daj_$ZyUi.=#uof=zF?K8K7mH!f=0]b9I7fESqMjm$h46p6w260pH1H4!(c%AafJo$:Et00m2E0l)]Sal?3]fARtk~1XP~DlM$t4G/AUh;[sTL8l:DZ0008wz]Uq[0*ir+gUb~()JKPS0k&C728].NTEHfXJ:Udvi(A3Vei3aC[W;LU9j7t:QKo:w0HGYU0EmRFu_=,V+]RUlK-v=sW7*X!:yc&6nZUFhb@K^01T6MnD4-sPohCJuAQ0=PRX5Kc6$w2)3tk$&T-Q+^cy41fLz%QoQ@4/)paM%&U_Ry!8F4AFjy$/ey5WfL9&YwiIqsK#sq1g3*RR.Xg]o2k23YSDi$G@qs)HzjR$3Grr1vP^Z8.1i*)V.$a!WQa!36G!U)+Z:??1-Q15s8T6F(8BPDL+((79$)#hO^Tb6G_+RI_P/q1pxOga3?+$ffogr+EPB2E/3AMjhFu;5+RFbe,gIVQP%G;y,QkpblcG,wMNNw]0-m38Q.hJ1M&vg?dyz+2%M6NA.zdLmv^ZQz0B-EPa[FkhWqL1meIqD.p9MiAdpZtp(.zYY0^o-fk~hI7FTmEqX6=TQMMRNSpge@J9Ouc+$NsPT;&9#tPAr7@48nGwfgi+N4SkuTXkpw#~E_YeXSxQRsAmpU5$Ri4mVe?=b!dQh6F7,5p5tc)87gNFN~=gafriFjMwyAXA71[e6esh.lF/bEBypsS-o?6DF/:6#_UhDlt~BJ_vo%ar%mBY6mO-:c^aw0ofuL4M@SxvbB[KHE_]cVUU0VL8A~o+Z6D83rBDo0[Fk?oE7F%2Lc76plHRu+AXykdxZou0y2uU,$F.Km@87t2oPhC*,@XW2?3$3O3ncTKcw4B](Mmg76/.H?5[]1Al=U_l:Dg#0U;,=1@et.A_xk--q464lk3@BHS?Kj51)gZ%~k~#ww-rjPNykP2gJNmIX*VTGN8=qtWaQ)H*~%-f/#E=)sN/=1vL=~G%RqqC)oewW+/e[V6qr%O@P(5,%ka&E,V3L@9K)Sn_q%+)C#0&yX5fDF[iML&Bqyxa0Fy&F=XqSp+9(MPzG-xGC%Z1F&u(iNudpM)xd,Y.6U7^+1atPEn4rhN)QmO7ebuPA&PXKC/V%NVj!T]#MWTa9fiW7BlN4h!-km,;mv3K4inB0#2Op*c)XIIZo8_)qUMm,!q+]PJXKm33^@uSMw_cJ)HdTJf#4xMU/3I;:$00%8*q)qYw:.Wg=H^uAP.2qbx)P;4mcpKNG5&(@+x~U!hKxX$XoxPaDfI1R-B@k)b_2ndKu_4S9Vl+(O$;y4H!S)SR&+[/fog$O*#o6o7*JE-De2$0+#p(?5C*#8u!FD*vYHm%v?#A0Pr&8BSk&d8]Rt%PQpNS@l%s4fC^GQsS!hoZHx#FYws8OSY=YPk&,c*HTWPn]u+A:v=MOljS;fU.fVxFms3z&w_ZB0#CQCYRJ(+AO6I*60)Y[Bz;M-Lyu1ithO#qoo.bI)V;.TrWZ3/b^NFV=F.FTZJC(pVdXPZ;+,j8[NS*4SYB$Qwpe,2ib[k:P9HPu;l-TR)5o#qiWn/d)3D$gOlD!$zb3iJCUIW6=w@=zg(y[UALpMo^BBew~Q&uIfptO[qbU-9s%6.+ug]_[soR*;^UTm4Vd9OP*w5VjY]%[P+tO,cjta2DbR2Fb56h%6-;SzyRJ:NIPR@7ZhG-B-Ni/G&Op,$7OrWrO8I%BJaTwbR9)&*GL;1%sUKyZBoKMKY;n+Jg8(3xP(2-0PqNT*_@s7,iLXMwEw#n(?OgD^0B20qobbME]B/bH^St1LI~.l*;4t+wG)ln;*]2t.:lavgGImH7s4WH.Pal4CJuq)]dVg+dG]E2tE@ljts#+u1KaCpRzY1$u7_hoqA@;fK6bJUrS_.j?,FstAZ(jbGY]@~QGFPvVI8s3)w6f:maK&pEM~:OMq-BuV2.T!4efmnoisl&e)foC^aOZ=!^yW%sun1H!:-]rCsv&&1M;4C7sneL7,r)/Y/7$mFkm$Ey7I)Z%Z6/lQrySJE?@bMHjwfltRz#0Ov0/sToI3nG/=B&gSkIeCVClz,3OOiGL*W*#]Ihc7SE]&+#Sdti/hr#7i_cqI2Dj4ElzuV1C,j+mKb1gacu#l67v8Vl%lPsmYp84;pKVx*XX!!(y*R]j_F[N;[P0D-mCH=L1AH-.7Q(CmQE#5C,SL$yvLlyrmFnQ(Svi:LSF%0vyYoGdcaIV)aK=eP_MFcBAdBd-vVfa?x,FEgC@00^gQ&=+/F#jn4xoSd)XCQyWMF-7%/f/27(CXh;9W:(afjZwjik$723g/U2ls?sElL3CW40i@)OiO#jU+_52/0s$M4vQRW&z2G^kavIE!MMEwLZw2bclDklzHsaCYXbyZekwQ6dSqiPva%mSN4](5Qy!#Xl/b1v3U.:WaG]F6GVne85TcCFl=FG~AQJ-GSrzU**EyiBZDAx:MlGTUj7szsc.m/!!GFYdrO.9QOyIOq:k8L?wWdV&VSzihHQoX6)uj!OUZi.g%lNfZ#[VK^]!6^3;iqTnt$.YX5zxo~Jt]I@yN+$oArXe$2LKGxSs#x$eODJcs1fx=nb-tj&+Zp?=aYK2WZ=6a0Sv7YLbQ2]NP:f1L1!D~K=kC@GKo$4,J#APB?X*P0=_vO+hH@d%99Lijd2C[Hi0()jffQ)qK);V2OFd;ps&f*?O:o,.l#@C/1YJi~CKpJ(poL&#le7HKNQlX=ax(vvU!TLb02qaiI6GhfFi/(oGp,y[i.2eaQ(%sXpEMuYxl/(W0Jy_:V2DFDvEzU9KYIxCQUd$%2DkTpW)cfhGQ8mba!bPp:!ue0#6GzvIX7dy0u3h_3s6lfuHac9YCG!q9K@?w01yirxP+qs&IN^~vH~r6e#/l_X$_IHz:kjEr9:;y!CNK$o-2ZcSbxkux::8_bBzgdwu.36Hr~E)03AyPau&k6wpU3V7YnJO%zu[Uf(Hsjf2ig)$uSx%pZz0n[%Ff6!KHc9*V5D7/&0P.bb)R&&jKtv&z,[.DKY!AA99FCo_dtGXd+lO0mKJ#nde*BNx]^to,9$^yw2yJ#h%oszU.gbRrw3g.xG;hCmBKAQ1~j$PT&LfHA4Uv!Hm4P:RkzvWNXOY;?(^l(T5j#&uLf1;q/:xiCm6Ah~937B&UE5gwx_tNxM;G+chO].4BIH4KqjQcVW#c1=h^=I4+JS-#vJ_au=a21tNloJiUD=TiX_VO(5l:&**AEa7VTwSK01K*4HZ7hVIq?BBU/o#)v!WX$oo?:_/0CF.1nJFS2MWe4_uD@A!1Y&3i3!:Sv!vRWrt1M7J9JfV-BgIq!VO17VEI7WG=z2N!,^u)tD_,)HFLQl//5NRKufG#^@W;9zi@zAsY@CgNh7E2)Yq9TEJ(qeNoOanrf1AN(cVopJEgfw6:8M#(9M=BJG_uMqxXvf#0uo/PB-&(eVV*MqlZDa;)zWBH3t+EPhOM(45$n5:b+y]eBTL*bUGu_l[y]gJ=j0dw@v&+]oj+5]1VD,6I_/belgKmzfqVlgsH6S0Cs04@9bK$!y/=qqziAtVXb&~#fzV,Sn9jET=5bgnP_0x8ipVG#GJW:3/s!X%hA,aZjFSQFw9pf1M&01;E]77]7P#//r6k_9$X5DLW~9_pwLIQYuQjFajGxrhXCkx$%!oMuyMU9V$Pa0Gl]Lv2/^#UlWWaQK3Q@Bgu%,o/ofvS&vF5:hVa8V1M57V!f7Za,_3g0av6nAe5KbWJsOv*e;J[(qLotYWybv[XXQR~$*oNt]gRZZW8R!0RKwiR.CL3jRy.AjXg8%ZU&G5H:&uW?G?uq$)VBYVasQk=nI$3YL%sY+@cb8f+T,u;y7:p*!8AVRe_,h$Ji*LTvDDB(Cmi=8BnX$mL_X0r(w+!oebBH8[1ThD#T~/hFoQ(?o~=Sm7WT?b!J~i.RheW0dxFr!1o(/wc+(P#PHQ=(;myktx*&Cj[_B9V3#[U#ZibD2y+h$x^iFx9_*KT)jNiLUngW+PO.]6_MM_%?mz82o973bG1kTqaH$h@wYG)M,O*i)l5(zNxs+Vm.VW%fhN%tL4;ErI2]Ax=IB?;68ood@Q#tBDyLptA.uV_u.3biN[K!tCawIOL=TKLw.=VB,xr1MwLq,;w4VTllqEx=eZpPe)WKfM@-oTgD/qE,DPY&~*z6qga7YGf3_[GE&nS[FA$Y2H6OgtpmC(^R/)]RVpCw!Ln/tK]J8iG;^N1+,APO:n4uJ/yueF;EA6EM2jDP/w%e&Du1%,l&r=&.99c7#-Flw;MspckCP=GAtwvT@lPlc]uk%P5u*Qu=r4=Y?=YXXyipwjoB/CVQ^@IPfW2&RnWyL;*QSG6.+,O@px=lw2CAu=erD8b2L6$[SdlAwBW)8BhJH_7VYrgSl%*Z:CHL6Iz;,S1#9*[lyuE6CjVE7IaH@_]H~^Nrs#LbDPdxFeHH6J^5f]wP$x!E:hq1P]Bpufo@^#fle88?!;uDl]C:!_v;:OH7h]E_qkXT,*tgSu)RyP]_@B]A[LR1(*)IY1@FIGLoFMDJWu#s6NOc28Pee3~/a.cY^mQ0EZB(5v6phG.4+TUn:P0X2$CN!~FeIdG,L&kdLU&+95NeQ$R~ei~nQfIekZe.xu_Z2-i7hknN86IA8ETlk$DUP(qUY(]0~=quWrh5BvO?uqqMR]x7gvr%o;ejU9(yIQ;^fCO*6s3F2!z!?#r8L]uoiO))L70y:&Rq+1UUf:ZxZAzHn@r$FWWEjlL01cK/~eqrc9uf]W2m~soy=L)JIvQJC.7^9Ylkf?4@J3sHR!]K(*FI=ndIMIx3SXx[Q9k~naT/a]t-KWfG/Z+)!p.Df^K%?lMX5&$_%paunqF-#,uSdnZhis7e,,%@r*0tjh/7@JCM7O3-w;v~9h%V~BKKCJ2@RoFSO3w%ZoK+S-[Tg$ZABm+Oa~I.cf?J;GGT~MWS*P68uYGr7d3SO&!~Pzdtg,R:hrV23[vKDShdzIWa/ocrfU0_#lI[P~cYzj!f[5.6GvP]3y/Qi+s1yG-T2/)LNwXE&$_OXPE,#v?e@m=j=oy-kSG]ndZSe&:/_![RSE.U5XMp##F[P(^we$-ZMiENQ2l=,8#o_E@3;J-!!l37a6aRBdS4@sxwuqh3RM%RWXRw~!#hOM@7w1S/&SpCwbuMwCL!!NH:H1=syH;Tx*LCfo85m(x8VGKS3fPG.e3.((uXq+U(,A_midS@DK/fP~mZ$~UkOVF$b#;bhYkrs:JI=W6+M(-w9lLcw-.1&*:^Drl1ZooEj3*WGE^b!v%&]a+=Att_dTGpF*!ChM(l9,?*!.PbIpP^2%F_n;3.]gbjm6=h0;;~6:U9q#mScCsHU^.a+-_?S-D7pY8ZZIX9tdiS3fPG.c$oV#uY49U*A+wqj#F@9MDSP~mZ$-UlmIR$b#e1dYkr&@Kg$W6+M(-!9lLQs/Czf./vc?d0BRQIEKe/*ttsdg@H01*lu*K45[yshNKQ8m(d:Z&Y!-oZn(#,*SLvjRePRT!kSYarPLGLxy9;qGk20tEe!j_Wq)KWZ2=GUvl1KaUv,_SlkUY;o[9#yT86AO~z6iC5A^Bx~N*G*@h=5:FHiz;cF=0+xo./8Gi?SkawqTzVx.ku;VBW40JF65aB;D-~6[hv)=..:+duw#+Tsl*f0Kx$76.H,32nM0*Q#eC80KlBWz!1]ABYI5OBU]^punhs3QYjfEcH?)Bf#8#12,aAS.K?ef0Kg5;+W,InJ?E3::]od_70NB6bNVBM)$y-qiYl~#th#(PLK(0K9,Sz=EK;T]ztO/9OHPQLJxGy~WC3#E&Vy2QAWBimWnYG-5e;nMu?Jk/rYoZ8wE/xXGyRLK?0F*pz#0)[koy1tMq[kaU0Pol%y:1Fv@L6jSLlyapJl,86?/0#%nSA=we[zv9$3s:r-+B]k7k!E6GMf,P5!Mng?wP2JaM!YI6?8qW_m0yP7b&Uz$LK)Gg4#.Md=lmSj4TR.yCx~IvSEyClsG$1%2c[l,fy_n@l+VY)JD&VYY]&.WAlVa%#H/(yr;?o/Qzr2h(V9hDo]O3v%OQ/]x[mfeD8iaE:!3-5jx9+xm5g?M@Ujr?lHg5jhKbta.L+7.Q2z@,+7O(X)n+/?1LysnRE;z2SM6%&zv5c)9Y$8g@;9J,]x[rnbat)gy]-g]Vbh,9MMmEIiaum0va-F_+vSCYV&3D7[497yQsD:wM)y#^)Vo)T$QeSdFFT-zPM5o~e^RY!CDU;bLQdPk~VNfCB#PPoQ/20kISv5~bh+8;:c2bUUUvJ10~[+#of$?2#%maffas-o7ls2ZutXv?3zeB6:v1Dy%bsf]#MMI[Ml(5[$5&d@%*4ule#Fb0k:/60;ALC1fq+kheT6@h:3SkPbG)tp~iyy=)!t0=T@E*h2:#UCpL=zyxuUvsrfdevh;CXj9$,Ofx=OLSoQ9pgS2!xG5,27UL^40Ua%E*8B/E:ku8%;KG))TxlYuA)+t.2e!%YzyP=ti4K7z24T-YG6C4qb0nSR#CG?)n!W%FjZ!NRq(A?6/CQesmdd0~.s1Mh04awd=K.j:Lk@zEI2k-S09xh8Fq0NeKfo2b@~I=co555NV#!D(q0xW=YLTZz%-T.cjQ)?fPb7d&0/dEi=+L8#07u*oXYod$=;l-LhUI8o,J#yy=8e@28)$ZyWuly[M7SE1=?hG1U4p(bo#EsT3:Zj?[r;eBU;5^)2!ZWq3I[h;g;PfCARN9P)pw%mgvbHHuN-9v1]bE7iZpS0fx,Yc/&/wGoYzrl2*5&3bN@O;bbuA9^ExqbpKyktqV_9#0MJ:;LMMmy8+2W(iPp0!7YZgJ)XSl24;t.YfDA1ESm+U5kxY$aLXHR-58Gya,VwY0NyvZmPYVJCEGhk:QPSO~chU.Z,HLtmcNIVH=mzzU=2YR=y:dA^$mKz=k~dHCa*.P#2FD9M+Wj_ClgK/4tlX$T5CjN]mkNnx=OoZR(wME9:Zb.=2wN@d^Np*Mmy8&YEGce)rYxDOR8E;:S[3KGq!F]xFiMItg=Z:*948;C)O#MCz4i;w!N.6qNkMTf0D_iacP,,btK?..fF(]L*X^%vw!VD03;KjY=bGA..AkIide0,1*S?7^@&B!]i6^~5frbRalpX[%R*p445ABxlaGS,XQB7?$$bZMoOh87;yE5Isx6ILiUkGD]ndH-j7KhA]^H^p$.$N1IZW-!fX%vyDU-+k8AlNu?U@_e7W-iAEjfjPgHiu/:VX7HtK3lAz36opu=BhWHSK&+vI7!uOonY(&=^K.=ymotMtU;YY0:u$jxJ95sRA*A(ryCPXTS-PN6U*Jw8%KtF?#vGYz+,cvMgv?CicvdA]_:SvKp*m;qh7t;QLJ6&CAV+bcoaYllVNq9d4-aSK)GWgE,&C=D8Jy!rc&3rJRay!AnSV4#8D1zJe[-aB+-3IIH1/$qF?#1TciB^UZjnOltfbPQTEYnZv&n*g4GE9j9=]~5C8)D29pWp-)uQ!0(t/!@u4YpkbXourwq&hTE5*V/0MjGyRXX4@kb.B?fpXP)_xFDgWbe*r!CnWdw?hPmOF9/UcQ!6kJgfXM*-$n/$R5h$/)7D+2[V10Gzqp0r&wzG%~=zAS^xHd&Z_rg1qmWiR/Iap:#ooKtPv_ZT1x17Qj#,8L_~ycEA7tAG9/NGNr^,L=C(qcqTUF7ZiXsSt(H]1*[&Vc@ayk?TVchW62M~d:EBmFwh,jo2iKC8UYkJ1dK^+HcFvrV85]04UDh1x&Nt98I/q83wTX3?;W7,M:Caq(qIBZjxZb0cNyDKw[@6-35k_J;Z?=4[dLa;Qc3,K018S!WJwJi0LnwE)OJ8/:fU-08fJ^lelR%sdbM6DC29I$oS1^GtXw/RSxpCd044aE2I?2MH:wgHltlv:P=l6mOd$Y9I7][/Ov/Sh(oRv6To6W5vuH7[v:J,,7f;V.pMHddcV+-eHDFe84RL*S1VkL#HB9KEk?w/gZsAOK3o6$V0TQ,REUbJ00UGn+EjUd+7bXcFu+$%Di0w0W.7=]_DBI:R+-N9w@_5viIKo+2kG4h~9~;FDEvDP_W)K)oaMO0p.80uAvPXi)&WJc1gSnlYjw;%@@1&Qo02.22"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0261Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0261Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0261Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0261 : Input :=
  mkInput 87 0 .bound
    (827985015729098175392987729092878355650045961659097 / 4464285674107142946428571375000000000000000000000000)
    half0261Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0262Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0262Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0262Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0262 : Input :=
  mkInput 87 1 .bound
    (24529188479579421736298788702824876297793179795228796796402904062192637671 /
      142406458907531062689484463121045195190742347607500000000000000000000000000)
    half0262Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0263Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0263Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0263Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0263 : Input :=
  mkInput 87 2 .bound
    (817785709328265529471104179977899330130857019994285815251198624043556357 / 4944668741735063183848344708713162947840419488750000000000000000000000000)
    half0263Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0264Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0264Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0264Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0264 : Input :=
  mkInput 88 0 .bound
    (50788239885117104047327722868862239642018142538931 / 249999997250000009499999990000000000000000000000000)
    half0264Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0265Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0265Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0265Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0265 : Input :=
  mkInput 88 1 .bound
    (44437584853841365186425547257359887804585278666076892049525102867328545397059371526853 /
      270360794453716485345152380185114706763686966225640243668597500000000000000000000000000)
    half0265Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0266Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0266Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0266Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0266 : Input :=
  mkInput 88 2 .bound
    (803512998716277353198372362825558288654079838182801145572931670638370642436521 /
      5407215910703193360530252899672988016575244037988415000000000000000000000000000)
    half0266Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0267Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0267Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0267Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0267 : Input :=
  mkInput 89 0 .bound
    (105527391919819601578503575530268960775086809545736107 / 500000000499999995499999995500000000000000000000000000)
    half0267Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0268Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0268Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0268Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0268 : Input :=
  mkInput 89 1 .bound
    (1248837060931188351277934158994649710269158499013719087476730287297669459741 /
      8055159900208533777966888019205539020285274886893250000000000000000000000000)
    half0268Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0269Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0269Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0269Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0269 : Input :=
  mkInput 89 2 .bound
    (966979417793018298761055052129840247478743566518522682705869535670303477043 /
      7090218835044958852118766363194357560999741804480015625000000000000000000000)
    half0269Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0270Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0270Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0270Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0270 : Input :=
  mkInput 90 0 .bound
    (12739317967036294278726086501936287253274509 / 62499999625000000500000000000000000000000000)
    half0270Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0271Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0271Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0271Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0271 : Input :=
  mkInput 90 1 .bound
    (90894843023025025490171857726637486760891972920924881520396729592870987776029 /
      540721589988876150668057061706343536940061006331402500000000000000000000000000)
    half0271Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0272Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0272Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0272Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0272 : Input :=
  mkInput 90 2 .bound
    (347826767160965835131711368970575812225923109040165749322563813584812960762044911491559 /
      2162886357792618247042496381367246055135726988019542712011585000000000000000000000000000)
    half0272Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0273Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0273Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0273Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0273 : Input :=
  mkInput 91 0 .bound
    (1051803242431145477537917765928470184267843 / 4999999955000000100000000000000000000000000)
    half0273Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0274Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0274Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0274Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0274 : Input :=
  mkInput 91 1 .bound
    (166501863766448446136742046193057845061923705792471093517880139734943321556350747574851 /
      1047170790168621752217023615903806400127245953207379705888367500000000000000000000000000)
    half0274Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0275Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0275Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0275Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0275 : Input :=
  mkInput 91 2 .bound
    (42655298871263749895168894970272888999265726076177963353495755572501139994301 /
      283608753969015862589999888213023312551285307393066875000000000000000000000000)
    half0275Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0276Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0276Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0276Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0276 : Input :=
  mkInput 92 0 .bound
    (620479198950285658301350571446889662019197 / 3124999981250000025000000000000000000000000)
    half0276Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0261, half0261Geometry⟩,
  ⟨half0262, half0262Geometry⟩,
  ⟨half0263, half0263Geometry⟩,
  ⟨half0264, half0264Geometry⟩,
  ⟨half0265, half0265Geometry⟩,
  ⟨half0266, half0266Geometry⟩,
  ⟨half0267, half0267Geometry⟩,
  ⟨half0268, half0268Geometry⟩,
  ⟨half0269, half0269Geometry⟩,
  ⟨half0270, half0270Geometry⟩,
  ⟨half0271, half0271Geometry⟩,
  ⟨half0272, half0272Geometry⟩,
  ⟨half0273, half0273Geometry⟩,
  ⟨half0274, half0274Geometry⟩,
  ⟨half0275, half0275Geometry⟩,
  ⟨half0276, half0276Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0261_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0261, half0261Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0261_check : half0261.check = true := half0261_accepted.1
theorem half0261_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0261Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0261Rows = true := half0261_accepted.2.1
theorem half0261_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0261Geometry half0261 = true := half0261_accepted.2.2.1
theorem half0261_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0261Geometry = true := half0261_accepted.2.2.2.1
theorem half0261_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0261 = true := half0261_accepted.2.2.2.2
theorem half0261_source_rows : half0261Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0261Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0261_source_check

private theorem half0262_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0262, half0262Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0262_check : half0262.check = true := half0262_accepted.1
theorem half0262_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0262Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0262Rows = true := half0262_accepted.2.1
theorem half0262_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0262Geometry half0262 = true := half0262_accepted.2.2.1
theorem half0262_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0262Geometry = true := half0262_accepted.2.2.2.1
theorem half0262_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0262 = true := half0262_accepted.2.2.2.2
theorem half0262_source_rows : half0262Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0262Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0262_source_check

private theorem half0263_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0263, half0263Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0263_check : half0263.check = true := half0263_accepted.1
theorem half0263_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0263Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0263Rows = true := half0263_accepted.2.1
theorem half0263_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0263Geometry half0263 = true := half0263_accepted.2.2.1
theorem half0263_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0263Geometry = true := half0263_accepted.2.2.2.1
theorem half0263_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0263 = true := half0263_accepted.2.2.2.2
theorem half0263_source_rows : half0263Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0263Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0263_source_check

private theorem half0264_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0264, half0264Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0264_check : half0264.check = true := half0264_accepted.1
theorem half0264_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0264Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0264Rows = true := half0264_accepted.2.1
theorem half0264_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0264Geometry half0264 = true := half0264_accepted.2.2.1
theorem half0264_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0264Geometry = true := half0264_accepted.2.2.2.1
theorem half0264_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0264 = true := half0264_accepted.2.2.2.2
theorem half0264_source_rows : half0264Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0264Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0264_source_check

private theorem half0265_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0265, half0265Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0265_check : half0265.check = true := half0265_accepted.1
theorem half0265_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0265Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0265Rows = true := half0265_accepted.2.1
theorem half0265_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0265Geometry half0265 = true := half0265_accepted.2.2.1
theorem half0265_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0265Geometry = true := half0265_accepted.2.2.2.1
theorem half0265_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0265 = true := half0265_accepted.2.2.2.2
theorem half0265_source_rows : half0265Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0265Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0265_source_check

private theorem half0266_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0266, half0266Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0266_check : half0266.check = true := half0266_accepted.1
theorem half0266_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0266Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0266Rows = true := half0266_accepted.2.1
theorem half0266_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0266Geometry half0266 = true := half0266_accepted.2.2.1
theorem half0266_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0266Geometry = true := half0266_accepted.2.2.2.1
theorem half0266_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0266 = true := half0266_accepted.2.2.2.2
theorem half0266_source_rows : half0266Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0266Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0266_source_check

private theorem half0267_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0267, half0267Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0267_check : half0267.check = true := half0267_accepted.1
theorem half0267_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0267Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0267Rows = true := half0267_accepted.2.1
theorem half0267_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0267Geometry half0267 = true := half0267_accepted.2.2.1
theorem half0267_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0267Geometry = true := half0267_accepted.2.2.2.1
theorem half0267_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0267 = true := half0267_accepted.2.2.2.2
theorem half0267_source_rows : half0267Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0267Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0267_source_check

private theorem half0268_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0268, half0268Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0268_check : half0268.check = true := half0268_accepted.1
theorem half0268_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0268Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0268Rows = true := half0268_accepted.2.1
theorem half0268_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0268Geometry half0268 = true := half0268_accepted.2.2.1
theorem half0268_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0268Geometry = true := half0268_accepted.2.2.2.1
theorem half0268_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0268 = true := half0268_accepted.2.2.2.2
theorem half0268_source_rows : half0268Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0268Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0268_source_check

private theorem half0269_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0269, half0269Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0269_check : half0269.check = true := half0269_accepted.1
theorem half0269_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0269Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0269Rows = true := half0269_accepted.2.1
theorem half0269_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0269Geometry half0269 = true := half0269_accepted.2.2.1
theorem half0269_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0269Geometry = true := half0269_accepted.2.2.2.1
theorem half0269_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0269 = true := half0269_accepted.2.2.2.2
theorem half0269_source_rows : half0269Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0269Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0269_source_check

private theorem half0270_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0270, half0270Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0270_check : half0270.check = true := half0270_accepted.1
theorem half0270_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0270Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0270Rows = true := half0270_accepted.2.1
theorem half0270_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0270Geometry half0270 = true := half0270_accepted.2.2.1
theorem half0270_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0270Geometry = true := half0270_accepted.2.2.2.1
theorem half0270_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0270 = true := half0270_accepted.2.2.2.2
theorem half0270_source_rows : half0270Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0270Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0270_source_check

private theorem half0271_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0271, half0271Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0271_check : half0271.check = true := half0271_accepted.1
theorem half0271_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0271Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0271Rows = true := half0271_accepted.2.1
theorem half0271_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0271Geometry half0271 = true := half0271_accepted.2.2.1
theorem half0271_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0271Geometry = true := half0271_accepted.2.2.2.1
theorem half0271_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0271 = true := half0271_accepted.2.2.2.2
theorem half0271_source_rows : half0271Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0271Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0271_source_check

private theorem half0272_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0272, half0272Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0272_check : half0272.check = true := half0272_accepted.1
theorem half0272_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0272Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0272Rows = true := half0272_accepted.2.1
theorem half0272_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0272Geometry half0272 = true := half0272_accepted.2.2.1
theorem half0272_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0272Geometry = true := half0272_accepted.2.2.2.1
theorem half0272_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0272 = true := half0272_accepted.2.2.2.2
theorem half0272_source_rows : half0272Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0272Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0272_source_check

private theorem half0273_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0273, half0273Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0273_check : half0273.check = true := half0273_accepted.1
theorem half0273_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0273Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0273Rows = true := half0273_accepted.2.1
theorem half0273_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0273Geometry half0273 = true := half0273_accepted.2.2.1
theorem half0273_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0273Geometry = true := half0273_accepted.2.2.2.1
theorem half0273_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0273 = true := half0273_accepted.2.2.2.2
theorem half0273_source_rows : half0273Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0273Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0273_source_check

private theorem half0274_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0274, half0274Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0274_check : half0274.check = true := half0274_accepted.1
theorem half0274_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0274Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0274Rows = true := half0274_accepted.2.1
theorem half0274_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0274Geometry half0274 = true := half0274_accepted.2.2.1
theorem half0274_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0274Geometry = true := half0274_accepted.2.2.2.1
theorem half0274_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0274 = true := half0274_accepted.2.2.2.2
theorem half0274_source_rows : half0274Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0274Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0274_source_check

private theorem half0275_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0275, half0275Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0275_check : half0275.check = true := half0275_accepted.1
theorem half0275_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0275Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0275Rows = true := half0275_accepted.2.1
theorem half0275_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0275Geometry half0275 = true := half0275_accepted.2.2.1
theorem half0275_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0275Geometry = true := half0275_accepted.2.2.2.1
theorem half0275_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0275 = true := half0275_accepted.2.2.2.2
theorem half0275_source_rows : half0275Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0275Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0275_source_check

private theorem half0276_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0276, half0276Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0276_check : half0276.check = true := half0276_accepted.1
theorem half0276_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0276Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0276Rows = true := half0276_accepted.2.1
theorem half0276_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0276Geometry half0276 = true := half0276_accepted.2.2.1
theorem half0276_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0276Geometry = true := half0276_accepted.2.2.2.1
theorem half0276_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0276 = true := half0276_accepted.2.2.2.2
theorem half0276_source_rows : half0276Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0276Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0276_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0261_check, half0262_check, half0263_check, half0264_check, half0265_check, half0266_check, half0267_check, half0268_check, half0269_check,
    half0270_check, half0271_check, half0272_check, half0273_check, half0274_check, half0275_check, half0276_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block015
