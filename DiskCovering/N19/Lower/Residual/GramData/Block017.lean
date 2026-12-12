module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block017
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨6390, r"4FOX@2k0?O)~J9Dlz.1hfCJp;0q(WRcbesZzTSv]&9cA&lIVatuY[am*TR5biL[((/GmYV:*0VM#M*!t1@A&H9~:A6MKn^:26IPL(@RTe84G]@1Z]8t0H7[aUnz1x3xEK,#c%)/kS+iVg1SHfIPvWg3AM4n978;MQY6EVF=Lpk;4/Sy7-~RzW1S)ai]erwvCFY+Xi9].OnGC1uN+0MBe+)_E*!1?]Q,_[-NB=;l.AJ,:~*SaJ$Xo&03)RuQGt^N1^mqZ!yY&R9Em?z/CXeqe:OaRc.$!1;-)yeMx8Oq9X-eV),t0=K2QK%1=DFm0y!xF2hX)2;GPQpIo#Gy;f;:gkP9(=7rr1.fB[;a]MhqK.M%a@HIx0Z-v~m+01/];UiCj(N@NK+F~-HVqyRfLG/K%/hLZtI0,RtwkB9@fzyjU][q3t,WA[.aY-18#9DAC].i]K3d[y@)f+irTUyuN:*8nZxo!ul(OjB+dnmm+I#c:W&D5u2q9afVmS@cZ;z]@%PI7lY.pk:yjK[cFUB!K~T*]%y-0R_a%chS:9U~@2zGT[2if([6$cT)erfHjO^mJpb.yPF2t@JR$90XJV.]^8stWCDPeDO&12sZd7@%sqdhwN~v/O&^vuJ6Z_7.TShD7)g98/l%4!0huXyg9V&U$0:0a$2U_11QuIYB_j)@KZ7Pm#l,MWq:]r01cnO9FTtoz4gJKAN5V(EHCFD8x;:*~ui+:;tFw^WM1$)M@?D120IHQHz!3wf#%Pg5$q1l^=*0c^L/L80/vVAQ9nA;x0(O5Dm?xKGdDv)_sIq8RSv6iIr~A2ZO~VjD(we)ISlZ%ma9&l@q+x6v[ig(.o;,;Kpatyre!z[KZJ.85yV,&HMG(/$z;w83y=,tEPgDJMH@9Db7+v&6iFC^o8aO8da!nRokC(HuA0qN&6Ogz6.#fIm:l=rt.o24wc3%Wp6fdLA^9:_[[(y,Qu?DxUm,3k4ZKzy_nS!ip,VS705sV25!u^E!Rq%.9MUTb%D.xlW4F+mhhIF(J6cL,y?^-x9NB^SQYC-GCIw@gg@c9b:-Ba5ep5iu:[60[X!cBkxC=z@TMLbzT3I)d[?k4TxyG1yXX],~l+&p3[0qaQ,vKGJqP2eL0v$haB?R8J:Z[9#(GK#9R]Nh4JMkGJ~aO-/KUxI^^BGH&v9M(MJFPHKhZrfKt9*8%w+:ZjK&aiWPrC9w60V*Vb$9HywU*~cgoP^yT)-Lt.t,ma1P7cmsMag^k*,+6s&@3JLe19@q.3pm5Q+*T=$_S1gP:EV.sN6CopG_mI-)hn@0S%w-(QN5?DA5(7S7RSqgu,*KsQrU#9h,kGqG4qZSU@wcNh-lU+~U,3L$JXe5^b4]3~1ctvLE-HylZEJpZsZm3LebZZBl_m-Z/r[ECN?qc.+Y$4(;f#qA~pjR:Pn=.l)Wfw.jD7p(As&z@bCB9RXed0G=yxeBR8CEB8c8$+etTVcx~2@QV)coD7(d:97;.Is_7/5EXEeB(wNJ%nt9jyVqd,(N--oNp@n^6$PjS3iHAt:Fj3@YB1x%ULbC?4F_,/&X9zq@T7!~oR4]_mG-rh&zCqX0t4jCOYci0U2;KkgIUJ7#c=S5(jWixI?pL-JgbB9-Tf[doW=A7kF)?fpsi&nsAg/]f^*[g^N3SoEn#v0Ait$D)Jz$2bPwu5KbcX(AOGzGpVSl]e)o7.(3T#(L:wwpiKu630fWoOblxsa5~W.BULpeaV*ZJ66j=@V9,v!hp08xT+FxcJZu2)BloBZeCssJtzuQ/^U~pS2(NykCyE)+stA(zgu/bC;j]F)A@0pgXd%S.3e_/j3BtG]Bm56!yD(Zgco(j%T@&?xK8Q-)Eg!N_Szcc.i+4CMd?k5s2dIm[U?3vOVnI~iL67iS1@.#!6ReLc+Pwst#FVdI6y.CLHuI;~lNh&ukIF6LjKdTA_]p#llM!-DMo4j)ExUxq-!Y=]_)7,!oH8hHV0mL]HfvdWeA-HbHOM0W;af&RTn;i90&Yso8+/:,ec;bXp$gt#McfHyg@n9$J4^LA2+bhu24Z$YEH5o-V]OfNJeXMbKC577]Ch,8+ljJg!I5)z(5j5Je#H*9dnB7HvuiJ2/kN=~_Y2JoWy0YIZVT_&)RY?8AA4K&O6,oLyrrGqMQfcza2uj!^23ps~H$]V?XYk!wInp7.ijf9oCQQ6b+DYqtFo(%]v)@fZ1O;dyjsyUh=cet-5Kk1meQS?20l@6cph3lU*1?V-f~j_b00t3lATUW@x?VxX5,Ti15PW$[.f98jU?3znwg3PCAtJ+L1/54;Le;gLy*:@6?/wKAc2.]]0G]3C5@&UWLVr$#nIY4nBbRIuoO#/~R4zxSmv1DD@tGP*!t%WEzcg7jcZQ+0OFyz+$b(Boh=O9sfM1W[0002Hq3D8EJc#rSg._g-T@$d9z4!X7d.+12p0(/zjqt6Lh[cqA*~5:pGsn-tf!z!OOH]=/cQlHB=]*sDfk^#Maaj##9bgUvInWG_UL6_yX$aXA@;)Gd.GWQ_]K*S:KTsN9JsL/?!U1oM2lWQ7tS~$NztI4Em.bGa@pmk13WfknItuLA]Mg5n5GU8bDp&yVdML_,GUx[Vc.qepx;1-,J/fwbd3H&I^E^!KIn3#?gR.f@j^O=3]OA$:89d[hxPs!HPZRZJWXR7IT0Vwd8#:S=Z2$wFDaTUUAhQf0!a^/hk_g[0Gsr1~Vq=)X5%w3mb.nf7h65ONY5W6:UZv=~+yl7p96JU%^1ZnB]bp_)ad3.h7b4NN*M]HwYTKuYlC~NU0fWF7-d..G,B#KZ8!ro?dirYM0#k7BY7c&+aRG@gd)Er/n71C+)]/PEY@*U)-?eYZ,j%]N&:i:+a3:op-s!tg0wQI2z%l;X@/-]7I/uibWfv$nYU]nt,8*?i9pf4HF#rfSh=B].FJK@yN=L[+[hsWXf&6kVzEj0QkQS*W3JIh:O:[I*ZqgH3]3rljw,2+t!=meSrr=E.JJ/*w4H9w2myAMyQ/B4RJ(d3!/rAk@q$jePC-+.L!CgpP.8h6fP=p*96^Q6T4xl!fdmQ.M@5n~.wa9GqAh,Y&0p0)u4p31=Kmza%gkLFIdq]u)fSx4BfFowQWF!ND2O9w0qnc49lt~q/nW&QRF~GtY#/:h;K--3@0KQ~iyOBP)4!10Ed1Hv?97/&/-hp/hLX~McH=a99YR)8_#]t#Ja4?zQ7RM=N8=a5YAzj1)&k&H^M-atVl(EK96tY(Wc/A?RtN-T2IH(]2q]kU1c8Cx=9Ed$TfCI5p0&E~bKZpTgEBqj&ykwvN3zm/^@aWWHNI3^l03!@[fC?)zAOdZ4i(WXdwm5(Q$3vGLqn7]@LsX~r&3N.P0PFw)057VLDr1V$2XFv(kqbw_QeatxSHu%:m:*&$1+)n7,^lNDz!!vj,+.l10k4QKfHF4H4S3?N*x~;h@cd9xHd3ZIOm-:vNdOeZu?.9E$=C?TA@6!,/z+_s+aMh-HSQFv]k?ThjdtT522sx1LNVtC$CE3Gb.$S/RGWutril^(kucR%q3qDpC?01QgP4a]fS^)D1p*Bb1[ur?kYvO]K,^9kU~f?N0tdpHfddmrT6&C(dfp5p0M;xkh/B(Zl/P;o1ctUyav10eEKEIU2yxVaxC0K5Nnp09rn7s@fT71W%^]hRpowFX3ll1aWGqZeBwC^Toj~,.5X1fb,glvJyP[C6BIpI%AgUHPzl@?Q^G1S0SWZL!?HL-C0-^(~Y]pGXg)!2U9zp@45p)0loYoK!5PHuG1OMelU@_h7nYhWvIV~*HcM60o#BV#CCCq[2(:]&Bj)nsCLI42_RiIdwXRp*@4u&6X5*tvRwKuD^^NMQ7ILO3=dda@BBC/)Ob9W~1pcr;M:[RN~is9joAmBqpi]RFRNc0~XlNDrIC7GkCg9v%OT81!HEC?(Dn4%=.ic$#%Sr_3sO/s2TQHw%4lm7jr9baKF;@Fn[$9nvIlg^7H(G)=RhILwtGE5-S=:R;rbK]M#4vGprJ3EL0%E=15]&#T?7zok,cplV18iVIiVyKTvw/i)wWe+o;P]Ind92?~&1ut$BoGI%lEH$!nbD6[_1;_s+A+PI@bpL.N1lh.C?oB&m&M?2E[9D[9k/)2K+Hfq%SB1J;j*$rH=WSf/X7M8xcuEVr]Fl!lfSrAW(@s^!n]~?F9VU:)1vBFThel.QSmWTyBPZ);h74s$NR1PhIZ]q!MnxgpquSOAa,Fm~RL5uZL@17wj;vNz&UO8PrS~*kRWs-O8A9rD=m5GFt?agk&JM-_pgp$$;LXukO$jY].fCg9*kg;E5mq);x&.RAF,1yP2n#xGWZ3.1c,#![?JoPKiQo=N:]UMdfCe7ZP)]KMv7G[4uE2-t06l&3myVB9h:%@z+*CiVvfL/kwe/F!sUoi1,yC7B+JHeoSih9eF[OdVkXb)x:*vb#eRyiB2lo0cQbZUrXnEtcRd/aa9;dLKdEuWLvdGwdXHlSl55k&Y3=fk#ISE.=y/fox0002nz~ORxG4RtNZF3I7&2sEmyLQYZ01OOa8XB+wE0y*gi-[1hRzrKvW[f6g=fCWMU1[[,(VGC-e(k4$j6aLJA+mVTNb2KZOvI#Z@?:wCjhPO?BoeR$dR#vPR~^:M2^tYz3[:,kv2Rg(pC,nEvz0_mqi.cM0Ia1Zz!I;Q&Uk2lmWz=CO08,+94AO&fm#LJx/SK9u=zDfzcbEJFrnEv3J%9Km[eZ$%v/6M:%%VZ7R/5_bZn^;!rhWrpNHTU07p~ZE2~O9N)ird99sbAFEqXHkgpOKzIPWb.rE)joL)m*$D_~:q.-E[lKd@Nhz:(NLahZlw@$yV7x4nTt?ky:%j1X,1PoQuCzYTWR1+:t48?/%cmNIYosJ+s+kkf#fmYR^gOq!In;^I1wnC9/16T67W2gkb.dv/j5uO-!i$IKUHf9yFN^4m5%j2WkaXYzmofUDQz!uimaQBZv0Gms;SNk?y078P^ae#usB)%M%y(]7YnF9+oqnG~g..08COdu/(+ofP(cs?)05g=V)FK:$QkXdZw0Rq4WcDRIhnLqe30t+3Utjmnyaa96;BrE[gOdh1TIv%QRu(P/^EVogR=*yOSQdNyRi!^-lBK$-4PRd,8P*+I+;V;J87HaEwK:Dzdh34qlkJ.!Z+4SONrbReU#Yn)kb7cSs5Y_5aRzAllIY0q%99vD/y]Tx+af(:tIz%xqTumWm?C%xC39:,P8_S/Jn;9?ankJ))9@F%pLopCu0ZgonqKJ?-IEsb3c]d_rWi@llxhWVE5DUTp(@=R0.J]IwmW,g^4JPM*lzBsO[_,)yWT6[ni)HWXsNJ/)G+V9#u]Rd]goa=Z@x37N;?1ptNdU=La*%4itOwszoh(z7B;bsK):Mvad;3c)lJx.gNCDt,.?YNdKtDc.CgV6TjsE@)s2F.6tSC/1DgA(/1RhI]61+*10b~*q(gCrUt:IxL5EXmD1c/UX?pzO]7dlq#7,7WVZ]AZlKZLw/fHK/bmfHX!S6h)k9v7(h.Xl[pyp-9ln3q[D$-@Gnb=z$h/[Yf[A%ONs18Jy[aix+Qt_?PH2_?*iIeKuVkOhexz61^C@7D#*?CCb~jZ4f/)mS^8KZ85pqiyh+.6YSChKY,SNS,.vzX_cF!~0OyPy!r(tM%Tp/u#o34dL5tO2,A]mA5w&/tPs_V1]~aqE+kxxLKXwB:5^?93-5SN/sgOP%Fu%BtRm&dC&^k?PTa;SG$;,!2A)lO~Ipr$!HiX%SDQgf8qZy5rH[i?RSbVLTNUjH;mYjt%+r?=JKF+5C8Ks3pq%JSdU$t,F;Ss$cEdWy4V:kibJBJDImbI#@SO/?qPNji_Uj~;LAH?+QN4ojRbAf5l[/x@HVf1g8))][AmSs!LmbUIMvq,3?,I//#FQp=?3mb2_qH&]!4$#)0Lnf1YmMO5g^kvsn;_P:x6XcNad!o?K1^jfB*s@tC^q8S7A*jT?f5syK6E]G~x[y-MJ%&6fjFJ2Jt],x;$R?0iJoUt;/gK]y=PHL-wDNV&JG?6VxzrI,#363c!u$j5XB3ex)uH13/N!DLw*eu;kM.BYyDiiADM3)8I0(ZJJ]?+Ws4ZeMlEwEhZibTGcw1#^ZzYqkB6O9vxoUsUC;z2[JR$S~fZ$6XRNZ:%drMZ%e8TS8^m08.+H71y.%4/,K]4tFR-o]rEd3KL_qx@id@2Gd!U6W6HEmCKr~yG=Di%ZY~wx-YOlSKwgqPFWUz!!fIFQ^9[Y61bRCm==P1ZkjC)WIp)V~ARzS@?t-sqz#O6+]M^Km[DtSg$.X3?2maB+ks~o*0YOb,E3N0jEk&Yz0T8(A!e9yTBsl+?-?YRq79luEZ3q.QfjcNy=XlJE+cvn8)dF$Ct3yO%Z]95bogQ?f4F4Qf!q]MAE63@:5tTtazT!P1D@qGQv2^*q*G/FWD(vE]5mvaY?=1#UP97UbF@?Zrcy#K82GO:I/Q8aBIvSG=GC;i%zNHQRA?(5t$3%8bTm~vqHAS[kFRg!5uA%=6N(y^R!8?/l?y,%66z~7w=89MHq~dIUR+~3u.RbdBp_Na6](2!T2#Q1gqedL1z+l__[c1Y7R30e$f48IKQSJJ)kSvNd0CjZO*t/.Mq6$!e/HRACHn;9DnJi22o($[EjI9Rv0L+m0L;DF(G[VHdsC~SW4V_VV6J]ccVfol8k?JH?*Gz)ZH%L#Axk0oqKPh*?8*P37+[2pv.PLQ?MUdI)&rD!1%-Fkmf/(-QvK68xW;RLugr7q=Jsju(TPC#Mh.&@%[)^GRAIngG)xHaBLe=DWy_KNBwAkh()12A(95v-_A(b;I*~-qRNYV%ZhFQp:(mNFO%q?,yfp.1kn+^dJZ;j6%eU)2[F)d;@)#Uc3mJR+h*U!N1+l,ZFZ_o6+/g.P87:3gSl=i-d*8xW,B&TY/zXJ7zh5y&CIT=!8N*fg)HAb?K*oavJ9j24uPvLO;Py-thc~W,mqKHtyvSaG&JLuCCI~HP^hfK~i7w/AskPRIFZp%gm$0sWi]C^l:u@J.wBxIC/,9,[,bBdFn$tvLpj;$f*SKxuoB:1lB#nf^lH3[x4F^O/]!O]&@K,e5A2R?zYcd0#U0f1#Im)HnE8EKBx!r/!pr*Xy+S6~Z5Ed&T0$0r$lY)zBFRsaFviJ(IzppbsZuJ;Nv-8vBaCmI!a5EnSyJ753+x=H.U4ChjlU7zgQ-VgscVyDd_%SsT[g%/Zt/fgJv(ONFyvb,0mIlBvb9B5RTiW;$HM=#&ItKk2FiE2V.826bk]DG#v1M&-_j6,5.,_@QVGWkmi00O-+hoJxfMGIEiUQ^b3K012R$szS=tVGI&Dg?kRPWQwu=ptWI;+I$j&15iA/JdJY!jagiO5+vGOBx&gsif+FVZ_IQngWVxdr,9]5v:!3n~jdT:7Q[k5Z:VjX(-Xn4-XMaP;rs&N,Z#o3~y$V+OIAU67vS&%z_muhcs)%r,~t5+&DDi)&N!1hrUT6:2M@Jnse^lyIM6Z-v^337YS/!+VJHMkd!K?r=@2G]2=Yq%@(,m.cT.kPW*Q~Y,F,Na2AfM7-i/7Z*4Lkaz1o$C4dzbtR![ptM%D&.G2iqyb#+.;E~f@/qj.@p*GLbGaqhXATet1M#4t&(+T0kS&[td.=9Sy&TK4xGo%*M!o-?&,:po/+_O%WoEHwsh.l0@w?XEjPf1@b*BV~9Mj_Y=y1HWrG13Rhi?CJ^P^[K@+;E*h7WYunWSWY*Xx^PPuyn@ha*Y828/1TUnAjAE$Igw@L=(1x5@^xAK&xrgF%GD^Yoi#JK0iRK3FPXD.Wx(OQf$-b.*(l+[Z$/ATpgq&@_eu0V?@o?Q%ry)[l**1fRkI8V2zhi08W2DCxNTr3ieRFcL)?Vz$CZ;D6RlIx.CT)(e=I8+wBz.MRSe((gFd1jsOPuplewvNsr-hvXBUV6PyYM)JqCc=@,BEFArse)p/Y1=^HN%0U82$k,_[C.p2o8rjj:[d0Qv^kuX]HlM,as9iRbtpCrdq0%4Gdkk+u%C5$3T1j&ezX5m:b#xx5YilIs[l!/Zp9.[LwfCcmuNgO84;[bpS015qoCdYDO8=a5Y4OylEM8]8gb6G%I5^VLeBYavDD18(Fkkz*ateE8Y2J8SA0Y_D:B!C6sZSVlR!T_jT0hT~D#sCxgku?,=S@Z+g9@F%WHav94vkA*!-%wNBpGdjyHJr$i2v,2W(vD#-5&spfHdqtN$;qs-isReFQE%&qv5Tn.;J2=TYPWFG2r(q^5)s?3-6TI951&(73/nM~oOKymK!x7vQ_k$P0f2pZ0~8jJVy!;=(%@x]7$62wYB?$BP.BGGKv()udeM%hB2k?uWumn&0^QPdghENA$wm2v6qDTX?FIm+a;ddxvx$IBug?E2K2q@t!s70Ez4y!lXt~5/fFG;T]rI=Jai)[Vwoj.kFTOU!)vJFL9Z==zAVUW1(1MBM19f/@K64hlOnGy;6AN,Bbs!5I/NA+n/g-reCtvr&BqNuRC=3(2%M7MtRx$E/Fi1!C4HFY$*@dtd!jK+.pB01C7zjB3&?.y5H]^.,JJoH]B=PSAa4y@iIMTpEWV(.*dtYl@qQWS$L-T~lIDb?_+swrX0@Gh&[RSV6bRbGBf@aze9_liW!G,9QJ%dLD])Fr0-eGc,^KItwBI0ruQLJv#GlSHeQ[!j*L,PIIlY,de3;Kjcq0BS?w!HgG4j*+48LC/KSpV=QIRQZU&SEiv..C2b=jV]8hna~7R5ZGs;[E;Q,7Xtr,u=#cm+F_wfJp!d1g[s3e_f*:VN5BhO!MhcnEb8b/Pc3HESnJu(BKs#.dmP4m]9n*mqp0zhh2wmFFt[9sNdwS003lsV3tDISucD9Ss_:M9Abn.i?#=VNSPWB^Nf4CF,XLRNjwjuIxg[IUiRLW5;ZeZVC],^oR-)Jnv3Z1kO&gN;f!7P?v+pDWI$y]Ais[g!S:g#QVuF#JAOq/DgJY/SNYXL/lvxX&TVP&M74q^Pyy/&@dsZLXUa._9DL=Tx9HoQ(1zi-L6/@A]C!N=Juoq^Z?~3AeSEO1[ag_ix6ua34/+]X-7KgWgfvVorz*aQbt!YNikX^bfpY(6X;l/F]#$99?mar32been94ie*!fo^k*D-xL+JoGfyMS!dbyI;ep*rvuAmW8&t_Xv6%+84RYztu1w(d87pj&efL*-NBP&3c~k[5-$+$2h8)3%TO9?hMlvb:R^(GdmmJ?KwkJm][,m:nfF;3y::HrCZUnR7qh@jb=Qcj2pIAgiDS1@XLU[Q1OD!^R+Qbl27cYGavYj9zO$O;P@a0iS-dA9iY3@[RYXUX,U^hE&azbfb1g9[dYs5Zj0RL-rplYy^9=z[E,3srPCpjp0~XFpE0j0$UxvEPj^?Fe;hK#BC,V79_^m/!l:4P~.VToI)$hnk17u^1h?92?5F?zNs^IKT0!fx]]F$[jxaa7hxi6Y@DO3)seyv7Wz[cZL=K#hyzXNpzP_g0C5_^vvC2Q?Hgl1.DAo/4klo+@lP5#,,RBNpD4v$L!Op**a_F8DeGP^#OM.)Ybu[/ay8tQRSW7!c^HAYzx/8W,Qj(Ii0pbePrAYVbSSyvQ%ZT2wnYS,1IE#WFx;Tgi3gQEj,sgQxwA95,.QgDN&!Q:Avzer:ojL:@KoaKz~BMjQEfFnBb%8tkhCc.fMbxngaV;a(:f@U*4Wpo5K$;=C,OOmz?7XLYwrpiG*I~J$E25JK~Fb6$ReKE0ZB_62VWL=?2T^ya,XD1jB=?4e=+z4%TA!Kr~Umj#FCdN[g_LvsBwZ*=g?FzG1(TwCuz+xSsBP;k)Nf*5XuW]TPiAd?vTljV&%$&q#oe12arghK/E[QY8Fe;=6..tt/zEJ5DI,7?]GYzO+vig?k[?7fPHyW2Nl/:wk,7rzUUhrV0qei!6kqI4rdskvxtpBr6[M,q%eKZ:;Cgt000DMk&TYnnzsFM4K:9Po*6aO=t9edCtgxI&=mob/*=sWs&5GC?%%eeY?W:J[;+C$pE:@WsjII[P]9+3@5J:gQjet7&O3qRwNFPA$L;zu7lF8RnTJ+@1Om+?A@,Ukkoh5teFQ[qVSIhSmz8Ot*(IGWbIqwa2/l2fH75L9mN?vK:ClM#((Cvbsj8BY&wW1W1/[%W^LM4WCU#]B0C@F]tfUx:^5;/Opm!h_a#0riqDD40WBpF.cL0mrtUY:=upmUG,w/D[av50SA1?o%(#wY+O**nbcT=Biu9Beylnid6NzHE6M1w#Y)vhJI;Rk^u#kXgzuTqg)LH5.DDxYxFfHV/h@sw*4VC.1ARY6X6gx$ioQ2Y7:5S_Ne?3Xi~):,Zy?!]^K#!y*c!ihivVZ:l2oRN&%B.n&@h2x!7oSs^d*uf?6BzYStQIra)ZnH.QJ)!F5*I-7G)Dgo.b:P9dueI:M4-Q/XUa6;EoHfZsK.o!;gMy_me~bLua==BJ.Kp/601N[=i.t^CxBi,D;?Q2+VC1~#v/Jr,XTZF^(g=;C.9[3K72*8is[6!ddaTBmR]mi&ttN-$GOh/6F91YZ)$~,A=zTtk0k7P:Yp4Cn)Ho*MfZySdn;80p&Vp+EM3F&mX5Av&8r3Pb=xmKr2oJ6SKDbpcD8ci.@#-)AE/.#3fTIehLtPdXOO%xM5c%K,V^a(B@Ciub02hH&*pw7f-l!HaG=z+=;!==2(~MUJR]#abk^55FN3xSBNv.S[&Kau*zdv5C:&gSYAY4#)mIU2!yDC[XfCOQN36/[,ja&dD(h.zC4.qF&*+2nw!HoTSrvI)ADqa=R82jx@lZbHevUQp$6vrOs5~BUXJCFi1-Q:q@j=F3JvBs@MLhnPFtS;M)0Cn;BT@ONl;IqnuCH8:2=r3ScVgY.YfAXldDha1Y2k:.a6-i&aVoR%x(rHIJ*A~aJhGlV$GkDjV;J1%]9N!;)zh5M=z?oYi4sVbHgPTYi#~=uM5LbKel]#z!06_*X%?:8[?fvS6B7/_HjcqegQN,]g)(cTcMT0.nAx3HUMB82i#U6,z9CaWUmB*L@xliotpNhxwKyY/)=,XPIYtUh(+yq,q3lkIo@7oTbL+[fyEdTOiM!@6FL).L[3MkmyyaI)ex/7e,keXwF6%&yESbi4*L[@CB,[/#q/#w!YznM$#.Xlw$U(BjZYmnF7Q1j8:h8/nvN_EGP$%P6ITy;:--I)I~u*p(814g7hTqpoQWy@DC@b=Ce*z%ECnY.wcWVE/swL(QnPQd6Rf$V49GfTv?!f2zy7XSa:q(cJ^/eRH_&D-ugG!lEDwmuR:(L(lu3:7DQxj%_.DjAh*stW;.Y75!5a#H#]c1wg8kb!~GF/tZvxE~4cyie.D48s,epV!%6Mi2gfE?oq,s)l7,N_^A,I,:SX]FI)Ly?@HN@$a^J*zoY?/qk#%0Y[kR+FwSOM_-kO*$=Bu.s3nw[5]xZ;nULeG%_n_mt~g8Lil9)&,(hgo?/JrJW+Z/9b~ugg~GESh1P(tYW,J1uBh3e14!8ridq)awr,yan*[Fph3@qG8=(T;N39T;z$1d$&jw?5X)ItMkpYQwB^xqCDBruoH*3+snqR:UT3xtoC&3sq2Ax*&lu2A~K&Hr_rD8.a,=ScK2=w:A1z:&]Ir_QXt%5RnVm.$qlRwH#+[Yt-7tiNd?yX,i-3PrYRkmQ5Xwq@qmzWQX[MvgO6!.2Kov%!qQX~#;*7,Yw1c-ndLrF@Cn)XhNu2DjnsyV5Jm527rj&C^*C0XDwfMOi5IXr]][D@:w5Z5A#?FIPHw])KOCk%8wcy$p5knUkU7lP#*a[-u,.2iSDEd9WQzY2Piu5TP]RZNRdH!&SZDehFbD3Wk)z27C8B9s_s^4/3r&YKG/mVp7nsVG_XL:LGkp2E?ovbz9)Br8Y^yhSuTumB5eX8]%/])vklnj-=2JUdT=iXkKs0001Bz/4t56s-F/bp?FCOb3k_H,m/-:$sJ^um[K_CLkOZvl&Bjh[5scIp-9Yex5b0#cbHj*pGp=NQ3_5WnqlWZ)CVbvE%d-Ry4:QxRtu-H(6Toz5vpBIKniZ6QI%^(2ONFA3rqNBF?rc.i]TOj)A?T0M,:W1~njWunkGu4*=C-!:l1y9cD-6K5g^Zp&QG4*6hQeY)?bN25&Q3ouoINm2woH0MsLSz~F;e2(OFIWs.[oHwn6xpaxjv:H,vX#W[,*z*[Cr09HQSy:k:k7[X5FnV=pvftB&OVsX0jPbDbIRQ2:q9=ylqKHyhEcAE=x@z5O5u)lK*4yXZO-0F!(I!/+CP!HiBHzO8W]WlduMgRx096&?HRP#40$B%3@;Iz@=iAmdol.4X.;51Zp6J)u3DEJyb2fvJ.tWK0.QSYY4vcC2-ECmMx;uR;5I5,=?x#L_s5YTf7=(Y@W2rLi^c0tk56GMSoFtGb/,[xaInz4R5!oUGZELT=SoG5[d3ofK]?b_nXS$1z@EC6KvXV(_MLe1!3::1vYihzQ?c#L$zjf:BMk!:38z=B#%3N9f#PEc1#ke!hL8AO:y4EoDXluVyTd6SmkxW%Amg@cr+8B9-[ZH#PLZUIUHa5Ai1.AUI/.mm/jYk&l2s%m~;J1mlbDbuBz?la24fQdmC08NNY6GMYqG_.uYSwC%#NJjT@S(Y8s3?:?0COF]G*Mt7ipE6?Y#b3+/Y]&?vu!-Ubf7;X9*y7/tzRxps7xR8N1aO+ZT-[*MpaE^KWfnc846:PP8GBE800QWwVx(Eai-D]?R11Cn-ZvuJ:$SKC473wrhi6$I@rhm#zfMND!(=~*.8f?iNTvj9OERT6I%dvc[6k**)gR+(WPBb9+Cj)_)VvrVHAaBi5m18rlbEqoEg%n%+DZ~E4RBY?ij-H8t?]uF]g$6Du#^ou]kK)fg5jZF8baYn*KOq*;SNb96G#HX%PE!w1[W$2%t8/3G?MgBXA^%PnK6;g.!++/kXPt[*#k0#!Gt;n06ql8vB8mXGW4Jo7@2P=Lo;,2#:HT*5Ih0ILtbe5i~f+t62U~sp$O!Xaw9,8B(iF+IH.VVJnBF.*qkg3OKZVCUQWto=VWtzInpB@+&?W&]8UwBAP6Z,)D9RXR$x?n(6;PLP+^Tc*~@4D@h^*=mQo#uy#XE.dVEF~61d~pX$$dhO:N!yUAsI7$E,.]w&xYFc@0vYS^l7fq1zJwr]c2GT*gVPgUug,Ga1A&2mqyCCI?NND&.p1tHYJh.SoC6!~_)Jy#3HnaQypD/4&XX+q?Q1^Lc#TyCN4qO0mo(31=n-2L(*5%kcYPi89VIM56,24A]qJUPrKPYx@p63h:S)$Q)t(l#DM%p)6$@nqOT&5x^5eVIC5L9nhdxraAXG)S&NfNAf(uKZUf7#;8^#xQgweHnws*$uVAO(-zW%!^CLklPnn~yZxTO$83U52nsT%xh#dS=ti:Lj4j1jI,Y^lisa9Q*s?@05C8f6xgxQNNfvF6!v.Falr]LVfoUH_h!z%Z0;;LuGhX?lDE&mlRP-G7TqrEKfQts_u7@VxU,L+wdeJ76tqf8:YVknSGbr6eRSoQgxknt/)rczxY?%:%/zt7N(MCwfTWg]VsgWBEWHsYMo+m^2s0Kb/gGc&?/@O78qwW8Z%pusa,&8y$551bwiTm8_XqZYzd=:9KYVOq~,k]cd4MRh:[gIgu(Dh_j;1%pUi%3EUk4HeZ+2&9K:,Tu?#.8Sv2%^e,8FwY2XeRtSniVxB!0K6CgtW#U7~!o0?2W6C:wc_e#sLFd/O6Cgs2~Cclg=u4K7X,bM/$_g1oh,&DCrM^zc;Ai4qbfYV=SW4dwWw6ZJ?o[O#^)orcwe6eJG&^b&3u&Q7w89+cjB/IRuDHfQcR-=[EyE1wkI,ZP/wD+p]=*0gdS&N8I)z[I_&cG-wNN#y9O8@lV#,YUsril+6b$u6W[$$3n7g^NY)(Ir%h)gs#XytV8]LhsFWtH.$n_:Z3:wfDTgow;,51so-#d,FsX!njEA&pkZ^ShSS:K?=v67Xdw@_e=os1DG&euu)s88XH_#&o/hrYyRA0?hVcsV4$2Tr1C/gmwg&0G-c2F]qkzHuCF=flk,,6c&m-u2hiLeON6DH1tZ.t:x#SihfxgaDZ~Q:fiBes#9MFQjh*mTnFZ=IKL1Z~[SutddqCrSg!A)T(riaBI()6Tgv/,-$o/7,2sTJvmR#Ec)OS?2s4b[tGIE#%nzehSLCg;1[TOr4Q!t-G;0Yc3$56ODx:joc15Q~zMFtUIvPTFK8):sXjwg(DCvaOP$SahI-cq#,y1:DCoe0kDSD8K:%h!Uy*6yca_r5ZR3UiPj;?4(Oc*MKG,qdAB$hR_7EkJW,Dd/UXlMZ+lD34RW7-aXu,DshfRD-Waw(P8QG,Yod%D4thLm*5$pU%:6]IyG-a[$aDDv#f]4HH%#QW1ldr&y8t)xh?iD#y:fXOl+z[-6$!eZG/mn)p]NO#YKR3LDcf16s7To7%We/G?79j3ZJlicIe$eo-f54#y)+D+p/dFY!*8-#bsIoq:*Matb*?mcY!rEC7[0kfsxM%e[Jmq[!&@0IFY%Nvx^srVD#qJMIcO+)#Uu=1@2S.!l0o5%z27,6$BPsxr,ISU4VFbzSQVpYivQ/28r_a3/&udlt@.(lI[CLjml$=LK@#@4nfHnfB*m:0hrM35iM4_#1FHQij~4zvKVr~lkj:q0^$B(;Vya=R+33MqO#KYw9t$KWt_W&ojQu+5L=z.QBR5Ry*!BNd9w(-Twm+YOl0(e)q9UI1f~OG02wRz3dhK7fB*nU)WSfO!.%bM@4*F@s6#sc8&&.=KUGY?&4!is0iT)qkYW+L7^s:&pC2mj1K=C.15&?!yZkkGAkz$;V[s?-wc-snm@4*bhgbxW3f[M0&*MBEHC?gB)$rAlDmg+gid2uHtL!m[-fU5C@Ec/l,01U+//X60t=tqNC]:Ph#~g&.*ZJhH1l,wKkPSzo.*aS-H-eOa44wcE]$]n.+d1oi,ZKZiwof?&9j@qj5~6uXyFL$Clzr]F?m(w(,eBPgYVzz=d]b)pZL*-Yq?=mKtLnfG?vW^+ruW8z3b$4YQTG^B3X#3;)j,Y^Xp*B8#7ywTqs(u&GV9m*:DJ&Mo8]y+LJ%f=E?I,A1K/g;XE7(o2,2u^lLejZxoyI-1rf#AaijKRjL8cEK0*dvrRaXa#v$)DP,AchDxN%dTC%#M$BKe_+!:[)7FkpnRmZm=q!~0JZJ4-Uxf34**]b9*1~I$p42yvT;X*,PN(2xH*v/el2tXyaolu1M2n1q#E5R_rn_tJxbQ5;Bm1O8xrCRL80i_kVIiMkc9H/,nW[Zo~0frUBe7,M/k#sET761Y[-calz4y]acSe#cAV$QN~PFAUMU-x&[i7cc+rRlpUVbw)0Q&E.U#xc6l3h5,rUH_Kmke!eKv&5F/1Wb:_+$oOuR9a9Ng7=K5R#5%cjl/-OWSXTRxE00[lPg@jZ.Na%Z~*LITwS=%ScXslfCA^*IWAgjIpsP.CEF@v$y1V2a)8TWA4hiGGBLOl7)Cb]0f)o?Kms!oMO%_R#aok?Ks!k:4Ilw]D)-~wfG$8=JBS4?67(7XfDY)HlV]+DaKSOf37?QhKq=&9XbSFnj?;sXzCLerJ%DQ.V+N5))ouZRR~*Ivm_/m0xy;bc(ql:qTDbQiRC^Oj7(vWFb=,x%nT4xVVo8tj8nfUKL62XuKlHFbAlhIrEswAu[&x(?crp,zh?B.gDlH%a.&Q#-Glah1M8W$9(U-,W2MVg:AV9E-=w(la4F3bGzWs_0+A6Zi0v5&r4g;cOprC4T5G]N&(KNs/0e*#Zios@R3-Ft0xuz!xm4$*$vy2%.Lh4yHk#PW6^9KD*+~Q&M(^0mAiG3]u=&I12DO)T7z]W^C+AT!$k9GBn[RUBO3Su-DsB+SCKo2LXy+Azbht0b[]0jjgRc*fiz%c[.&*XscYb%S5364$ACLjcbeZC49q;b..G&?:I@-6r.ZoSElKI!xq7m#z0F^.7$)_j8A6dO2pr,/WekE2SB54xJ@(^]srsC4Sr$#!~mbM(Ewa~6=+&J@.kx=Gq[*~QcjgPu$I9tI8y#9vo7#6IBT7(cy0@(d-9XE11wHMiptS@Q/A.Ws8,?+L=+rpiPK4VVgB-V#(f0T=633&XNJ+envk+%qr648ji-2Bght0$x=-Fl2.ol[15M:BF.TBN$,L%FX:$t1k2Pf[w,dI&;$!+U7k?5EYo$6JwZ=SwLu1STZ6Og7tis+3Ntb7~t(4l;%i6Bjd#&F3LYU$q8O^Zy*tYR5juJj5zoZy@HK=D/mgr4]Wg^2L/ED!Qq45ucGDBF/[KUM@byt.L=3^ES#]KB=nQ^SkY@qH^R*iMlNUB36++K^NI]$v561/6khbAounOiTnLH8hN512vw=keV62t;iWWn;jrDb~.:3beYZm]+1_I9my.UJzQlV4VG3U+h#R7Cxjcmz6q8jX)AD,^O$ZpEjH.mM0Rp0jH1X0Rxz^iQ3FHFzdT/]?rWuP*h;~UocSn9^_]=%RrphIW*FqAI]nvckMtuqS+=+bHV(3,n$EET3GXqZ+)+OP%[6%DatjZR%y.hbJ+Pb1VE-S)D4;1%jQY9J~Qi[xnd$DuOzcmtjRY=r6SWzIJ)#Y?W4a,&CQDSMrA/rBvwNoTMwUno]*EKL6Vh6e)G7ysxpIj1E6KmY^EOeI1Hr/bDB5UErBSFK,O:6!3(,I_5^Yo5bty!hZ+.Euu)K38g?yVfz&B^=U5HaH[0csTPR9UlH,V/fvth*Cmd)2Jl~E)+yQXU6PLG9QN~ADN8Me^gcD&t6ox9!dD]X*)KYyv4t6()[o/gOe~_,H/[jojA/fNQSpj+J9*ghyVS^-35Gu=Cx9:I66]E&f5Cb8oV].Tnqnrkhjghn6~F=FfK!j*59)Th,ANU$HYwww0_eR#uOY+LAlipni#qvDG&epE6&7XNw/E[K),KQ%Xk+6UQvM!%DO?H?JS-dY%ZX.u7g[U[]^#[JpO=8ZE@1K=]0Fl1ztxvy7qG%?ig0vf4ByS%ABR$fD3;8=7d9+6Dt^sI50?vu-c2mYCJIFNPnUKp01=N)~)$F8x1~RLigd=+IZh[nGs]bcb8,*@mE.tg(!8pu9*(ox[s9mzJf700h5#v2JV&e3mZYMCbppR0#X]&z,WWqn(ik2lB]eW:llNvzz%UBag7J31&;~87Lf(PmuRH#wvaY+?=?qK00e=!1hRPuMDzpVy?8gen@bQWhDeAn!YDsN5KY%-89Y.ladg/HK*(2.V2tKn2ospwDKSEpQfZ[_.IC~Lr7;5.r.K8zA_+Nqf2qfL($D^.8D&z/?szHGGGuHjNP1zw.)(%TxNhjbGT3TJ;M:9Jie,u=f!^*lizt1U;fgQaqgtHXlY^4Z2Ix=~]4%J5IS,b7()zVoGuf?V2ES7:mji$pxoDc-0uVn!3Gn#Jb?tE7%0OYI?lg.+x@Hl:Nnj8HmJk9ms;X_kMjr_K*~KUVr;$,R00EI3W3~VQ1&!iEwy_?S+!FrDm$6Y=].p9$$oR7FU/ekhQ38ZBGA=,URW?*EY@Yfxh1I9!(8OFxpWm(l10faVE5s0HR+AD7C&giU89?OlMM(X9kD:6~;;-7/hOOrv0000P#fc(TxT0zM(Iq[p[P:_B;T9A_xcg^iy+)kqyP(yf@PfL??JYrK:l+JjV+!u7-kg$C[hr$/o0LRWt,vj2f7*1qN3#o~U:Ti,z95@(lQn[sQ0CfpLy_cG%J5r]OH=tAVHEups(JxM!#(]5WhffHxCvPp!jgwcC63GiT&sII]~L*k!hjS!2[j8iV*B/@,_.b_0ho^,WwxStT^N.7,$p0JAh;Ms7Ft%$eC+[4Rq2Q,AElA0jyT:aFIR4/U.mI6#rg$.xPg:m+d%syiUjzOlMc)zt9G.^i8@VA4OZo)6PXUF[)0~Oalw-aGX?9sP*UsM7Qp2JUU+yX:/OqIEbUmQ)&S?BHW.T[7-_#3)od;6:ig/f5kg5C+ogO+2.-Dy3*0jW*cGCmabzb:pN7e1z#at+d7UIEp&5@ocs_K8M];bJm8vO.Fel*qI~+hrx=kfKBL-?@t)!x_R+D=LZ4h4%TQU=3m=1eB=zjNdZ/:2N3q3gTm$VWVbF~UnfChG(rD7FKcmM^wkxd]63g7?FkX!%^2_u9_lu7Pcd0E]otBE8jhB8LDfl5-8v%D:rE0C+/3T~LZqU2J5PhL2j3!=7)5R,RYaa-:$5PxX2XtZgRdsdUI-zek9tq#Iiq_ZxxSwM_B+yeJ/$?@W)8e@YffoOnsRgUJeF8k6#hy*;$mqMmOYa[2JkO55YQUDRAiGTyP0x*&[2-Uk&::vw,jB)S)CU7r&02BQJ.TX~ZY.Q(TyPC/WF?#^_Bmimks]jpR!*uvelt~#=A5XR8Km:BrXaFukp(ZZ_T,pFB#_/I;Nc&1e*~yNL0t@Mn03(!/gpmR~O$/aPG(h3.]mo;olK6p(.7Rz-8P5^ofCA#A=McXkom?ABwm5(Q&gQZZItc&?Yb@uG2.W5$q(EN)u!sWVr60=*SNT:kbx-jkl?omO6LlTqr@Sn:-5Bh/sVN3w-n_MIOeVz?yGm%0[!9^Z?wRkz9z$%!q3Jh(EF9WW4F2l)0CRc_.%PSECXfyS7~2O182$#DgAu5p4kiExebCH8R=YfZEt&]0xWlB%)2RU1xhViJX#^K3T%1iDLPJC69vNOR9cUU)q$ka85C~Y9m2)2@]4Q+kprL2[!5K[0LLUP]EO1-]2yYMsCHC2ZhyQ-Y5Ll;3G+J#~qxeaF65#w9CUoc-r~mzXOgqEEJVZq^[-J;j$Cn8kE*pDZRB_dI6[[~oXzy2-&d(kap+IB/05g#msVsy5$9:RXW^[Xwk0]x=CyO?G[udgQfr$@Qx&c7p-Y?;;qcORh3l3p_eG6+P6:PVa2?R(rT,ZWeXWR$A2.gum/^-MN]w+Oe!03;^Fwu^=OX=:e^5~m@L4ODo$iXn9[TQ?o:tW*ul6.Pn&G)71(748&E&zo3r8CNYV3.bC7Tl~Do&AW4rwLgolVZL*Jbu*y^NI.(VItv!%bNg0B/d-:DHS:EH6Yhm@sy=ZHajXJ0;Y&q-t_r5hgVfnmKzwMT.E5/%1hC^+5Z0P8V+m@+utdtTekfFEa1,[kCXhMP~WmE7E]zUx,T0dlx@Uej?eh9sv=XC1KZu$&2tXWq(YNDHccVl!]#n(CoPYJT:&v*PZ!Ug;Kr?Cr^gS3LXK)zI2eeEhf61.BBYLv15#$oP0(h+u0LsRb!1YB;Cd+ee?+Zw1-A1v$~QTf.w%(^A4XyHdm4m+O%ydI4*4I]f0X#cBB/oZ#sWl6yE2g%Z37f2eeSNGCU=noG6p/N,v2WX0Im28003Dr21p4IOj$9U(BvF8g)@KNyo76QwAi*Yg(,*lI,V(Tka2~8g+;YPP)98W[)yRO*wKo1Hp^yBf/OQbqO2Q7SE!lzf/!YCzp=x[2&L$lyDlGWWUHx*gEwigB.#U[6?]kN!g(_SiE4_qp$tw!lz67ujK0g[@fhQd5I@v:9ab(d*a3z;/p6,:q@t^p0ALcm5V1XgriX.fp1[HML+ZzX?FwVR00IK6jEz@Ts(Q.TZ!0AV]L;Ii5SbS_;7+gjT_fEZsNl@jBpBPE5S^LpFsu%.P=~Ts3m.mGu_^PzSOq^zi,VDgnXx7wOPHGtGZGOJ[YL*oC]^&/d42N[wpN~vNJ8&$!ANz00yxfScuyOok3vyh2G(ZsP&~pmTc&RKN~2zO.?4OOrS%sj2cZT2y1_JjG,^L!$X9NVP9d-)8RDp-2LyWU@emPF!wJ7RICp;47Tuz^&Q:;kCxMq1T[&#Q1de)?niO9A1Jlh,lkN1ID_qb-S?E_-bZpOD:ao3Y)CiE309Gv7L3E8rf?Z@g8yp8Vr![Ox2Q3(IQwkd#dIofel9P7pDYR59z(&d1%d11Q0K/Vz=fz*^Ko!6MKqdG.q~:Sa3oFgJhy+1/Su8Tnz(L4uH/0Ur2L_jTf?k_E92@EWLra*]3IqVKOG2?;i5e)OL;]]=6POyf(Y!L.Vql-Hjy?15.w:-nnU(?Cq_AWZ05J:C1U3T-9^m-(mf9C_[s4&Gg4Ob~15:!$gwVjC(Q9:kya:fH.-)Yt$k+zB5Jn-XosgZ8$i9*Qn;#oc+=:i=iLT%tR)ycP-.N_CwZ#eBxsWap7Yc~FSpCgq-!*hqkJ5n%2rnH#so=n^jG/801-]:y?eZI,*,nu[Bw$73u!8zh@J9cEc$1lW68+kp&uAD.4T?TuMgfWjkVpK?Jm~F;2O_#,plX.ovT,L_2WS8-xK93nYLDbJApk6pSY~4(CrP3,)nV:y]9#uWJ5m(QCr@^)lh#GJ/?B(H;QjjyDJGjP,Az#sH-KfdSQ)M@rwI@kf8)!vNDHK@fq-V&W^DJ_C[JMd)4/(#@5lF~Ck5Lys]]weT9V*jX#i]*RK1ZwrA%zU*sN2n1^]Mvt*+3#!v#aG7:V^9!jxT:0:-@MSat3iKqkrxC=:@Nt,$wPlbYO2*91[=27E8U3?.bjiexqdDaAy;[T^@~r$7WS0U#xs&/DV@42y?YP$=kjV/hrImTOkGwr)_Uk5#U]-qXe9#@lo]*!tqmuX#MMd]xi;fJ3T.$DhHwQvs8nv%$g#?4-48[:/6(;TZp2M+gc,e^J,&IQXr]yYHxKF#tTaq9E^m55KnGf70qh!$.!Fq3?E;wjLFOok2zF@~?Whd5i!Qp@SVdNwm4lv-Xg4Z1;AV!J16#kT2fsrr-yMx4+.:E;bcZ+yp*JG_[^]r7u!M)mL?0QV5D5JU_#XvWx9D@~t[sZT!KNP%tMU1KIy&8NQu-=m3Ez4EZXwIP*(w!Tx?:h&6ZE.ul]YTH=u;m.ZdMhU6d]6JvX(0wx$2gWabn#uTq0Z]r!Tjf:Fg(*qB0E+nHBUjY[K.f:Q4!#,,XoCufz:rN/1?Y5rv6.buE/iUKX+YF:kaT-+?#c/6akD-2=DrQf-4,5[SleF(@gjZ=IfKqn;.*gL8ST+y)Er4Ks?acrJ/~QlJa2.R~N8pSq:%!bf,ee.fNPqwLy=,^!%_6rl&82?-p/=93hvhTbmgl7Q?Qt]M[6E@5?iFh)!5US/HT&x*WLRf4a:aQlnK~Bu,,Dy2Q?ID0:WZx@pu)BxAIp@~:s[woWi*,L%ZHH4M1j3;jE9ED6V%C0yW:jI2v4d/*31;=@-0Lt.[fxmBc&T3DZl*Mww]]p]?J&tI0cx^?YqWVcpxk317yO6f)e#79Hf*v85XS~QxbyLIpkkT+L.$yWIyTqzQWK)aM39R8vkjomg:rnas3zd0f/dt3jf-~a.yS_-kZ-u+uKxDo097%/]7Ze)d_J^n)nR(B~Y(Pta4%EK:!XFQy=+vSU)TvU[zKGch;NHG=Z12*4?Od+30G4#-uRuBh5Y+x0ES]LX0XrXy2%#od/yZ05TybkD5IPXi4#~s3b!6q*,Ia%/A+;e8_U/p*PYZVsuQ-&Mk60Q6@$n2*T]U&xIL62$m;jmx:ZUt,Lp$tcYorA~t$(!a.U7^McV)kIAGz3v;DiGct_SyXQk4+2kKOasTTp=!Z[3drujfRbW58&z5fYEara)3a%DXTb(g&S&-+lVEauBU/~YMNPo_tfP.qEeU68%Va?#rlr5^(54/;TajbtX&=VtI0cWMve-CFI0K2gGG.&P^0=E05O3ce%hz6tl=dv5$4P?@K$[CoKL-uy[2Ko^/4N6+r#UQ[Y,kpwa&hiMM.93aGm8rrilpa7i(gA3]6dbg+TkTkyfEdu,:&jN+O2a]=7CZxiCBR]Llj=kf#XN0M/7CX(XHRhLCo~)ffMPb&DE2D3$?vj?eiovd]O2V8t)lBZQiqKYMe$TvSC&P_(domwxW9cu.jDDwYP$$rkMbtmKqv;wpQRJX6!3?+Ie(L7qJdnuTw81BV]R#8[ZA^/p*$%I;Jp#HfjkaA/XC96E%FWuRlgWR5wny=t%J*m]lh0?iy5Naq,m]F(_n6n,tLrtMn&RP3#J5sPuSPs:H=~hb8ZW*&u2MZtchWvF+ett64cryedrgGY)bp:8h,YcGLnk/IrDj$(H)]!;-w)zN%tCVE!I&SlCl4uAOOHFczKLm*dVgg2l~*129~6@4J)t.9SJI[5T#[10PFYx!IDb/F:f%yX)kr8rF5eqY;&MRq,4%E000CC[=ly4Pkp2s@cQVzD$y/TgYq3e@nXY:SYU4U4jd$!NjOrb&[nlvmG*O1:/[hb;PVVc-6DwXn*fz_m!AX;Sw3j&fPmkr8S.]P@KK6krV_$M+tJHHWKx$D?36e=4oQUQo~2hu6DGLOTsxrQig4,[$N&8Y11ANq60iUW6x-zxcy.4KPX=JjhFn@-Wn0Y^)6yFqRw?7x3DBIK.8onQFrp8EPV^Q9CMOK%R/rG=rOgplozG!e1lrXH]S+T;,)/Ci(CYw=.zBJ[waBaEqvh3%XPTZ5:,;:[q6K*cERFr7DtVQ7zEvj@cP#fT-[F;CiHqd%zyBi+Z:HcJuKmh&?]Tn^A[K&pzuYCYoC%dn))RmNOo/NmVU8(#OE!Hd:mJDq/HyK!+R!=ZNXfEO6;Wufy%ntD79kTinIqSRKHhj.sle@dIZ1wjUgcQsp~q-jwN8:kxZKLpg2r1@aTif1OAF#lbT=YS-0c]f3l/RHDEwTdT5a7r^7:G[O:5H9.vbz(G~nk6nhl$u;rt7QT:9Gb%-nQ&##b$x+hRM7[N6NfEp6B5!i0#Qz5ui/LddEL=_iqXhG$vw)fIdl!()KuS3:HzFiVt?tKkgZsvS1KUH5E*04n$etiOQ,iiY]z8U@$BBV[8a2tdRtK9ar&2n6Lifu2^vV_VjW;D&B;E8%EZY4iP62CJjl4Y0vrh##xiPPjVqH_Qpxn;5QY6r;oqcsdpUy@bQmok?yB=UU35[TnYvRn@RUK-dKqO@)Ktn&f@4YmIRmYxx(iLYuJESKt6Vq.^k19&s[+3elI].A05apetBH#ss1i4dn#5EMFAyHX;I_5Dvyl8kDJ_?C$]N2DM$cGGIAC7t0(@O8h9_Oa*FCvVaBR;Uwi3Y.DTrL#47lOD*P$ZcqUn0?[DHT7[E2628JBAOQrIShj7BgjWx9Yr,Sg[j@rWq@hAN9pM5E336tLe6h!v]wQe55jTK#K]N)hjy+L89^.aDxZox62CwX-P-uJWb-B~vq8zooA:&Pbt@+j^RB1/]WgNynTb~dl2f_pR?6YuP7/Bnt;R/60T[Xc:ce!W_4s9/bZ!ZLTKz,&pxI:5t2aZbA2o=HV1o%@4DsH=u(C,0nP;M[jH2!XL)vQ:aaj!dVrzq9rpOP+!i&Q3+0=0*@fr3e,ZX~@BB&R*FJ68$[eEZy]vx#8d+bW]4jVWtK!7cS@m$XNM3c/1Gj4EzC&A7.8jNsfnj8zzw6L,D%XtEp$@welhMr$s@MhO5Tsu+%)p?zvqPPD@;hRZXt[brhZbs!y79c&yPN]3RDW:BP9?-B^^fx9;([?.J,m?e4b-X)D$feaHCG+o]weSSmCH2.yRSM($VUf&EUz))Bl4vWZX;nV:%yf*Y$2i(Y#8x2OUYSMR:$Ks6O0fhXk00KM@5_P$~NjEd3l:=-D:;bFve&3PKuX-V#zzgZD76S(a0DavuCzy~h7XQ?h+~UG/SJ+8eXatJ;;nU#83LHW%.M6px*MN(kH[4EohPeGzT-wzX4xE(TY]ZWeB2j=8)kYyed/A&QF#sLPVB%gQgjlThrU0%u&H?0O4JLAcE7e2;r$C8GVf+1^B$zfe%_L@8I[_.7Fm/mboamd2Cxl2U77yDT.dGz)qKJ5~;2nu*XW[)c0wn=-X#9n+zy;*:].d,AzsCfoq(C*~p]LS)YwR^cmP^.y4#a#^k8ZFU*M(2hi/svy2v4,-WB/UwK^:O8qUpW0gzyA#W)2^*4!G)FF(WQmDUJkGS5?2tQOAW;UZ)GL#i*2ZcU&n*@.*,ef^tL5^9/Q*;Q^ieP[y%y/m79R0OBV&*$dJ,-v:?]v&[l/*r*/P1GSWKSHo,,L9bI]HpFEZ9T5j53ynh/.U.EBN,z;&law[VcF*l6alGsu1Ze+ck7Dgm;9[*E*)^)&WOjY1@F:Kt[j%Iw43h~-j(!QSdc6=zEpPEC#e+I8E+ef[&)8ZLKpl^(Viutu5?EGaMO_PqR;6;^rOfaigms!yRZD/iq_-]p0&Nv1,ApJF-@lqWAu4UjlDml9Td5S52^_zH066lku9.,VV[Sf/@48N$DJn29Pe_n:pF+tZ[D$Y0ED?RbX(K!AL*i]*5.a[0VPGMSj#/:@AeA_m[K.Axsb)U]AQ1=(08Lhjr78==Za?&PI~J%R;r-,M=lyH$NWa63SBBsq[(0Vo,wr6^l0zfQ3rn=ioQ+,I[vHS55oS$VfB)G&9Bx2:5RrRD(o&AA2Hmq.x8T&^M2pRZ]?z;TT&zh5XM~AUw51Z^1GUNTx-n7!;YR8f1Q-~?e)7^soI49DkBOu$?.:.Gx:g&SR3:NNduScW8(WT@roW-Cdt.X;n~dyz8DN:E&y.k!m&!Tqc%z9#/n/xrI~qL8&^]CGQWpRJ2q$Qy0#So=7l*UKNOb(XmHjQjt2vx0$Z+NRyoAu[Ho_y^m%R1H5tu6GKMzHQT3Q773%]u)hPUZs9SuvtO(L-ZqL;nC=&)oI&_=IPA&_dNgkG3~!LqNMrQismV?+nV-m0([A,gKUBJp?Q#.O$/[Yhc=N5sY6[/d3T)vC,B+)(W.d074jbW(A4Hq;P_#GPdO6J&*)&:63sn(U%hrfh:V@QT$HufsSt1*E.QPjkMc7If6kAF*;dR7agBOYzLjZ:&hvyhL2n11%NRe2LLOKg=iAHo]aph9Kx.tH&WXA_DZdv1iG6%=O$Z:abXGUL#0u,64p)H*yh,F-~8e&1Z4(vn1Z/J8QK]KY]lYJe^H)(wIU~CJdqq#~;m;K)^NYmCT!$3S15$Us%Y/pSRjzgxFrhB9n=^W9jKS,clwH%+~ywyROPdR6/$/MwaE9Dtm=1%5pbKNBN$T3f95t*HzhM#k/T+@yaTQ-syE!5.3A]IG.;jadql3szP&*d(KU2Mf^8Niezvqy=%;iM?mE!crT6[$j+ez%hmf.sU?eMN#w:I0~mf,$U*/N%2G*12n&j0txJTs0MPhkpfJ+A1bqU%QFrc8umA#K]S6l;tETM_D(=qmcx;3ikU-0d0NAk5Yz$_s,_-Cw8Q7l9jHc2$*O;8=hVJAvs7GKN:!AUmQTfSABvet*yG2ft98Z-Mz$^Z7unM4!L#]v-.$3FkmYpy^nJXExq4+p;vZOUwW+5oqdm?jJ(o.k_t4+uL48O&LM6VarMYKMA591lB+ckm+0F7wXfcpRd4?6OiLrYF&67wDTdb%^(IM9zFKUL/?-a56s*F%5hgW5r6)irlL:CwM..l0tPl!V43]~)Gy-0Rb(Y-k#UWU&jV3Tspq1WgXG[Y5$j:zR*3M(M_%TXy5S56QHJ85WSq^8!)iR[)U(7UzvxB,:+O;OOjV)&[5^d,z-pR:r;Nv)SEAca!uQb&%KWxPx#709ZW.%3K9JzPvl*#!k;&6H]Yk=RY2WpvkkERQ_-[s+GbD+bfCk1U;Qg9E5sz#ZWzy)?RB%!!oSvjBH!RH4)uoDC_tm6/:)o?U0(aS?K7h0A^$;h]gQr1Zasa;$]t~.mZ6f!4NU@@fZr!s$=ySH3IKMQmZC,g[=_rZwx*Ike)Po,2$]sdge[+!aQvNZL7i@%YW+!B,17cxuA#X#?3-;z!Xl9nb1wBz1A1CcTona;Pln9E)La&HDibiEXXbJ!S?d2@-jP&l8^GKDT;bS&EOe4GWs_x&Hx9%0KsMqMGuSSWAWNuf[y*atuOklEbzu5hGzf-O~f(yNGJvd4DMu8q.]kOaPBOGv3W&20]4U)#E[JOo[qjkB@#d9CP%A_Oug[igbQKG/1KzzF6:MT(_Cr14R8Ql8EkhXjgfj#tAGOGOT280)^6#hC-&z?n1,0Q01=co.R+w#^65.(+[/ok03_xvZ2%X*v$;E?!q^WV=qZ~khyi3zO6U4NNdP0uHQWQbNP+e+)&K~;2+2r^NXuRTjWUis7Z+P&df4NdIFPT)DULPDO&^kW.0JrI2YUblAQob!4md#]YbX7vgm9nk04!h-2O#5Pz=Qk8s5T[MykSo$1(]wrGyo$2J.VaMV~f&[@yBfNQ~X*ylOmJg!UZ?#]C=xlf!lV$eYu7SRAY[FjMRH$2a5VopY@2s+T^H3aSu]o2IG7)+NCr^GPNGqB/?0GsnYUaW&?,TNDlY0lsJQ%Ad[GS5xx$2KdV((+I,Rh7-yo].!Kxb5OFRI)Uqc?ds-JsnkX1ZMVX3~9Y@Gi0=1t%*mN*^JO1Fd.N@Kc-uueMf2c^A#K5i$m4ZS.m6[QU2^xeO@4]rd,+SrTK@h_v&.;qX]rc1XgkyxCv2)yUIUfzNe.OiG1z(+5OURO#tJQ7M@4$Q4TtyH6U+)e#r&xsfP=O8QN!s$A.cPW!s[&@=%jvoIIwzl-6m$!q1^-1BLRkm?oKcdoW[z0Q%scfyc.F8g^MBx^BI6PtsI!s:97_UW%rJ~x&#3RHwOC@Qj1nN;V$ntblmCXl#+lwa8~Yj.hBhN_Bz~F4kP&gw8(hpegLzbc%F_g=.5~#1@!iE7gN4ucR?Hf(sE6zO%ja52&Qb*;S*6lfxiF[j@oz4!T-,5oci&?yI]/XK/9Hy45C8bO&~c&JM2c6~-QZN2=c$2!O:fY_kW%hi^MAvSmNUkWzg2e[pn4RTw8)FGhPJnq9a1dYvbQ4v;/aC2-rQDn.Yvy&k#i4tVsh#e;fX$VyZJwwEx.!z05Yb5w;72mEfGpk=zb9V[y(ld($vAL-AomluxwU;R+uX%+Ap!?mjIJMp~LBerZcWG2?59;LR.JL0cuG(*wWI^pV+32v3F1ox:F4]3Al[rH[1h]V5B4]57hkuL:0[ZBC8FXz2jk.kGw-f.m9&.._WaxT+G[x+ysQ2$xlL@mi])J+L5N#6jY.q$bn8mUC3TV,Z2c@5C8#kDk^U,LKcVq(n-%HI@cHHyGfs[&V/Xm*czrFbc5TsN:3?$xcO~.tysg4c!D!8eub=4jaiqiHal/Ez=uLCMW2OFEIm&cXbCa=/9o?xe3,z3Kv/=@/:$*Ixw&JqiQ6*LT&_/n;#x,,x5Xb4e/Aoh(mCQ8fE*jjA_7Ew2gPc-eSyM2.nU#O2^KA04jTkR0I*j#p-CJQYL]TZ2Q39C[uUjO49Lu#000aQN*Kk!U*Om5!yET.Pg7Gk/Hz~3zw,#dpavKeXb3:HJqZln=RQ88586C8/bC8zv1.Ueb!C-o8xAz4,_O?Umg9dwUwzN4x.H*5unhvQo&@Qj50*y1#LUI),&hb*mbTecQH$zx15*Jn;=ClJ0Gzmd4I#XgbQRGU$.gW/xB3dY.;+(gGb0@Ib!I~Qxum)t+uJ5^a)3&p6^]AM;8d9kcA)cksW5LLObrZ((&S#V!%vA9tNr_O8Ah6EfCY(1C:VfBg$d@/B%SteE2rd]B@D]Pt0/g8RvskoHmhHt$FoqQ%TFpNEHkr=3GB-NwrdIj2v(po1#.lqs/$F0B-T$zEc+f1I#1::FPt_,G]~*G05,v6-qgK4xj#uja#ddYv-*?n#Hx7l:~R.q*.:4lC;=@E7?Xly/SZcb+_PX4-RfWu2fqv+guOdl*M5SZwqY_#1+9eZCjLI?rQl&:qy%,),#n@XZ4_;ocBxMg1IL64J0c$30XS;&iIIIE#![tckDb6$rnsA~H%3M.5r:-,Q#a;%v7+GmN/FHzypWq++8R&*:&G6/eQ&%TAx1KSlm~^qc/1$yQv]$s4Fb-.??;Tqf*VMY*y2ZJ5!yf!oLFGftpw22iW^goy#-^^]t3&oNJ$C4+Hy@))/f)9G$[ZToA^&Z67ev^14Y70O(:iuV~c76!G/6ze_x9ajdX!m3Vs(n[aq;iN0b94QOtryG&cxFLhO~ov,F~!D_rc~MY1nT%#^s?Yc$y($t@M?Hv)9mpn&j:(i8QKhLGUqS4)oOjDds#ZzZ#hVQBz2,Zh^6K4Tt96jDK&$%&1uKCHuj1%)aIA2tfo?7_C@(@w+DJAS@qJru*AAeulk/t^5aC-^8bouHtAmmGpx3pkbs[R1C9I8i~)EOH)Sf6+DMK#yyPhyYR~zKM(r:wheOGr_FAVhcip[rAW:TxeSdR4=]Y06R.s1fAT%Btg4[]NU:-G[eM;QURn;zXO5iJHS&?BlS^c+6$K5CIE-F2FGnI/G~2mv6$XU!7%@AiG[q0P4LTa[1L8iQ$:RhZn[@[wAk^2/)8fi;m&icQzShCWg%r~F[lrnReYVSg;+j74pV7oU;aqq)24iUm^2wX.fP,b)-dY&pVg^Xr:wkh2rdch958T9bfoSe#g_4JZ~w4h,YzF0:XafxWoR]wQph-H=K!5iZ[R!h@@@c7T,s~1at&gNkbzqoQs+FuNU5ul7!;-uPL~8GVsZS.c-XBL[KVxYQ]E:R/4#8tr1(~_6RU4yHfCP6m-eE6BAYN2b%7hykum7/6FI2K8jW&$i,$)sRZLtqy9w]$%jtKTj!UVoA:4=zo&9gNIKp=9C1&WjK5!B[fIv$,Mag6:7XjbdmDhNSEi4nlEI7=x/f_rYNPqv&O4gN(p.Os17K6:.w;GQBYi#f5Tmqy6+Xi=hL6YKzD&WQ3sYb+#BMT!hJ@1,OP!AGu6@U4ha;EH:mNi)+2;)XZmpsG82y[R=*#bBV#bz3Y.E88yheai:&n3*p$u%o*NF2Q3iOit941in8T:T;B8$Zw63pX+WQm$1Cub79A?VCFGW@r@mD/8KI!r~QVl29W/EMGO_sJ=;RN,ZQe6gWGid1T7DKmYjtz)*)^q;C]DiLW&KEeHwNZp2Le*jQFf)!ee+I)w/*kZgEQ.,Vn?26SfiHz-EmUX21a.cu4ME@4/7EV%hZ9tNJMwgf=^dMoi=zpGcSYb[S7bN3t.ht0p~SInAClRJ%b3A8S1jnnU7Jf.+J;j~BYyW(N!%OoY)v3X,JQkypAP7.NZAV=;)i#]*D??Cdd5gL0;Dyzt8L9wic6!/%k,p0soS9Lovh0Jt_h,)_yb3vY,$T[)U4ep3pk1JL$(#5=W=9@NwPsyY^8a~1OGHTR7e*h@Ir(^&T!Ays4tcHXfc_4jtJ+kfJ7fn%Y6@!WBC#@9e/bHuqCnKsA3qpu?76^/@NPqwHHjtwcUw.qE=+v5auP,txfIr?kV#[Zc38e1_nxQfGqGxRBKn5QoZucrXEl]JZNxzoM[n*=yR,z,Cu[j-sAr6#FJ)O)3IS5#cnhQ5NhT//hx$[2O#H.XDbSvIEtvk$8JVeW3E#eYZn!j;Z2!ze)u?(&Hp@O0iLOjzv10ZzR3g-Iano-;6#GPhlNJmkLCC^oe5&%g25J2*4W*k(5d$dJmSx+(?+,$gN9cBGQm6xqZE4oE007aZrAOfGMf]nJ((VPSGC4GVX)1i)nKngYB5hWAIG~o[M[=VWs&Go6?x~SXcoOStphCd[^%.:+E#K=Beils1TS)(gOgv2;#G66#vK4BsoQgma=?P]?QJ0pXQ?W~eGqv/Gz7.!a]0DMkAPWq+W+Q!eIu0kAfzDHWx?MEyBdOa*H/J.~D(4kOl##;q3WHQd3DaLy8Fbj=(jixZz;rc.4$lIq.kHRq.v;+0f[o@:&0tf*)6_SHgAi@qKb+wQ%0?#Joj]?$qd@(=Jks.@JlE45WUj!InLa9X#0H7xtNzxam8c01R00ILEU==/&5+WK^YVUBM-DGF=r#+^a^8qw7638dBM=GtI?yn39N092kxZ9$U1Wuh-yIW-4Gkow,2xh/FXFC*u6yBGSTk/B,rXiK;2sf*_#eO=_wFRNN#*4LLUQA5m;)PbdZ?eaZMBi/hr&f.BtiJ4ohd)]=0~ZaMM63V+F3SQEsV,]p.RbFS3bCdMNJ_DHk1(r:1gpNU(Dqirf6n.e8(s/6-q-^jBakqq2b9[y#7SZKFKL#D@m^,!hao8pm=S#e0!si6VHoWx/2wU?qElvOfB05^7TXdm=G#v%N6W#-gF~ql:gx.(lwc?:pTYf]EknlQ]~^U3,?^,BdwX^nZum6n,_MOHc,V#OX*4Rgf)vrpF7/]$t]E2QrGsSxUVlMGq2h9_i6-ks,EkmDjDBCi9E..I9TrB(!p4WY+nwnKjgB*HqH2~F^5=:JmPdhDuRZnA0bM_?l-C9G[e3[bJd?(+P~sKk(zP&TQ?V[ZsuvlxGI!I34cZ(-NUUHxHc~0lA;-nKF0l($6JkQ~hyN^p9F-[b&eL)1h*:y5:R@)HK@&#Jo=PK)vriVZ*HzZuYFM-t03_nwg4_BFaF[EaOW5nlNziblw9Lnw4fjWwv1OuI]hpG;xX6;+Mze/][94!vJ=hpdqS[n52nSSvoaB_zg1dkS9Z*hOjq*MOs4KWrecYd,koIzj14-p?aJHno.J(^Yakh,8#+Qg!HQ-bqn_AD1?t@-)E8$?ddGqZ:2D@[#PXkNH7XFS9g,-t[JHRV/=h2@,BKklA..ZfT@3Z5wPRleC&xiTBX^zeQNyKo0DH/v5bU0VF=mWAr057sruOQsYA&OYyfCOospRhL-n&1H#k&iK(D:Iu-P/q]39$E_iax50dP38RN+9_119@F%ZABG[EBLPgJd?VP*L9xa3c5zG?(?M1y-%LmZ0%nBRlz.~$]9?d[Ucb-7v/cwhWoST~QEk=!y_3lF*B1RcjCP[WFd5QY;J2=cw3zVn#F7k$x!zzP0~n@bBEY!-LA3C1;M65#&;QU$i)*0/gg-ZrSXw^8UnrRbH6=[tKR#]JvWMfNY$:hAfpJS4kW8oGj+0(8x/:~v(B,XVP&G0aCXfq;/G!g@%Vbj.93.+Wm#cwo-ybwighLJ^Mm5aXwE*BY3.^P8Lm-9G;rx3D05g,Q5.?1b3o#__yVCn-lFO:/tvC1PUL$%9zp@Z;+WU.YtY$r_FTQz~ic1c0j$W%sjb7D4fFBX,0EmIqSP~Et]1L,5wmlP,-sVgq8[suqh*tFh1K^U5NDG*[s027n4N^VY%;&Aa]Xj$T?uQqCsxuMT)Je-PDyH@,f(kw@1e@h/JAlE4pSV/bdn%_%Q/I*^xi4ARj6M5M*f]y=Xqmu^YxXhI)+P_6-ZR7Kj7RI@N+r/-Qx;Tc4IC5%.jY&H48*U]t%q1WiO5==t%08ln5ZUXHb*Oj&M~W!s21UuKZdjerJ))wys#nu0slFm6FoZ9/PAh,y_9fQ^H(!KU@RKju6%NUK2Npko29H.rL^ZT;j=!b7w~:socEtW5(s!CTuK2Zsag%yyOVIRvoB:IvG1V.$HNMZE.^M1Smz&OP/S[TlAa=Ir2(SjkXmq=#rZ1TCYM^bS(s+D4vG20a#-&#xtI3QJrSFn80l$)Q6l]J+^9a=AM^tHg+*f$2x0EGtmq1*o;pzH3xNu&/H8o#e#xF0VJadbpyohO6TYkj%3@9zxRrs)0Qbn,D~hKP,~qe!sq1;ldh.oxqBa4^Lmi@^&Cjv-5qsvQ%P#8wq0t_*:Lp^G8cQHwG--MJdW]Kb%l/G%Gx*W7M#QnKejW-dw?1rbUR&*&yZU6hJY~)-m.7t/Fph/e4~j6+a?yVt8LKDWqOV:&7a94c;afjs3-WesFSHTado3I]uU$.;Av/WW3LVg1$P_Kpl2/_)VJTpiQT!%^o&b7K@%@:0DOUWUMK()TYyC^1e]cjQ(*[XMfC8yM+Z=2q/*)WI+,5[-kifbZSI2$)2(5KCC2^4e1$=s)cS&8?K47-=z-boH2H8NKQ@EX4z~Rl3mrf)rm:/WK5V=@5w$KU=@dai)X-jhk//z_Q*lXIb=,tSoiL[7G@Jz-zMT2s6%+yAlY9/1vj:px_$Ogy[,!zn.c6PQ7e1NH;5C8dx.)iXx]rg[=!cpF&8YPkVSsMy?3tX]y^7~fS+nw_mW1]#OUmSjFLNCus$I_F+!BkU5(;:A%[fMI0?OC^-#8MykE&Ml#+YAu+MJ)NV9k.;8ZRBS;ozCkj1z9[[u)~.-*DsX3b.DRi0?(4L(*RL38*lXfFCU]Uam1CL%,cAyb.H*XqX8k[R^R@gfnE^x*i7y-fIM:z93NMhM=$bm:JLs8hPHAsDJBT?0GrxaKp,_u2Ok:FH(QyXFI~xfkwjibVss,/jPMP=VsT9[PT1K5&yb?#tDlT+84nO12&I&LF5.hf$#.ela?DD$0o]ZKDYsv:5r2DM-:ADL$ud2rDh;d%$1VE$$z)Z($RpOs=*EFsz8tAUEb?:GA$Z0QC&C^?cn3fn*Ib2Mq-$AfkFyeTzww^h(r2])o2r4N](%Y9&*%ewz9/z$%6)q/!0nPyOkM4KKc=coljf$D-8cL6)Rl%88A~,&$j^$fJWZ@VQjvE_%bkH+KiH7U@Z:FX1uCN]4TjX;O)dM3x#5%d*O$UfKg=0HItz=9D/A(:prLLG(=@Bz4]0&y2mvq^VJC;s7EKPlQF:G$fYw0AgNp0_OkE#Ay-P/HI5pVH0T/).]rGUHaU2OTJc0h!qnz8/5!t=2U:cR/g7LH*W)4A~iNh4uwqodbXBbV/002NK2jHQwzc8zmwww%xlA~mvf7W):C?_cwtsmx1fe1#xY(:??A9gw&OU#RW*M%Hx&qjWY3mbtyEeK_7W$W4e]7ihqpx[%#/$*^#l7ShYz!)dhM[_r_5]fW.D_sdQ(iB-EM0.dvGc:J1kBmsHTFUl/)lBLE00Bj((nPEPRlYdOlGa*ft&0H!Rc^8RDul6qo_wN:xRgVh&L2HB-rV~3vKp16WFaOg=V8@Gh,E]v!9u)6.c#pA,;0$IEIxJ3BQy77]RB$=f+USV!aw%:,sXCi(hPL9XUfoNvIZjY6lK50ut)!X^I+!&C-L+%66Q)#N@Wc8kBrP($&!r?MoUP2@cWAU#*]t+/Le0$bOku@B;Pvm]Vs&r#*1pH.jbtH(O4h^U5Sf*,n=U.X[IqT#$?j3Js5]L+ulScAy3Lk#;TlL8Vx/Yz9XRBt/^&ug(k[03&=@?1Is8$IKYJPL=/1hZ7)RqzH$@/ks7pJ+!:71D!nO,h=JN_5,h8,?=!ZfH-a@aKh7yaNs609#P$n=:IBI~QM13f4-gz^uVULQ8*$gotJvFVQ,G9&9tMK8)aMh7EnQF0iv%%?J2i.:Vxw[f0XaR?BCsDFV[K3P76pQa*;3@XOevMt=3:Yl3Dn=y?40ZcOJyQz1Sykmnp1$R5mI:gfD;h0Q#w+oKs(o/OwVK2B^RuczyR_+hzBNa(YS^Wk+[-xN59i-@kQ0(N;oXY/10.Azko%sU/eIm1Y,b/E6f11ZsTp5W^FpUysbjYem?Q=6*T*8:@Rbs0E/P_jF/Ilk?n)(BV4i)v--p5&]!Sa+i3v$U9@Q64U5DPGA,ogMllo4OoY^Q)xi=mHTWkaU3mXMCp-.LGeA]v]!mB!3Sr9O,ZpE1rCLR=4vsP#tFtHx#5eSDO(PBrMiN,dgh23s!2BXHG,/uKJ.VjUTMV*_/(%]RQm99,vOy5?5cPnL5+_8ppTGj~8n@iC;3JaX$82$OSYF;wZ:/PL01;8D4KYa8b^3^*d34W725^!_]s0^;e88e-0B2Ve]7sG?1b1?,.1(2.1359wK=)?g65#:dSwQb1F^D/$+yhOuLGd?8.39#&[3ofs]ajl^t^6N$4($B*@?Jyx:IzA(T1I]hmlPX[yJ@p:Y4_o=rk1v@2mry&j~DomN.arah%LUW13qa09#DunQRWN[5[gkjp[ifhp)fy![UZp?YivS?Y1DvhNKnW~0lRL$ml+&/#Nni]Zq-;IH7CY*OceJl-3OzaFN=fm]C-.UEtZg=+JutJBW2cc1X2@=@8Ko)](dOS2vkl(=XM_%i6gul*4,!!l:@*(^NJlnbMgUG]J]ulHU_NXcp2y:h5qEYIV:XG;4_GV=!E7otBZ4W8XB,z:]U)SmO/mka=06f9Vm@+wq:juo0M^4J;O-i#E1X.D;kvykaC[9TxxKPo[BB0AF~&HX^3Lh-R6FY[qhyCJUD??Y~9HCvI4-$-^BX9bXi$=?*]t*JeCIvRqV.o=)2QKfq:hxA4SVexiE+Rrv%/(/PDe?&w):+C#laj/ks*K5B:aFK*6EeVUlhcJg?s?U@,m)Cg#ZIW1a-u]P;;K7/T94kyV]fnb0]VEwA#kFz=dV9dc0%k.BtH5ZMrq?rNZ((_+*Y]Xum7,/E1Ux-=SaIT+Rqqh[sdI/(RgGA&_u#Yc1C]$5)jqIMylBounYnqLE&J~VV@Cvg4[#M7Q_K%Kco7.Yu[Nhm]rqs0iov!^3XaA*C@j8pqAWQUb87p$.zh-x9gMInaz+NLBzC!uw+MYS)@+u2WLFz+T]=+38S=QdicE&bw8kqP5f+PLW-diMnuIJnIp/G@3?ky/n4br6QGe%doFcGTv$5g]iN$b-DBzTsV&/AtnGyE338!HxNbx0w)sNuO^.0N_;_1WZpMDd#_G5A)mk/Gt^BM~9J,&yfJNKbh+!^9BytJvOh%CH6-cXdy8R#$Dn:(4@*gIH4I/X%6Kfko?U-oM%o5?Gq8)s5qXX)Yxb57cuI%pO6MW$Em6;mj(y^D;l8mvbz8:iLkIh@=7=-umA)GtO6D%V2HsAyoQM;#xUp)K;/2I0002s01/W4).2kz0jLxOgb]?waAdI,NZL)2unbc@3PT$i&x?vMRyK8Y]XBPnY?6kGz,WCJEQ%M0G9fE~il8$/.oTY8.,l9Dv@xdQ2Dc+jp%WNGR~%+;%JEy1C/Rd#f(gR/ej.L3fx2n=i/o4DuM/Faq=QZ8aZFjXJRS^71jXky0BGt9r:#@^IG5JLSKe:#T)pp]n&5/y%aJOA(UST[wq+Xdu&IO!ZOeuB(umm5@)y@e7uRI=i:FQsH&l#jyk+o#nwb0lbx4kR7mOsNJLI[z$Ax53OI%DYkzn8r?[ifZP:/i:GGDfN#]tVi5h-9zuV_qKv~REjWRLq*PcN2&!h[#FU;m0z;@P(!%fHnrd-6~4bbH,%GWS+N0)^2SC1~MwuPYg4ZVCpCEg!3YwYv:;C;Ng,8,ZtkMj=WXi3jlw7t#O^c#@zejcdFfNet!yuBAHU)Sxxnvd&m9xs5Im],TM3irXj*zy&sncPR!]WwpSwLG7^moyeh;/dJ(^/?)qB:HYka+=Mz)4#/3.]6/j6zCZC2JX$*8#_]*1@(^ly0jx+kfEOkwB*KMw&;jvSKm^5lqLCt*L),undA6nU5CY5ukq^NxZ.,:JCLZRpgjn$p04*jH?kW*/VXhIN.plm&J7DRgEru.$PEvqmw.xTZ.Jk6X%mSDuyGn49plAd%QkTgx[Nd(6h#*h?z~.9*Lu=1x1QA)Lp~hnY06.G]!!coLf^]Lj1y,HDhDB:sY0tgzBDGHI$?ga98N_7jS5DB:qoC0u?2M2SAPWH^3;!OBdcHk)nkHaz1kf-%W6o(4IFJkf5erlc2Z$5Af,ds&+u,-ttp[8W0K/p=vWyFeUcg]&PG,Igo5U^iJQDE40vwO$Fj_,W,K)v+Lui4%#otnM#-VjG7j[p;0N=!&u)*h2UWh0HQ3Np@GT]Y/g=@tRDv:&nL(SNN:9pdQF)$VjNsvI%;TY&f(x)HsLr;eil)X3y0AN!Vr_r*FxbVE8#W!m)1@$s#e+[W~S+nP.;0@7d-Xu63PF3czup[G18H*XzEX24c?S:2TflO9ebI#TZ%Z$-03M4I,C?T;fgb?1oK%*sk]r./lE+,*x-hm8vkEsF;amWl+uNHtYpN[!u!T$dqr&5:*#3)hOb^~%vH79E8D_n*/5&%a!mL(V$iF)ub&93vh3C*[Fc~I8qAAri).VKM=fozSdl!R2Kp!rDpl#-NNwS/e8cg2y~d_mm)$WMvjdVDyhEZE=w3+k2(80#2Sj!BxNPQwg~PfjdSKe)N[or3A3aP9!lfIu&gMhRps61[3UzV!._E)s:haLqvVnpm4,fB)C)0~QQO/;DW_Y3ykRLd?^~ZKI?M,eq:e;y^(-yo(g.XLfGm.##00j;rAISa&h+ZLXF&@xJ[uG&S@fqQ)+oACHso#o]Y.:(+zQT7*b=p;c,7gTNbC04hppMh1sPz$Lt[8y%UL:Ke4o9hQ]:oi*%#.!pH~2#?],35TBg)9K6=b%~N0cqGza@wM%L%FTn%0pmo%7Kt^#jv~~+l$f6)a+eZ])XrU&=9;q40T:M*R@mI7&HQ&+zHAs,lm-U=)2FE/cTDSdp-Qss81jD@ME#~W%Es;R,5R7V0_zR--!1PTyiXQRs!aagp2?0~%B(R:ev1!BfkMS1RGmtK-gvBAKD7T*Kmm@$KeY^e:$AarZ]*!gn6S#uDz;CHKYSs]!6HaQ:6c9XtipZ6o0i5TxLVB-cA]?Ze)q~Q2f(VXUzj./@V9yD2=sc~6Ll#faU&1y:KCz0%:6ElsnO?uR3q+UGQ_C@-hvDh[NEy$VFi8j0wbPv/HuZ%.l1H!W,+p@0,,LM](sW2==WtM6:IRrL!1(m0^yUe%3gQ^Ue^e5%7q@yQ!%MG6uSx2[/UCqjla5a-c?#2k;kxx]y)P5CP:p6vI!AxANTg.2#BOoW9Ez$z)%_[[B;Ebfb2YnQ?;6]72Tzbou)Do)oTXF.FRcvr1Ig!6ue:nCiDZXxS.J=OSfTx:]L+eNOz=8iL6CIV&1MIb.#3L8=FN@k@TU#dvG^:Y/fDD3)Ee!88A6NI@kXS8m2NiG=]z1!HplkNJ@*@7LA5btnk@~HHg9S1-m9)QgIAJy3T+?38B3,S?eyrHeo#uDLW9]&^$Bay=Kne1WiHnmoLV]B$Q-leGF.oc#hv%hwEu=f/d%nFpu&q6p(_fGj_H*fze0;H%K1tgge;Ud1hf3Qf:/Sc6C_[j.NqGjXgk9!nv!AcSncGZd;H=p:nb=Qs^9P)q[?wqsL_dXdiLJ:gZh1pr](+c*03Ma&Rs;IP__d[A51Tfwm/F[GM!i5n,Vrx3SmUOE$;9r@!puiU~3pY0k%sANts,/_:DO:xVTiEkbDOBJMc2MP+p2C,=O45h7*jm8(6[TlB3W,e6M20@d+m?[VY.29V_qFa#IwB0G@qHh6nlg,.rtf+V[%jt^E&$x@AWP(+/[=Y~Uj:5?czc/o:OXauy~5DIdj+9sp^%@?53wO~L&hp@?q29;+X=J@NZBhBjx001qfn8780O3*5JUOf&Su@Q-$&F*c*hw:WSU-qFG.5mD8Lvp))k2kEz:/Tyhtxc_O,1(f8i@I_=5M+ss?Mv_OKqj$J[^COuxMy(lM&VpffJ&tF$O-h6ed4=+HB(fXAb;e7P6BYs0n~)gk@tBFf=~..h6]:NF(OAB#j#X]MgP42fNmoM4lXzcrg0y-wKRcO000D:CF1CyMKdf-qh:j$ICc54uN#FC*fEeNy-aJ,lM^cZuA^mLqH[-YN+qg67_4wNguGnTV8CSz#_%s;Sey;ER6ty,BoN#vMvR1l/aJbv%]~tEKBL7zPGn;ka!#,/P3B58m676ME0Y8(=5+/n5fnd;$Ar)854tIsT/(Qb:L~@_c6IaGO+BB,,~]*rKx$xh-K*R_81H/42QhqgM2@tMcaC%IWhX/dk@XP;/n(_5olG#,+060:$gp&FD[48?n#Z7gc=C8qn3zJE&KJ9~dH*htU%#g,iNFQ5KXHEmOv4]oveebA-uG@q(.(YD7aj3J#,.Yg+C7^3[kPNvIz-CS-s22LiETo0E63/?PF#2OrX9meJ2~=2v%w?rXaDB6AscAk0H~2eMk[b!?Z=q^8H8._#Xll+QWk!e^H^[;T+D$zUmoQEdMv^o0Mkq1I3+@kAQ:oTSoG)Ef8YpqH(7x_gw]w78LhfsXYh^vwxc-607G0t*L4L)fOpsd9om+T*a6i/oM.PP7,e#g9VsSh#o5;[udR)*p8B.efTz9!3mCqz[W1Zq5)Asi),o%OdwO[6,T/QBfKl*?CuB~-cmN+]k$oTm@K7b?dUf4i5mCTekP:u%ha%ZTWFKGOjl1lW;4T&QRKxZTm9pglC-%/xjcz$NqdJ*m%S#+/O7.hQ3aG57g((sv.B09@9Hq*2Ci+puN3;JWc[*G+2.BTHB*zmjv*4wCB[d#]=/yS:Rq+5W0S4+on#qM^]s23:4#6t404#qH:tmoLj@zwGLb7vhm04qpowG/Psg6V*jUWLSxvZb2=c[[~7JL8/$z1Wk1@8OJ?bhj5t?t%o?ovE/xVAv@za9q-N;bJu!;doFw26ytV0%U_i5[:&KzFr&Bd4#D0rt!n.&!4M@JPf(Ilz,T0^*nQs).~-(g2L[BcQ?.V4IZOSQLWMQdmX#G3^Sy9?S-v*/=j!ftVI:1TGCR(h%_Oq:?^-G/N$G#W,L^p]_,Vfg?D85kvYR8UGQ(0vK?T:b~V%KuRFKShUNj3#+%Fv&:OL5Ct.Zd*m4x6qfpw-=@u(bVdyO&n_8e5cmKvXyMd/f%N1E.QN9]ZOQPfZ7cq,7(^2_.5ga$4x^H@=25aSj!h6k&kt%umGlr!WfTw_!OFCbg;mC#1tW(j!eU?kIhvp$yd!@MvEjt?hacnPWacaaMugJt&SVOA-dyIzbi!FN!4(xCoS0UFZC1CsDag*:2E&(4ghLBkM_u#AB-BO=jGaAQEm*(Vbq:G]OhpT_4H3.lcB_kUaNxKPE=yZMFj_l6yqzV3Lf[*N5p,Nm9RNK3dcG9oQl;2Yae#jp]]Z6RFcE^Qvl_$lKh/7=-tW@R8%L)%G[~gzFeV_-D*gmaV^DWOw@3H?[Jv[2A)!%l=e#Lm-WjixtQ@:xK1t,-F!7Pn??w:aT;8Gi4sm$0LNfca?XaFSmXSOhKauXStd7v-]zm1b9FZ3r)u9p:@@wA6FM0A]0HBc&G=PUq0EjLmj1tIOZFG=..2UZy0e4Pqf1vwLq4n7]^Nq0jf+[r01E*0Zi@l4%8]vxr^3t*Nn.tmgEvU@E5*I_5-]_-Ec:U+Q]wyTOSPZPbvd^UqT/$UuYQFYji4h(/*[-D#(z*0D94DkwLF7_W]b%S[,)0FB4GxJ4IXBxJ1C[eEt-&2lI6k8LFg$nZ*#AQO0ycl?mZeNM4[qj]*K?*^4EubxH$oN82?SrXiG[Koa9++vT+cew$U&5AJJDzOiZ2#:,[l_)$bbLs%7CDbR,w*9B/+.XI-e6SuPKtVrpD6&/~Eo8xwgLex&AAi7FFt%i2W!:GVDeg#i3oAJ&XVJXNa=SL_S?kf&dN#o6BSfFi]427X]iUM/-z#6ODUh##)PmMprg1EEp,BS50E=xWLKc5PjtPllG^+7#XzL78W+I:uzKUfBS3VkVu7mL8o/V4Ko1I7+P9816ho^d3U3(W?y6nEVS.~q4;IXGp%U16^Vb)MY7NS,u%;:d:_F4W8L9[mHKKC=8[@epA$%bDE1a~U,$*D0I8-.G[#Mft5CV=INaQns_4PCE$7-&)q(2vzm#3^=z)X&fn,oc9Hs(uT^bfP&$T-@B9Q,^7Ev!nGdbn#++vZ1VVYyAZ&gq%.madIeNx~R7.)8?j2zjYJ75mu@!6BC92p^e2FePoxw:=U!zayx,zxxuoB^2Z]S=-H6zmP0Kb[DTlgI_wC8@_pRVn?KXIP80X62?KKU6bIBAR:Q/dPgl=_4DaE=C~?(%]_7HRzR3!Patni#0:8o6.A(lcJM^PAxRUN+nj?cSq@Q@m^OCdmQbwbf#SOEG*s?luBf55[nDhknbP=W=fMX*e@gWQK8T2%md.0bgv%+mro_XfP7pH0ZJ#35jS?=kq=ABP/D3v2U_rdj8vhz?SE0hskou7G0X6u6j6nQI5^*kSRQ#6k4P9vi,m0SU-cqpilQ4lK%ogZOOT;PhZgk601YVrTThxq(,6;qFF:h;Zbi_Wbw6pw]l_ws$O&Zp6zCMjtwu%#N7,GtNqxWdZt3$^!sVi+&N#kNsMO+[I%x:Rd~-.QdB1PswSS2[KmmYv1i%;cGJLXeA3MPV3.3z299Li(8mOQyVTccGcp/Pr1eO2+Gl9Wl?IddR%Xihlvb=%waK0c70018M5H:qtghz~ugNVxkb4=YJ.QuD[@v-FT1-*akBQ?j-ga$+C%&*]LlGp&WBo=uerAw-q=laOG,O_@!psx.=.i]Er&3=[:S/@ekLC2._P/hzvY8~Zf0=rwp5EH_tkR=OMtb=E1?Ttxv$.m*VevIQv!JvM,k^P/PFsu,K5yoSWiWqFB,),WtD%9k[uoOw15m/(StVa]ui-kW/+Q.5#M2_%Y0dSpE8).:oC@;mq.h~2]3$4C.+xE?#sNO3LtsSQ!Z#zdV)r%NX1*Hln+%ZABnc](sZM*Q=I-UBdp)f@.Hu_GIi=TAa)ZdY9mIDd%rhovJUSCXeiZ@10v)g194wQn?F9[L1y7ocwXo^#L]pp:#cI[wS7PyO8c5,TJp3DV-NtKnKScL+Hnr*Bt4XW6S2X)c5V*AP=9S[#[.anS#4=%e3A.A,&%P$w8&7J8!fj.dK1@0[!E:.X%(oMwqKM)hJ(hmP.z3h6-7po05Bk],xFsOwp1L*x8x^!lJ/=!pohRI;eo@FkfjBEiAijpwmhb,*A#ErO7c.m%%rP:/*;/JtWj5.9_V6$Kr9F4pd3~:.BWeJ*1u45K#0G"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0296Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0296Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0296Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0296 : Input :=
  mkInput 98 2 .bound
    (185424639161639542730670658375411930695729953709168397472581618403726876129605513 /
      1360936996289436909609860417256430435034393650220633099250000000000000000000000000)
    half0296Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0297Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0297Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0297Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0297 : Input :=
  mkInput 99 0 .bound
    (13785718307141405465885983353237286261028093 / 62499999812499999750000000000000000000000000)
    half0297Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0298Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0298Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0298Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0298 : Input :=
  mkInput 99 1 .bound
    (21654938272141217927825504493226638985692887273681015903581379 / 147128324805952316265158695603488285125000000000000000000000000)
    half0298Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0299Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0299Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0299Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0299 : Input :=
  mkInput 99 2 .bound
    (4712264547727855884116728080632314899633177252820241682518348883222320538835997 /
      34367096140831639619168882328250672563194760509012063125000000000000000000000000)
    half0299Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0300Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0300Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0300Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0300 : Input :=
  mkInput 100 0 .bound
    (358245075434000539452004431407194147198123 / 1562499989062500018750000000000000000000000)
    half0300Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0301Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0301Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0301Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0301 : Input :=
  mkInput 100 1 .bound
    (157996100485316167284036407815484433146032068212728408626919020617814063121868765610841 /
      1135462509532860009666974179273078110516432508294647712832992500000000000000000000000000)
    half0301Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0302Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0302Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0302Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0302 : Input :=
  mkInput 100 2 .bound
    (292576768305839080329626722094672377653733090599000784457248291639025318096657 /
      2270925025878495096969433649454457169396236524778005000000000000000000000000000)
    half0302Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0303Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0303Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0303Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0303 : Input :=
  mkInput 101 0 .bound
    (339415715199753863948346595253867102602901572691183 / 1388888895833333336111111100000000000000000000000000)
    half0303Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0304Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0304Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0304Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0304 : Input :=
  mkInput 101 1 .bound
    (11031490996553607857100171071113520138622437221414642964120203007153156589446730351653 /
      88939179520929844187489235658229564140298468548373586710752500000000000000000000000000)
    half0304Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0305Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0305Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0305Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0305 : Input :=
  mkInput 101 2 .bound
    (1973335552758506686511477284097854677942218772290286564585499944684851141061 /
      17787835975337312738847098087034305176196914414462375000000000000000000000000)
    half0305Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0306Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0306Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0306Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0306 : Input :=
  mkInput 102 0 .bound
    (29894964608484318734057673389920136697345257 / 124999999625000000250000000000000000000000000)
    half0306Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0307Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0307Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0307Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0307 : Input :=
  mkInput 102 1 .bound
    (29925246357073755199369718959756718482803626393470025442728412818858357631536110561431 /
      251994341975967891864552834364983765064178994220391829013798750000000000000000000000000)
    half0307Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0308Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0308Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0308Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0308 : Input :=
  mkInput 102 2 .bound
    (615567167617798800116842116398417334963252193845960795890089150567357 / 7559830327317509550597564439977401899770698125000000000000000000000000)
    half0308Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0309Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0309Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0309Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0309 : Input :=
  mkInput 103 0 .bound
    (39679165489381369049186784030727425845766231637193731 / 166666665666666668499999999000000000000000000000000000)
    half0309Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0310Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0310Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0310Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0310 : Input :=
  mkInput 103 1 .bound
    (651621825971640608172213607520101561101945708231051226431205073451417843976163 /
      5039886864718792160885017491724762759907393683944805000000000000000000000000000)
    half0310Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0311Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0311Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0311Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0311 : Input :=
  mkInput 103 2 .bound
    (6280258812868310958975972661854485161300849557660353328051443260860741718709 /
      53998787674276409157532061684181804440675596798817250000000000000000000000000)
    half0311Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0296, half0296Geometry⟩,
  ⟨half0297, half0297Geometry⟩,
  ⟨half0298, half0298Geometry⟩,
  ⟨half0299, half0299Geometry⟩,
  ⟨half0300, half0300Geometry⟩,
  ⟨half0301, half0301Geometry⟩,
  ⟨half0302, half0302Geometry⟩,
  ⟨half0303, half0303Geometry⟩,
  ⟨half0304, half0304Geometry⟩,
  ⟨half0305, half0305Geometry⟩,
  ⟨half0306, half0306Geometry⟩,
  ⟨half0307, half0307Geometry⟩,
  ⟨half0308, half0308Geometry⟩,
  ⟨half0309, half0309Geometry⟩,
  ⟨half0310, half0310Geometry⟩,
  ⟨half0311, half0311Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0296_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0296, half0296Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0296_check : half0296.check = true := half0296_accepted.1
theorem half0296_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0296Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0296Rows = true := half0296_accepted.2.1
theorem half0296_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0296Geometry half0296 = true := half0296_accepted.2.2.1
theorem half0296_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0296Geometry = true := half0296_accepted.2.2.2.1
theorem half0296_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0296 = true := half0296_accepted.2.2.2.2
theorem half0296_source_rows : half0296Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0296Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0296_source_check

private theorem half0297_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0297, half0297Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0297_check : half0297.check = true := half0297_accepted.1
theorem half0297_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0297Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0297Rows = true := half0297_accepted.2.1
theorem half0297_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0297Geometry half0297 = true := half0297_accepted.2.2.1
theorem half0297_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0297Geometry = true := half0297_accepted.2.2.2.1
theorem half0297_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0297 = true := half0297_accepted.2.2.2.2
theorem half0297_source_rows : half0297Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0297Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0297_source_check

private theorem half0298_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0298, half0298Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0298_check : half0298.check = true := half0298_accepted.1
theorem half0298_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0298Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0298Rows = true := half0298_accepted.2.1
theorem half0298_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0298Geometry half0298 = true := half0298_accepted.2.2.1
theorem half0298_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0298Geometry = true := half0298_accepted.2.2.2.1
theorem half0298_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0298 = true := half0298_accepted.2.2.2.2
theorem half0298_source_rows : half0298Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0298Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0298_source_check

private theorem half0299_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0299, half0299Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0299_check : half0299.check = true := half0299_accepted.1
theorem half0299_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0299Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0299Rows = true := half0299_accepted.2.1
theorem half0299_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0299Geometry half0299 = true := half0299_accepted.2.2.1
theorem half0299_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0299Geometry = true := half0299_accepted.2.2.2.1
theorem half0299_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0299 = true := half0299_accepted.2.2.2.2
theorem half0299_source_rows : half0299Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0299Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0299_source_check

private theorem half0300_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0300, half0300Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0300_check : half0300.check = true := half0300_accepted.1
theorem half0300_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0300Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0300Rows = true := half0300_accepted.2.1
theorem half0300_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0300Geometry half0300 = true := half0300_accepted.2.2.1
theorem half0300_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0300Geometry = true := half0300_accepted.2.2.2.1
theorem half0300_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0300 = true := half0300_accepted.2.2.2.2
theorem half0300_source_rows : half0300Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0300Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0300_source_check

private theorem half0301_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0301, half0301Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0301_check : half0301.check = true := half0301_accepted.1
theorem half0301_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0301Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0301Rows = true := half0301_accepted.2.1
theorem half0301_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0301Geometry half0301 = true := half0301_accepted.2.2.1
theorem half0301_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0301Geometry = true := half0301_accepted.2.2.2.1
theorem half0301_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0301 = true := half0301_accepted.2.2.2.2
theorem half0301_source_rows : half0301Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0301Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0301_source_check

private theorem half0302_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0302, half0302Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0302_check : half0302.check = true := half0302_accepted.1
theorem half0302_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0302Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0302Rows = true := half0302_accepted.2.1
theorem half0302_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0302Geometry half0302 = true := half0302_accepted.2.2.1
theorem half0302_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0302Geometry = true := half0302_accepted.2.2.2.1
theorem half0302_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0302 = true := half0302_accepted.2.2.2.2
theorem half0302_source_rows : half0302Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0302Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0302_source_check

private theorem half0303_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0303, half0303Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0303_check : half0303.check = true := half0303_accepted.1
theorem half0303_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0303Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0303Rows = true := half0303_accepted.2.1
theorem half0303_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0303Geometry half0303 = true := half0303_accepted.2.2.1
theorem half0303_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0303Geometry = true := half0303_accepted.2.2.2.1
theorem half0303_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0303 = true := half0303_accepted.2.2.2.2
theorem half0303_source_rows : half0303Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0303Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0303_source_check

private theorem half0304_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0304, half0304Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0304_check : half0304.check = true := half0304_accepted.1
theorem half0304_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0304Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0304Rows = true := half0304_accepted.2.1
theorem half0304_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0304Geometry half0304 = true := half0304_accepted.2.2.1
theorem half0304_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0304Geometry = true := half0304_accepted.2.2.2.1
theorem half0304_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0304 = true := half0304_accepted.2.2.2.2
theorem half0304_source_rows : half0304Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0304Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0304_source_check

private theorem half0305_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0305, half0305Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0305_check : half0305.check = true := half0305_accepted.1
theorem half0305_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0305Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0305Rows = true := half0305_accepted.2.1
theorem half0305_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0305Geometry half0305 = true := half0305_accepted.2.2.1
theorem half0305_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0305Geometry = true := half0305_accepted.2.2.2.1
theorem half0305_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0305 = true := half0305_accepted.2.2.2.2
theorem half0305_source_rows : half0305Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0305Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0305_source_check

private theorem half0306_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0306, half0306Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0306_check : half0306.check = true := half0306_accepted.1
theorem half0306_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0306Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0306Rows = true := half0306_accepted.2.1
theorem half0306_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0306Geometry half0306 = true := half0306_accepted.2.2.1
theorem half0306_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0306Geometry = true := half0306_accepted.2.2.2.1
theorem half0306_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0306 = true := half0306_accepted.2.2.2.2
theorem half0306_source_rows : half0306Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0306Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0306_source_check

private theorem half0307_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0307, half0307Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0307_check : half0307.check = true := half0307_accepted.1
theorem half0307_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0307Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0307Rows = true := half0307_accepted.2.1
theorem half0307_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0307Geometry half0307 = true := half0307_accepted.2.2.1
theorem half0307_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0307Geometry = true := half0307_accepted.2.2.2.1
theorem half0307_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0307 = true := half0307_accepted.2.2.2.2
theorem half0307_source_rows : half0307Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0307Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0307_source_check

private theorem half0308_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0308, half0308Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0308_check : half0308.check = true := half0308_accepted.1
theorem half0308_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0308Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0308Rows = true := half0308_accepted.2.1
theorem half0308_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0308Geometry half0308 = true := half0308_accepted.2.2.1
theorem half0308_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0308Geometry = true := half0308_accepted.2.2.2.1
theorem half0308_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0308 = true := half0308_accepted.2.2.2.2
theorem half0308_source_rows : half0308Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0308Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0308_source_check

private theorem half0309_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0309, half0309Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0309_check : half0309.check = true := half0309_accepted.1
theorem half0309_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0309Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0309Rows = true := half0309_accepted.2.1
theorem half0309_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0309Geometry half0309 = true := half0309_accepted.2.2.1
theorem half0309_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0309Geometry = true := half0309_accepted.2.2.2.1
theorem half0309_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0309 = true := half0309_accepted.2.2.2.2
theorem half0309_source_rows : half0309Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0309Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0309_source_check

private theorem half0310_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0310, half0310Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0310_check : half0310.check = true := half0310_accepted.1
theorem half0310_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0310Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0310Rows = true := half0310_accepted.2.1
theorem half0310_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0310Geometry half0310 = true := half0310_accepted.2.2.1
theorem half0310_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0310Geometry = true := half0310_accepted.2.2.2.1
theorem half0310_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0310 = true := half0310_accepted.2.2.2.2
theorem half0310_source_rows : half0310Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0310Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0310_source_check

private theorem half0311_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0311, half0311Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0311_check : half0311.check = true := half0311_accepted.1
theorem half0311_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0311Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0311Rows = true := half0311_accepted.2.1
theorem half0311_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0311Geometry half0311 = true := half0311_accepted.2.2.1
theorem half0311_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0311Geometry = true := half0311_accepted.2.2.2.1
theorem half0311_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0311 = true := half0311_accepted.2.2.2.2
theorem half0311_source_rows : half0311Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0311Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0311_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0296_check, half0297_check, half0298_check, half0299_check, half0300_check, half0301_check, half0302_check, half0303_check, half0304_check,
    half0305_check, half0306_check, half0307_check, half0308_check, half0309_check, half0310_check, half0311_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block017
