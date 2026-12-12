module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N18.Lower.Residual.DirectData
public import DiskCovering.N18.Lower.Residual.DataDirectDomains
public import DiskCovering.N18.Lower.Residual.DataForce.Block025
public import DiskCovering.N18.Lower.Residual.DataForce.Block026
public import DiskCovering.N18.Lower.Residual.DataForce.Block027
public import DiskCovering.N18.Lower.Residual.DataForce.Block028
public import DiskCovering.N18.Lower.Residual.DataForce.Block029
meta import DiskCovering.N18.Lower.Residual.DataDirectDomains
meta import DiskCovering.N18.Lower.Residual.DataForce.Block025
meta import DiskCovering.N18.Lower.Residual.DataForce.Block026
meta import DiskCovering.N18.Lower.Residual.DataForce.Block027
meta import DiskCovering.N18.Lower.Residual.DataForce.Block028
meta import DiskCovering.N18.Lower.Residual.DataForce.Block029

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
open DiskCovering.N18.Lower.Residual.Forest (CheckedDirectBlock DirectRecord RawForce checkedDirectBlock decodeDirects directBlockCheck materializeDirects)
open DiskCovering.N18.Lower.Residual.Forest.Data (directDomains)
open DataForce.Forest.Data (forceData025 forceData026 forceData027 forceData028 forceData029)
open Geometry.Basic (length)
set_option maxRecDepth 1000000

def directData007Payload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨48871, r"2mw./0^Nc$paX[[xWERD1Ofm84GIYbL@^dt2Qq+S9i9t,eziQ.vcFkX;ah9:uWsx0uDiO+1pX$QP1YtLuIm$BtGd3n:h8a.HTPJbosHM@]:JMAYiD(VKH1%SZS8Kbf!%wrukUW;Xn[HO,;$&^,RkCUjgza)E]qQd@gEd?7,0pO9^3eo7#=)vus6V6(Ks4zAhRf63$TUUs4m~A2cWxtCj-HqM;;kM7iI?.Oa$,%0[2:(1M(xo2RI[mLk;Zm=~^$%*=6KP0XzT&5&_Z*1.[?DIRf6iK)V.t2t,Im=BkNPi3@*]MhJvR+x2i47jMx8axcF[?g:/-G7GvjFm!IQqII*P;X57kYlYnteWC.+cMZhg)z#NEzMDF]6Zjd8k,XX7Ztsa1M3Bi^0i0lp&$[6#K,UN]R:%zEl#pkfZ#Z^vMj_j8bAZk-ju6kH-SBge&p?,@26@e]SToQy13V&I26[mr2-=ouI[A3BP)+0pH.tmN[[;]G4M2Q~P3JE2r+i9EB_FRp4C4fX:H]5?&LRzT,N$Nxox9b_kt,)xz+D(5hy@qL?~eT+VG^lPAYqJ4j7=/d[^5zoV#6~2Cwb$5@1@Z1iD]I)131AbKq[s8Y7F#DYz9.f379wQpF6-R=h&a*mkZC[j1tI~/$ha&5MzWH26#(0kQwjT25_Ix6=J_VObQJ7n1UJfGmH_m&.u0nD_KWgh/Y8CGP0mE6G)i^9$+qv6h!,2mgT=*%s^DEpdpJyIKeoH(ShCrMAWzviLfBg131AvY-_RoXTMMvL7x3ksQs)Co0KxJI0PB!XP77vFcZK4&q4jso]7kSi4&kfyasWC8TkV).,pGr(K]$,B6tWh0M9T^XTT;b/^ImI-6a]/ae^o:11[)4Gw3YY]6fvVc3[MPfKLDc0d@FOf~gb%]agjn+w;(p-&0IfClf%@.3Ab(+QiVW,ie_*Oj[89yGSnKQw9(tx&yf?:huSC1!5:9CzuPPMjUq5xot2PF0Q%=PGbXTP:K!c3iLO81#&25CwL6w#_*#exvel6M^!#/D1@;t3!;:sO4/tlU4%*H41_IApkfQO;E@F.!Z0&_B8ng[fVwbQ6Cf.tm.yv0D8&gJQNa:A8O94lWClAh0h~~JAVKMqbYQkcyF_Lk1//PcsUy)b[l3gEx9El~2qef0UAw=$hzqhPj28%[SRP.5T?L-(C[jbM2$9iBFkK:+pm%[I260ts!3U-n(Sq;5:jRtxeyA/ug3O=1GR6zAXvB]Q;7=7BfSv#X-tH0D(SrdL0?Ym=yBJ$JKwxCR-0z4)vj!3/0(bxmJMo3wcj%_TF%eM&Y[^w2LZy%_mP[y$85JQ400r5D!xjNNRKx^;7e)+(1:5y,L:F(,15-tYXc(IfLYIvp3sY+oj;LC5E4l9z?jCViQYwV%I18f&H9PtziHI)I1]gthK+G3m+6ExIF3:Rr::+nJVk)8nI3ptl4v2-w&.nESfV(NH!JLY)h5!q?AiI8m3$TLBcL*_Zpo+M[00Qj6W]H5FNfm+w]/s&G:,s:d+K9K(uBM2)3@u!zVrn^Hdr.[KL~v)@9lK]?L_u*~(Gi/p30n7EcZe;GEJs!$db%?ZB.l2MqXx1o]sy/Ug6tp!x*[lP2(24]-4X^C#209qtRTBY%u+Cd(Sf)wL_qLSR:TXq1/.b72rkh,g6tr(qFr)m,v_@t-0vRL3$l=%90-xm8sILBLax@XZ[cu,bbn+QaJ!oUVB$q^K,&WBMkXN1tPao=3$T/p9SE,oGhrEwFzCVxg6w9KEW!/2B0ENqHpnjGy.HvM=?yMU(SxZKLhft=jNt-.6JTAiR;tRcy.H*Q0(E*r(Sx_bx.6b6ydYBuATEpx2ZAgnCb$cu(J/+uAgc&23$qcN1Y_=lh(NodRABN&5Mh=G+w]S9L/I:Lk)8o[F#&c[F=w.,lKpHWE]se-!YqdXxC?5Ph9c~KVFg%$5W^cY+w]S9T@4p2b#K+cK9OY=Ho&@WiHI?#1GELv:;Pl8-w,[f01LARx+Vg6.XOlIuop%Tau)PWMlo_uG7GsT%:wQ)BG4hGfVwb&qitYukX?q_6Ic.E3$X:/Ac(Yx,=Xg9yMBl+g6-Ys&.nTdK(iRRrj6Dn(gm17U4+zWxI*6GF6**7q[JE4x6=_/z.&e5C,.d0(%tcD$hDMfU?9#$F~S)&-y~93i(yC%7SKVS262QThJ6!?#lj4524K$+Ff^5xmdSw5aX[,q=Iju7afB%r0gkK&XBZQC?jrwQh[53bVJ(ay$PD,G12~8!JfycQdM,r+.Xpi9uo/b:DonHvx)p%Vbp#pcXBb2gwy,$BGvByb133Pu/e2:N?#eW/=M4*LdSko;,xp$oxk9_)Ji-W4fSv#YdIo,p?j,u8h[fRfU?9#&&&U~dItF-ai@n8V7qCR$26/:869GH[FNX$wUqKA^26@:ML:cej]Sarrd,Oq[gem9,T=%C)b#,ZmPjPF)K8x^EX&3NAtOjv_ik&;Zc3a:xon3V29y6/c,k#wtcg6s:0$eXp&M/N6&!TaF@(6?kGtfIg!JdJr8Q~LqGtq)5k0S-M)qu[0f?Q%(yx0uldN73v1YtoFFoDJrGvNmMKxe-98N=*=:Bn@oJs4pC5,]L]SPbI]6*@tcP3OR87b0(vF$D(og;f]^gpnAM1B;c7pdfhb[k:E#SRR8t8R0YgHz3cDF+~3Lje4WLgqaw!JOBoH5IqwCAbK%_5[.$xy096:P,o,_pPK@bKSnsARE&5d00TV2zKMXIJsAUuVlp6uxF+KX3BPOGpJwaZRo%CN?-cJ2QvPh_cn]%pMppG@db@;dxfwF)00w!4eG:sZ6b$hO1R3bcm[o9s62Jgw*NigYVu79@-DbFG?9hnN0$2bH]i%Z,6b$gD1R3bem[xFx6TkpxaGTLE5ND$@VKzo/9Cr!4(VQm-BRU8(0M9U,qF?V0JdJ;QJN^%8o,)@0Yt~)yCrHniU-s1BvOw;&00EwQ*=W:L0W1IoAK1ZWp$HdbU6=aiFcZK4L~xPOj1eQFXQ4nwgFOTA7.Z_odt_ky;htREG+DSq$cr]HAkSd/b@1Q(hF.ljdfUD.2?vy[tPJsmj0_OEG4tRvOi(kzoDgTDK4C-gz)JuFd_Av:&2s66pWe9Yy6VQDUwxxq1?hA~%wD^jUw6i&BUDhY0kbfppkO6]0mfowR1KN*?w15NU%_Iz]p/3#7kp~THHK#Pv-&S,=IDcKJHa=Ctut4#3)tQ9DG1jWU-sVL#t!faLE8~Q!;ulihiw_H3Q]&8Cs,=vF*R;x,)]t7PF:Pn[[H~=U0B%=oWaJ~*@n&kv-,Vz-__yB+Auo6c?t_)jj2H68)3o5HsFJe9CHeC1@D;B9A+dsIMKK$aielLP)6twy9XR$ZoNR;y$(1,:g;^DldIX;%qmFT3E%)Oh%=MzM(]vg0d[;jw_49k*o4L~WN$.T02gKz1(*b^U5L12SVs6j00DMkGep2ow2k/!+hDswh[?ZZ[XIx8H^T:6FyEpK[XMhs+FX9(XqdX4A:E9y3%G^;;GEv?tJ)pvD~R9^?x!Uxetg0h+6F+ogf8y^M+87!0d!$r!XvNKA%_R52r~lgs]pzpyCx0Wz:W_r&I0JdFjRGc]UBYCtPeqU3$T&BEJ)#q,~cYnMrfD[SrNn@KEc%(iK.D@ysw8/F0Q*v[x(]kd~rc0#Wwb*-^nr43+:oD!Z5XJfX[?_ZWEoNam;NAQufDu3qm-t.JdhTk4%6J.dh8Z$?-qcXBb+M812,+Fw3@=bVFWEZP)d+n]^zSi6#-6u]2zGB0zNR/W2p(yVcuW%O@X1T?L)DZm:GQRl*0ewgTv(S8jKuonGAUVRA.:MC$/[[X(T^L:6QVcE2sB1:5!k7esSLn/ltfU=qhZ&J@W4T?L/F-;Ow2Mec!#!WVQ6VRr~$7=Gp=bHxD_7e*I?gmg^Yvmh;UFe4%$!t]/TiM9gh1(,k=U4)F[0e1a:T=eIXl&0i:M;?ro0d!$_R)ATf7kl*wbVL^rk.uFhz+D($0d@DvFi7c/9AGYt)s0VR*hF=L7jM%AuwB1YL5EiTv4#-H:jSI]q9DsQ)&_4U1/v/87,V%s=BkNPi3@*]Mi@*33wp2=1FA7Lt^Bwfb_+:wAd1.6BO;I27::ZG00Qj8W]H5FIUSM&yb+Oxhfiw*%,9!Vk~/~O*bAc!/zul)GNSK~,C^=5S%eyDQLeopT-c[T#To5HtGBz:POoowFv/sgU)zAX3;Q/z-4X-+46,^dCwL2?7ic3opu0fK*9F/J,53]dT?ME&kQQyg1.[:Snn!p.:j89O1_Td[8PgZK7h:b@LNi3jUBTYhb$f%ohH)M86U+tCE]c)87kk:?++AIFi^Mng5IYA73H^O)@cwfa=-oIPSPbI~-S5;QB0+:0j10k?4D!Ih0iJrGhJhX+X3PcAkaxuaS5Oi-3^It;Pw#Ycy1V1Xk:n[Xz,Jg_j=B;Z1hisolpw]FbYY_NSj6K2F=dr:N0;v^0d!%eAPq#=wTObu*bB2[fV(Q2!%&Ynvql2wfbC,dESL+TQau6]m.yu~KrY4yhOr)!1B;aH[pE5L3o;T3%NQ/gLkqkhvkh[R0(bxm$Q=cHMjHfrtPZe7Vu1N0k6@3b0@;+NcL1IMXpd.jRs!h5#wNjUQ+eQw8)SQgTQDxhP#0tok&??uxJSG~00DMk.3zwu0RrrZBMs6%)(3baF2xWQL/l-/MjPaO1)FdegcEAi!tTIbe1rwq1/.[0F#=amPvB$/U7%tB#6q4x*R/r^;J@R0i#bFQ,mdKLnL54M;8AtUfR+FP*@4ifWPJn$Fc(G~!V9!bpvZ@U2LQVQ4iGNJqGA%10d?o?han$PEC2/B)WK!_1/v]j9K;NuPB2DBz^I!*ECtx2kGZ1n1/z!&L]?Em(xdbY(SeXIM0R[yegp-BF2)=s(FK]XU4$5BF5;rhaR^)Vi2RNh0F2B!3$O[bI^%(69AN5.IYAj1@F(GK;/bBnU;qS8h7j@g1O;c?W*x+T1h4/XF5;B5cai,dY]3~A9j8!5R3kAFuI_%fI/$WA!=!U6o&W-uhgOMzf5ZjYMn)baP%g(XhmjxxJOBmR1:F+;4;-jBSO6n49a.&/0uUEwU6?]3-1j;A5(6YI0U4NkT-LMGb^AluxgbFS00r5H!Daz0fk+XU7e*gMfV2*.G-Y751ZE,#ff/G~VfaWGMBf2))&]7=7e?.S!=jMs@lJ7B(m:;u02gx)i=X9=5As0.SO5#NnF7oL2@Qyj8JK@)-1a+AK?dGbVgg7gO8?0O&M-Yk#0A)hW*^g=1n:YC5IVF:j6lf,Xc_NHyFkPj7kUODM9@=mIwvG&P:bOs77]0[u;5;cy6,OgXIH$s1m:65y*t2v=(n5X6$];oj6n$p88hHB*9b4dC/BAjUGd+S:i5T2:CXIY*LV,$LFLx:;R)dSh$$fgaoi+vN48)Fgh~c=2;7lC%8WsYU?9-3Gsq@MyW_Py6fW1lpO_M?FcQE4KN&61evql7K@Os902%p+!JYvu8RQdr9r70t3:6FD&&)ze7ztniM8qek13W.226]s!Aw,6OumBn6-^4ecpl68WAkRo@#4M2DmH,eu]NbMf[a[7*gol9]02$?X1~:$-XNWW7&q#crG;4%x,V/Dlbk2?64,q/L?oU7Bi4g(_-Af0O)EVd.KpFVJkr-uWB0xc&4Ecz80^6[m8S#m^8R,(5h!Q3QzyQyfj56R7NSxvakw75N13bh-#]iZ9ClEYffd+a,#v(+D6S;piPlPDp@8~54X5kt85tpw_zi&o.F0Q,@PHDezip#C/+W0qo5i&)EcmNFZ8Tuvy&yX47KKMr.E51dgBI2QZ6LE-4j12L,uMF;&Gu$()yX0OdFe(;rXPAnTFcZK4&k$$Po]=.@u@GWs026tL#%/*DXW_5Z&(bp_7bIv1fB;=i7%]*l13X0E26]%NBLt0s=BkU+K/e!m66?P]1mX]YJH8:@67P^=NZ@hp27Y2PH,Jk3l7=b9K#ct(?AVy)0$2bHCh:zDc2G0K=DOLDo;.pgz)t[H:BQee-6a]^afsm~4DP%JKNMQ^DIMj*3Omw2F&!j-Cx8IY.*%Y(AkRqz#CVbrmH,1hJme1mdPrph.dFde02$?Z1~:$-XNZC0&q),ZfRZpE00TV4,id&oJtT945/j7qZG$_$Lc/4k/!0GQ,/Yn7FMfzMB3WYWXR+2MXLaonzkzF9c!)kH)HC8BtHnG1POpl0F(M;AqIH0_L1qwL*mk$XF3:Us::,PIGD$)L7z;8kTd~#$#6e~uz%BqTw^cx/No4By3!=T3FopeikTAjvm@7pNx,lgryP^P[I6+nrGB7*,ATG=UF(xFMEZ2a#It#d.l5l]#0@en;Kq[U0Vn*_~4p6(GU[9kki9sat6MO~H7;?,n7iB]M1/zsIDI_mUYk-~jW)NMXVJ[SVUB6HlL@r3CyLDg_gcxB0Nkl+h0d!(ikw96WL3S~aT=eNtWR!/%=E1lU09_j=64FX#2KWo3MV;L8NN62c]V,jG+x0.qUGLuoml9MMIKaCYF-I4_U~d4rU4:_vU[bR!qXBec-_f7+BRvo.6B0@oy;7U6FblE-D~y45F3e1cm.iwjSRh?K85o(8Hn2Lufp#cqvLKAlyD:B*z$btJfV&u7#MF^^ey#%O;fM^Q(~szacUYRCE#VA$6l.$U[;Z4Z#TnrNtHwMAPOpr2F*YQ&VtIhNbWup]*.D!y]q=iVi3CL/oW3/]9Pg6hNp#NN0i0rP1vf.N/oy1O&p?__=QEE=/[R!v5;/%vz,JhoEsz,OYzA;GAkRsF#N;9*fyM(kGz;RY[Z2CE,UV._k9Bq9n1u#/cKHW.6QWFJCwL6w#u/8=!0m7u7ka#lOoZzB3!=XVTAC*qU4%1fGNS[9q5^yDqZ7hR0;l]_bD-T(smmxNB-Wx6$(W;yQm:PDF+C*Cpl?WAodXaGA]n%-G!p@wE]so!0-rqdAiG4w07%9riTNgz6I/z+3owH1Esqi++o%A#g99Sj#Q:8~vpxdopz$JrEVv7zT1]mYB%1*$=EOJ?0Ah:^6e3Nf2KWo3V0kgt?+9(1usH;Wk-1pOLnPcFfB;HO1EOFjh)KMI-]-=458?t&4uN(m%uz[/3E%)OIFc7^E]su$bQbhr15mf3Ax_:0%&0n^a!x[sm.yv63owYy%!Fnlq~/o8NzfIk1dL*k;hs;IU[O=e6fikplyJIn.mzXyGxy57n52;+6TkpxqIS@RDv8=J2CNC&v%XH?CxbzJPavngC;gc2R=Mht=HRyfHe;hTp_t+nFz/JmN$k(x0iI%(*;:-~!iJ@Wpp8u=-_pVA23;p8o,j=FAT!E/5ND+PVwy;(PXGa)UXag#o90_aPWeC,ph]Kq8OAB(27C2zL:ceV)fZfU)ziAfS*X?Cd3YtMR4+w$6#M4f/N(x/:+!V.-J/4xnk(mB?UnD_1fdJHFdRlIM6Ik(+F&=0S9oWFeZ==NlqpZX9BzTtqP~U9LB?CZiis$26RZaj9P*(ZftWbLGz:w-aiD4r7)35]2OCfa#(bg&ktmP:%m#6a6uAM8.iKYXQtd!ex$/q_WTL.na2dub:eL210h~k](L5T@ucCLWR3#WrwS=99e#)rdf?2_h+q4U;fV(1j#Z-7Nf$jq6(L+DAgpN!Fi5)276/G4~2bc[wXB9@!D4AuzIWp3a5=n;#Vy-R?!0Q3TexfHxgKVJVJjM.%j6_,@E7yqwt=LiFW)1b*j@@Z;q]=Btj[~,8Grm%WDN?ly2N]aN69GH[5R4YR01hxr1R3c^7@5;)HEh6VkwLSNhR#e4jh!ii6]1rhcmNFZ=rHZ;/_i.2lA8n:z,Jh(-gB,z8pA$.gr=]902gK_3^Iv4oe&peT?O#C7jM.T5M94SWVmtthxcm_@RZENgaz9aMk~aptWR(k3$!q8:D~]1XQy:@05B0dmmBIF?)C5O.fsd!uo/cHYK(MFrZB~#4D/2ZaA%,m26#k]0M9*8#ekIvvu*.DvI!i3Ad%h+F.~V]KedCtF3O5NN.VJE#fX&^f$jq67e!631QD4qMl58hbPli/2rSB!;fYkw!V55hAj/poRHF-L3$qqNCIWZ:sfZm~7e*^k.O@Rn=Vk&*Dsctg!FG!^(FL1!NUoP(@(-ywK+rTIO.sYIsv^T@T]LdJ,L.o#yLN~$]Oh@P02BgZ-T9$HQ=viPDuQ)/1.]L1fHebb48jYr&I0Ja,OCtFU2m&#)-r_/5~;oOz,Jh:hyzhJ@(7hDnFnD7-]$MK2l_[SlnnGv1R3d77[2kD=HN0?&=lif26&iho=iC#[7FszUEoe2R+szh1=+GPErhF#O:h~-qGAm64Dm42[2n89Z;AF-JLO(ourAlw8R)i:AkRenhA=L1ewZ[FJ?CQeA]/xB+pPf3L7ySILq3&:i*YL-j$8(D6dCyeXY0Uc7bfA5R%Jf:p;#CSi+L+Tj%)?T2Dx.sYd~ia615Psz+D))RL,z9umJ!o7%svJg6tuipe~Q/IGb1+wkTy[ZV1ZK&oOZ&U;+e8o+8bnJu8BNB3B=T*d;PEF$U=e*#Vw0rF2lrO6(Dp0iI&!M8Hn~9PB_#Ioel+E[+Z?4e).Pf-nTX;D!etVpqZs;_F@YN8$?&O&H,aUNT$18:~+W3owIi3IEfi9oxXWVx/&F)$HCECs*0K7[zg]F6Y2qh7d7;VGKC^AYp@S%X9@N,mhrz0Xn^X/*8%k8iBR~-RV/00d##WQH(a.x7xV%z^z4kdnJSjZGg=(6A%WX3,E(I&oGn126@fyfX*-AU?CyT5ND,?V)#oC&(]H*2pPg,8R9]wF[;IpoRZ!.Vwd~v#sw^uXBfVcGto7[!%m5adk]0k?s&kYiDUu]]tWbAu3--eaS&?a260;i79QPTvPuSdWdaQJGmKx!$P9Ae12~_1jDtU3@uIK2@^nTMfF+m,&4A7?EI6PsJ@9(QmS_~W0@esBiANu.;E=fT!Wp!WyMCB13#0m/p4JA4WD;j.zTwC*=0M],Jg8rCo;[;]z)t[HtVNqdT3Q7RWVAsUuuDcTVhz*]vI9I~OGu%WmY5;e13bnMiGZE_IoN^fbF]SzVM%I&8]qzo0b$2j+3+*P.h6t!=E1lf(K,d0gGQMv/u2WCTH,7[3!=l.w$/wY1:5xxWx%=[lGqRz09_~G(J&LhfV&XDMktoZ;fc,n3%BTkh%Vov[XIZ07jlTr-^NQ@oz?CX3wT2wg+?,9L]?_;7h+ym#gf@(JHTBS3p8%A/#VhNCAK~SfVwe?fz@gOv.$&?U7%@U!Ng^p(Tr&/0cN_fT?JFW#J5I3aCJs8)eF1!MUWS7NCnXlE#k?X1.]Ool#K(t.RC7JqZtBQ[Uf_*7jNAz&^SY&./.,q#zdC=o&W-u1:T8(jFB!9,n.3T7#Dd0xQ0Nx7iKbKOa$,%agY~u3$$ek5M7]tw+kviwfveax55lD+liA1+m%-qA$Ml$huDJcPW5_Ixe3+x7e+FqVGH=N2-4*#,vM+[tKGapPOrOnF@tCDFwKH824K4gFgXR.yU&2SFo3%VxW,(UW[Vv7Fc(Kexx?8gUFI@c3.R(MF3f:6nI+I5fCBF?I4,~;mq:y$3%tf;fq.3(h7ohMgaz1vW-0~E1h4/X[%;v&5Eo%xn9dUG62Jk~cbqQZI!mxY00DMmFj-@01/xb@GvvEO4R9AmK^tfIXq?-^Pkcyq&/T$h9Km,O&?CZwc#V*b=zvM7#Unbtt=o_I/X^=%UIp6w7@%B8CIVOhF/i4v(US2HzyMvCk.l-]u7WzC[-cP5FCy!GcE17N#*mkpmH,KCOkz@2C;&B5g5fVx%h0&rT[$6SF]LHyC4d0WTNp9G#SE,M!5La!#x%se?i8lCJlV#PJNzM6TVVc,?;Wyp3Dx*+W-Eo!1n:YC#4=x=CGsFH0J^_$#lR(i(15!*;8c~.0G0p(x+XxgWWLA;KLy$~ABZl]60d_+Jotxx$h*,vI7QxxTI$pn(Hw+CtKvLPPOrpwF]~x]x-ue(2#(AEm*]_I1:DB8fq.3(3%JT^HN;M%umCRRI.yP~]va-QyD@gNz$JhHMz0twU-+Z]BO=CE9U3QiM0RP=0UrlcyBOG$F3:x[9Z[X(WK0Nv00Qn~t3bd=%$OO200rE_R)K()p)f,S00r5N!Daz0!AKogjK(&k)E7IjcZ6H(it$U)zZKrE*qAXo00QjB,id&o#0A)eW-W!(1h4/X7iSlE+!F]8zyMvCj22)L0d?sGjma:PJOBmR2+b1#8/@%EuWf;u[Xid,H^T:6FyEpKAj5u$bT]q#rZJ)uQKDn6j@nguUBo)E#(1r$UyScpc1$dt:j89Q%pki&Xeo$,UC-_%V1T-@/*IAvM@-A@lLT_[fp!qXT=eIX2kq2/b[W8N/[hg&tOe1He7Nfa2Ee-8*ht:i#KVLI02gLAG)x5W$%l^5U=nYrq6-;aeuymFt=.Dh,@Pof=Btt$n7hIkIy1WVUEQOvtU~V;cZ*n#[0n+5B*Y2Ta2G~64q*]m(I8/j=q2?;A:OZ$n29:S0@evG;sbXYfFS]VOh[ao0d!,AWM4$*3$cjoP+g#A;_F@EF3~t2#3m*n*MPb)0y7]ipvViO/*JkCb%DkLZ4fn/1O?3_WY&EEQgB8=(T+JWeG]w&Bn&Z?F:ZjmyVdeu7AIHaT?Qt(UC_tevLLev00.1uxmYgZ/*K9SfU]l#Hs~(my.aKgf?~jV(T,s-H4^(F([cB0]Xn~n1Q[PE.$$]pLDiKRW1viAS)&1T?$JEn7,S2(9^3ek80eE4Fgw6qjg$d)E]t=EcUT,;q+u3$b[c$r1:5w&?cQc]3X$5tnBakT0@;^3iGZE_G13h,5s]9emt6y##UNdZvmH[n0(bxmW8]V03!=!kn+3f%/z/pClOPdyz[GdiU64g.WD$]oW3)@!PXGaS0y9Lw$84Dqfz_Afu^#9F1ZI2,j?Q#fJOBmR*uw4s#K]B&uop%.(Ew_pzh&)jLhcZ?8POY.F5_rF5WBlj#-iehw^c%;WTfi+3!=$Ku!zlAkr~1V9=N-*2ipL.$Bo/h%ynOUUQW)h0&xfVq[x)Q^5FH;x92-:y0a!U,*ngKe+I1g@vkyoUGpb2lp2flRr*f(JOs*0+b^x+gdO1x2eBZ3@e[jq;wMHN,7:&I5=n!+SPx;!/rXz^sKCq~1K6wzd!_3.@e]KS;wNof5i._$%m/ZLbVUK)03OAVgWWSB2fAis4^L4^c*&ZA9N-~SK*g2l#s(y#$1WgyZmzzY[PtR@3[n]~zfr))=0qcw+=)WtoMXsL*u;Vzc.sCnXI6LC8;=?E(%,J+u.Fd.gSORQy1Vn,g2W5$@FdpV[J9=^jcxl*[)-hxee~UR0EL6BX1=K$e(SzxDKo/iya,W[il5yRk6U0ubyt1oa^m1BdQb1)Z]T%iVz0LBxC4wWJ~mhIJNTXRd5NE!oZvW&W0mdbIKjpdIM6Z]hi,wW&.Y0^ppFhSLIfOXaTxQHP#bH&X[Krs(=hMaxeDCkL?hZ4TlpRHT4^!2w9[f$/q8Q[*;^f%7MP$wx&*H:ys8qsuKH*a)C1#mZ]:HeJLZsNNjBH:lnF4;-xXwa@n:irj/ck#+o3RtU4D0uv#a?t2K9UC]SE/MeA3K~g&O]s-~t[E#wU0TG_7RZX~T^.)4;4Y97a84ii_P$OBfoZK#/8uKypK$S^H.1u]htq,@+nLMqh2)a1~gyqHM407xp]mUGq]mshgYoJ&bz?C/T[Ds;LO(--SxzRh62c3SXT8a0gi!s&23DSNFT,@LEjAHo$QhiHHMH8~1G.L:6QRwUPnEa)%yR0FFI1-~wH[)(3bD8O9s7N-#Qu4mkAI1aaxD826J~HE6(b]fonpnsmXoKyeWVTq#/Rx(S5S&N1*N1Ymi9qye4.NCQoH8VCa[=#e0,,]9akcg/j/z-7;]gcJ*/0RrdE82FQ7Fgw77TG9f(U#7,E%FU2*=792;1RR_@H=EpX]N3^qiL)0AU@Fd]OmP;,R37iu1CV:a+%vyxx=@eRblL^8$+Uty065Hi/$HxM([q:Arq(z(O^Wq7n[j~13rNS%jCFy^1GG:wxPW@?c-NR.0m1H=AcNgEb01P_0(bxqEi#9?9@hIdw9^7O@9o~E(_3bJQHij0lF?7XTTRqJwwti:Z8vaaa&G^1m/9wg4)BXj%!Q?RAlD#0eSf2:,b4qx]]07hS5^LE[^eWzd&7-6fq%1r,QPE_o8dyg69~uTyddvhs1I.5XoJc:?yP[78Y:e[apv5/,^*l&cg?@V]#~#6wlVr90OB[-mF,^_eFR5=I04ZfEi.A$PWixy-Eoml!GedhJ.NW^unFJ*Qenm&)WfF-&bwcI[*07K/L&G^IG6rA3SrZR5QV1:WB5)W!0QLR2&1~%1K&OfCXal&fgbvC2flpbkLftDJOBq7M8n.zIKcq7aif-).AE*O$AVk5J&b:eY#lXVo(*JTPC!ms2Sj83c0ot89~8O).U^S)$pb.(lLf))ahU)UFcZK4h:)exrzju-PE,(aoUkC]4d_/Oz6TiQE+7r)U~#:t$Rm4BphotbxsVY#0XzT)9:l_8,8r!Ux?shrbmu@@$.G20-T(*Bq8nHpX2ACp6Q2,]z+D*wL-.hXjYGtLK;V;AH^jccUYIP/0@,-Hq62qn1-pTe;?peKfSq6ZbYu/r:qPGX8G[Kvvy:NTc^mp%5Eo$+83Yrd7Hz-;5MirOh+GBHbYv1v:p.%P3%UlcU5G@v2+b3Kf9H@hTmE%d=BedB1!qQ2W_sOB$O1fY[gDgDMCn1ma2!TKK*fwtkO+_mvH/S2Hop5hDiioAZyLx3!u!@x$Or+cR&:Q4,aU]M!qD~f6(.k_H.4rp[/5z@.M7l0PI7F3tbqgPBj,;ZQgZBpSptP-6W[6DzycX]sODJ$vIYvyIllYNfB[YTS.bQsvIh?HES+IO.?-&dMM=rtNbPVY#aBok2DNbmn;bS&=MA%~vIu_651na0anG?^vI&o!Fr9fq)&q#h8Db[hj2vMYjRPTp9B3MY5fR&*PQXA1oroagJ0L-E2N95I#R0a/Uqz6r;K;35+IEJEwCzC[Y1-xX5p#rJp/1-l(X$vk29KS&ox#$wJCH?836YR,#R68[D49?XQ8ey~qG]cZ2a~)6IlyrlfsUrobPP~t2#3mF1B@x9oE&JIl1mZqQCrdq*JoBie*^MU*#(6@aE11#y(jiTc0qyjBD20a&h-#Vj71RdY/b~AOE2d2U.bUres!#a;1O]nMQ4C=ChS/UHbLO5=$.nu!Y&p-j~NIP]xLkj0!wcMKr4Degfb0;5M&z/-gkCz&:,1ah=u@!kc.F#eDMy^PTi1=At.czTlc,op+AIPcWi]hAvi%Z[Qshyo%.m[AxQb,N#qmD-75#v*PCdZL/=/6eEI.&1Trv$Nk6g[WGfY(0tdQ*eehWed=C(qXz=6J.sKU$D.N;C9@i(t2=_i&;7(]&3Y.@K;m;TGki1kuCG?;,0SkiAN&S$(ki:lRtn,f=)C(by$Yv1DQu?.b0D#1G/W57k$Z9=$x@Sqe]rk_w01cJ.Pc=L(klcLqWb_%qFeAo7DGiJcftwhcA-BiJ#5fgQ$Z]BkR(fRq+69p4hkZTxkn8_HeDx1KPeqXMMnZ)3j7~5d7;~*99B6=kaB,hNAmdM1hoKAXFUI&RKt30_kob6.eD%*g4?5E#kpO)5r1nYWupY)j!T]7wiU?21J%IN%6dkh896M;42zJxkG8QMeHqn6MsD]X(,zEcy4_AIq&.DPH#*ZyM!5&(B2bO&Ikhwkp1I!1pJn$W(ZuICE,Rba_yVK$vcc-b)0lUvb67i;VWH3*Z]igyH@BvKTYSRcC0u)3en56%aIO+dSfK&dT5s/9~V*_g/FkH^sX=cmO(;Npe1_7)C@CydEA=k[c:OEFO)=usWuoe_kXe/vFL^9gz3](]G]NG)X7p^6FWswj76ny)S[@FBWt0FM0+)MMcarOU:=IBT.Rz!jG4HNMxJix6P&jU&=S3ZN4uAh-vD;cz;4BQS?d+doJi9@e-C+bx!fc7#QNHkz?V:dv@Gx7u6C@Ue#gWMqR]/yJ(52x&5A5YwKaG$?;00WH3])vE^N(UH^4h_T@1RQDo84i:CusOkBh/~D;y^iF)@)&t$?budD=a6YU=JsHWxsdTc0XzT)2e[ww9hzm(i!]?#Hi=skiC@c#/mL0bcPxp6G9M=eV0DC/6c3jjc=)6ywE)BkY61cs6a=xe0CAZRIN%e&wE%I9IL^.FXQ&JSLQotKs]x#3-_c,jVSMn2A^inTy^=dbA[38yF3N[rBPbFe*=O,.A$JHYkLm*Kz@LKfivrW2A=?@2CW;aoOpRu-I97o^VsC^!wPa5TP#,^EK*P&qV#uN?A5#f0q&yRdfv3jE%E+cZB0@/3cmNQy9:yjD,9Yg^T7m$:wFFIR:InkU)Ds:aC=2g)gmN+?&w;sBahZbC&]RxX/7Q78O:,_A;23Q=qv$MrE[2PDVAZjx$SY$^pjO79X044u0b3e@j.z)i1#D?#nG+Nq6Tkqsw~SHX3vvAbzfgQkwxIwlZ9)=5+Jr!bbqK).:JksWH^Ixu0B(;IKDI;*MRD]clqNpb!p^8KEH.z?&4RWmC]7@~0J_0MfWRk!K!Cd#@]gN8fp2aK7jz#;K7.(7p,Av!##JE3CiO%hKK4a[MUnI:)GI$0C^C:~0QWK~Y[[agX+ZZF.3aAB-Dg-l0SCH-Mnz/^J-!iWL/]/EW.[Yz1n:YC42c?!7e+.J0BiNIQi&hY#K.n;MBsJ0)+Ql$+c6%?.qX6H=E1l!%D-3=OZNyYXc:a+yFkPjgN5ASqay,@0;pV9!VER)i9P5pS]^tuLsE5Q1.]d,*Zl*mOh-%KQJn-2qfpqQ6F_l5pL,(MMZsDdFL_Q.57m)$EkTVABO,;&C%6w^#W_XtN,Z!Rg.nX#jh$H+]2xbOWM35l0%v-b/%3jbvM[F!v%dTL01ok]+2OJ/vN4aL524_w:2^U**vQPG,ig)&9[sFbfyZ:l2fKw.G#/&92f6e.4mA(JjS3(Fw%^C7gi0t4f:t!j2ytns09t3!85)#B&?f;yZh;-OQuGaJY/XWf[bJVyafr$)]gIe3IIR&0:$D3aKY[E7Rz[v0BD6(2#[P;XJ]hy[sCb+_5s&SWwUMlSM#T_!PH,N?Vr$DZd!hw/!R_oEgWW[d[wIMM*Z@9Ji6==OqR84lBXWsHCfE)m(J/sOj)]r!gR-cW;brtypmCB&-Nwv&LB?tBk,.dJwwwnMLypA(bZ,Y4/+sUq(Wss]a#27L@W]IYv.Dc#q97HhND]TEm;djbh])[sfxlJ*jDcF:2%C3.jE=Q[XdK[!yFlkZ:@9wVEW!)7EMU6[#8fbYsH#BOQCM,aqPQbx1B_S=iGZE_2N-eP4mB1E9BM3%9~4:yI:A915&(]]i(qkyi(&xT7XceOE[m07ILwdAa0%c50OBSb9BMBJIMiPRKq$Zn+koOSgi9cAVK-]yMH(/awHSfXN,/]G065H$9B:KX$WS/OlyGsVFd*Ymh]*@_4vE$Sg#^:%nQ%D7.r%~.[vuxa3o!z#08ip%$cQY$/vafqpV.D1VwQn^85!5Ms]nKaJyJIk1nS7#qa/cj+6I?lgce~1!FC^KATEqenPX=iQKUd!0[6pzw_49k*nx&HMH++!02gLS1(*b^VQgDdlxq+d!5JAPn-6hGeu$FzBO=$p;[!(7*oe$R:XE#aCss!B8735LT?PZ4r5jB?Fh)j6Y74XurU/YnQMf;60d!/XA~QtW84-QW8@PglUFJ#U3.R(MUCdH6P$/LafCBF@XfD7d1cB"⟩

def directData007Forces : Array RawForce := forceData025 ++ forceData026 ++ forceData027 ++ forceData028 ++ forceData029

def directData007Force (i : Nat) : Option RawForce :=
  if i < 4375 then none else directData007Forces[i - 4375]?

def directData007 : Option (Array (Nat × DirectRecord)) :=
  materializeDirects directDomains directData007Force (decodeDirects directData007Payload)

theorem directData007_check : directBlockCheck directData007 480 = true := by native_decide

opaque checkedDirect007 : CheckedDirectBlock 480 :=
  checkedDirectBlock directData007 directData007_check

def records007 : List (Nat × DirectRecord) := checkedDirect007.rows.toList

theorem records007_check : records007.all (fun p => p.2.check) = true :=
  by simpa only [records007, Array.all_toList] using checkedDirect007.checked

theorem records007_length : records007.length = 480 :=
  by simpa only [records007, Array.length_toList] using checkedDirect007.count

def direct04155 : DirectRecord := (checkedDirect007.get ⟨0, by decide⟩).2
theorem direct04155_check : direct04155.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨0, by decide⟩

def direct04156 : DirectRecord := (checkedDirect007.get ⟨1, by decide⟩).2
theorem direct04156_check : direct04156.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨1, by decide⟩

def direct04157 : DirectRecord := (checkedDirect007.get ⟨2, by decide⟩).2
theorem direct04157_check : direct04157.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨2, by decide⟩

def direct04158 : DirectRecord := (checkedDirect007.get ⟨3, by decide⟩).2
theorem direct04158_check : direct04158.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨3, by decide⟩

def direct04159 : DirectRecord := (checkedDirect007.get ⟨4, by decide⟩).2
theorem direct04159_check : direct04159.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨4, by decide⟩

def direct04160 : DirectRecord := (checkedDirect007.get ⟨5, by decide⟩).2
theorem direct04160_check : direct04160.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨5, by decide⟩

def direct04161 : DirectRecord := (checkedDirect007.get ⟨6, by decide⟩).2
theorem direct04161_check : direct04161.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨6, by decide⟩

def direct04162 : DirectRecord := (checkedDirect007.get ⟨7, by decide⟩).2
theorem direct04162_check : direct04162.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨7, by decide⟩

def direct04164 : DirectRecord := (checkedDirect007.get ⟨8, by decide⟩).2
theorem direct04164_check : direct04164.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨8, by decide⟩

def direct04165 : DirectRecord := (checkedDirect007.get ⟨9, by decide⟩).2
theorem direct04165_check : direct04165.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨9, by decide⟩

def direct04166 : DirectRecord := (checkedDirect007.get ⟨10, by decide⟩).2
theorem direct04166_check : direct04166.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨10, by decide⟩

def direct04167 : DirectRecord := (checkedDirect007.get ⟨11, by decide⟩).2
theorem direct04167_check : direct04167.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨11, by decide⟩

def direct04168 : DirectRecord := (checkedDirect007.get ⟨12, by decide⟩).2
theorem direct04168_check : direct04168.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨12, by decide⟩

def direct04169 : DirectRecord := (checkedDirect007.get ⟨13, by decide⟩).2
theorem direct04169_check : direct04169.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨13, by decide⟩

def direct04170 : DirectRecord := (checkedDirect007.get ⟨14, by decide⟩).2
theorem direct04170_check : direct04170.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨14, by decide⟩

def direct04171 : DirectRecord := (checkedDirect007.get ⟨15, by decide⟩).2
theorem direct04171_check : direct04171.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨15, by decide⟩

def direct04172 : DirectRecord := (checkedDirect007.get ⟨16, by decide⟩).2
theorem direct04172_check : direct04172.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨16, by decide⟩

def direct04173 : DirectRecord := (checkedDirect007.get ⟨17, by decide⟩).2
theorem direct04173_check : direct04173.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨17, by decide⟩

def direct04174 : DirectRecord := (checkedDirect007.get ⟨18, by decide⟩).2
theorem direct04174_check : direct04174.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨18, by decide⟩

def direct04175 : DirectRecord := (checkedDirect007.get ⟨19, by decide⟩).2
theorem direct04175_check : direct04175.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨19, by decide⟩

def direct04176 : DirectRecord := (checkedDirect007.get ⟨20, by decide⟩).2
theorem direct04176_check : direct04176.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨20, by decide⟩

def direct04177 : DirectRecord := (checkedDirect007.get ⟨21, by decide⟩).2
theorem direct04177_check : direct04177.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨21, by decide⟩

def direct04178 : DirectRecord := (checkedDirect007.get ⟨22, by decide⟩).2
theorem direct04178_check : direct04178.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨22, by decide⟩

def direct04179 : DirectRecord := (checkedDirect007.get ⟨23, by decide⟩).2
theorem direct04179_check : direct04179.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨23, by decide⟩

def direct04180 : DirectRecord := (checkedDirect007.get ⟨24, by decide⟩).2
theorem direct04180_check : direct04180.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨24, by decide⟩

def direct04181 : DirectRecord := (checkedDirect007.get ⟨25, by decide⟩).2
theorem direct04181_check : direct04181.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨25, by decide⟩

def direct04182 : DirectRecord := (checkedDirect007.get ⟨26, by decide⟩).2
theorem direct04182_check : direct04182.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨26, by decide⟩

def direct04183 : DirectRecord := (checkedDirect007.get ⟨27, by decide⟩).2
theorem direct04183_check : direct04183.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨27, by decide⟩

def direct04184 : DirectRecord := (checkedDirect007.get ⟨28, by decide⟩).2
theorem direct04184_check : direct04184.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨28, by decide⟩

def direct04185 : DirectRecord := (checkedDirect007.get ⟨29, by decide⟩).2
theorem direct04185_check : direct04185.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨29, by decide⟩

def direct04186 : DirectRecord := (checkedDirect007.get ⟨30, by decide⟩).2
theorem direct04186_check : direct04186.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨30, by decide⟩

def direct04187 : DirectRecord := (checkedDirect007.get ⟨31, by decide⟩).2
theorem direct04187_check : direct04187.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨31, by decide⟩

def direct04188 : DirectRecord := (checkedDirect007.get ⟨32, by decide⟩).2
theorem direct04188_check : direct04188.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨32, by decide⟩

def direct04189 : DirectRecord := (checkedDirect007.get ⟨33, by decide⟩).2
theorem direct04189_check : direct04189.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨33, by decide⟩

def direct04190 : DirectRecord := (checkedDirect007.get ⟨34, by decide⟩).2
theorem direct04190_check : direct04190.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨34, by decide⟩

def direct04191 : DirectRecord := (checkedDirect007.get ⟨35, by decide⟩).2
theorem direct04191_check : direct04191.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨35, by decide⟩

def direct04192 : DirectRecord := (checkedDirect007.get ⟨36, by decide⟩).2
theorem direct04192_check : direct04192.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨36, by decide⟩

def direct04193 : DirectRecord := (checkedDirect007.get ⟨37, by decide⟩).2
theorem direct04193_check : direct04193.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨37, by decide⟩

def direct04194 : DirectRecord := (checkedDirect007.get ⟨38, by decide⟩).2
theorem direct04194_check : direct04194.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨38, by decide⟩

def direct04195 : DirectRecord := (checkedDirect007.get ⟨39, by decide⟩).2
theorem direct04195_check : direct04195.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨39, by decide⟩

def direct04196 : DirectRecord := (checkedDirect007.get ⟨40, by decide⟩).2
theorem direct04196_check : direct04196.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨40, by decide⟩

def direct04197 : DirectRecord := (checkedDirect007.get ⟨41, by decide⟩).2
theorem direct04197_check : direct04197.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨41, by decide⟩

def direct04198 : DirectRecord := (checkedDirect007.get ⟨42, by decide⟩).2
theorem direct04198_check : direct04198.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨42, by decide⟩

def direct04199 : DirectRecord := (checkedDirect007.get ⟨43, by decide⟩).2
theorem direct04199_check : direct04199.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨43, by decide⟩

def direct04200 : DirectRecord := (checkedDirect007.get ⟨44, by decide⟩).2
theorem direct04200_check : direct04200.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨44, by decide⟩

def direct04201 : DirectRecord := (checkedDirect007.get ⟨45, by decide⟩).2
theorem direct04201_check : direct04201.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨45, by decide⟩

def direct04203 : DirectRecord := (checkedDirect007.get ⟨46, by decide⟩).2
theorem direct04203_check : direct04203.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨46, by decide⟩

def direct04204 : DirectRecord := (checkedDirect007.get ⟨47, by decide⟩).2
theorem direct04204_check : direct04204.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨47, by decide⟩

def direct04206 : DirectRecord := (checkedDirect007.get ⟨48, by decide⟩).2
theorem direct04206_check : direct04206.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨48, by decide⟩

def direct04208 : DirectRecord := (checkedDirect007.get ⟨49, by decide⟩).2
theorem direct04208_check : direct04208.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨49, by decide⟩

def direct04209 : DirectRecord := (checkedDirect007.get ⟨50, by decide⟩).2
theorem direct04209_check : direct04209.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨50, by decide⟩

def direct04212 : DirectRecord := (checkedDirect007.get ⟨51, by decide⟩).2
theorem direct04212_check : direct04212.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨51, by decide⟩

def direct04213 : DirectRecord := (checkedDirect007.get ⟨52, by decide⟩).2
theorem direct04213_check : direct04213.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨52, by decide⟩

def direct04215 : DirectRecord := (checkedDirect007.get ⟨53, by decide⟩).2
theorem direct04215_check : direct04215.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨53, by decide⟩

def direct04216 : DirectRecord := (checkedDirect007.get ⟨54, by decide⟩).2
theorem direct04216_check : direct04216.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨54, by decide⟩

def direct04217 : DirectRecord := (checkedDirect007.get ⟨55, by decide⟩).2
theorem direct04217_check : direct04217.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨55, by decide⟩

def direct04218 : DirectRecord := (checkedDirect007.get ⟨56, by decide⟩).2
theorem direct04218_check : direct04218.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨56, by decide⟩

def direct04220 : DirectRecord := (checkedDirect007.get ⟨57, by decide⟩).2
theorem direct04220_check : direct04220.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨57, by decide⟩

def direct04221 : DirectRecord := (checkedDirect007.get ⟨58, by decide⟩).2
theorem direct04221_check : direct04221.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨58, by decide⟩

def direct04222 : DirectRecord := (checkedDirect007.get ⟨59, by decide⟩).2
theorem direct04222_check : direct04222.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨59, by decide⟩

def direct04223 : DirectRecord := (checkedDirect007.get ⟨60, by decide⟩).2
theorem direct04223_check : direct04223.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨60, by decide⟩

def direct04225 : DirectRecord := (checkedDirect007.get ⟨61, by decide⟩).2
theorem direct04225_check : direct04225.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨61, by decide⟩

def direct04226 : DirectRecord := (checkedDirect007.get ⟨62, by decide⟩).2
theorem direct04226_check : direct04226.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨62, by decide⟩

def direct04227 : DirectRecord := (checkedDirect007.get ⟨63, by decide⟩).2
theorem direct04227_check : direct04227.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨63, by decide⟩

def direct04228 : DirectRecord := (checkedDirect007.get ⟨64, by decide⟩).2
theorem direct04228_check : direct04228.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨64, by decide⟩

def direct04229 : DirectRecord := (checkedDirect007.get ⟨65, by decide⟩).2
theorem direct04229_check : direct04229.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨65, by decide⟩

def direct04230 : DirectRecord := (checkedDirect007.get ⟨66, by decide⟩).2
theorem direct04230_check : direct04230.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨66, by decide⟩

def direct04231 : DirectRecord := (checkedDirect007.get ⟨67, by decide⟩).2
theorem direct04231_check : direct04231.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨67, by decide⟩

def direct04232 : DirectRecord := (checkedDirect007.get ⟨68, by decide⟩).2
theorem direct04232_check : direct04232.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨68, by decide⟩

def direct04233 : DirectRecord := (checkedDirect007.get ⟨69, by decide⟩).2
theorem direct04233_check : direct04233.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨69, by decide⟩

def direct04234 : DirectRecord := (checkedDirect007.get ⟨70, by decide⟩).2
theorem direct04234_check : direct04234.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨70, by decide⟩

def direct04235 : DirectRecord := (checkedDirect007.get ⟨71, by decide⟩).2
theorem direct04235_check : direct04235.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨71, by decide⟩

def direct04236 : DirectRecord := (checkedDirect007.get ⟨72, by decide⟩).2
theorem direct04236_check : direct04236.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨72, by decide⟩

def direct04237 : DirectRecord := (checkedDirect007.get ⟨73, by decide⟩).2
theorem direct04237_check : direct04237.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨73, by decide⟩

def direct04238 : DirectRecord := (checkedDirect007.get ⟨74, by decide⟩).2
theorem direct04238_check : direct04238.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨74, by decide⟩

def direct04239 : DirectRecord := (checkedDirect007.get ⟨75, by decide⟩).2
theorem direct04239_check : direct04239.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨75, by decide⟩

def direct04240 : DirectRecord := (checkedDirect007.get ⟨76, by decide⟩).2
theorem direct04240_check : direct04240.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨76, by decide⟩

def direct04241 : DirectRecord := (checkedDirect007.get ⟨77, by decide⟩).2
theorem direct04241_check : direct04241.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨77, by decide⟩

def direct04242 : DirectRecord := (checkedDirect007.get ⟨78, by decide⟩).2
theorem direct04242_check : direct04242.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨78, by decide⟩

def direct04243 : DirectRecord := (checkedDirect007.get ⟨79, by decide⟩).2
theorem direct04243_check : direct04243.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨79, by decide⟩

def direct04244 : DirectRecord := (checkedDirect007.get ⟨80, by decide⟩).2
theorem direct04244_check : direct04244.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨80, by decide⟩

def direct04245 : DirectRecord := (checkedDirect007.get ⟨81, by decide⟩).2
theorem direct04245_check : direct04245.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨81, by decide⟩

def direct04246 : DirectRecord := (checkedDirect007.get ⟨82, by decide⟩).2
theorem direct04246_check : direct04246.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨82, by decide⟩

def direct04247 : DirectRecord := (checkedDirect007.get ⟨83, by decide⟩).2
theorem direct04247_check : direct04247.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨83, by decide⟩

def direct04248 : DirectRecord := (checkedDirect007.get ⟨84, by decide⟩).2
theorem direct04248_check : direct04248.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨84, by decide⟩

def direct04249 : DirectRecord := (checkedDirect007.get ⟨85, by decide⟩).2
theorem direct04249_check : direct04249.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨85, by decide⟩

def direct04250 : DirectRecord := (checkedDirect007.get ⟨86, by decide⟩).2
theorem direct04250_check : direct04250.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨86, by decide⟩

def direct04251 : DirectRecord := (checkedDirect007.get ⟨87, by decide⟩).2
theorem direct04251_check : direct04251.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨87, by decide⟩

def direct04252 : DirectRecord := (checkedDirect007.get ⟨88, by decide⟩).2
theorem direct04252_check : direct04252.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨88, by decide⟩

def direct04253 : DirectRecord := (checkedDirect007.get ⟨89, by decide⟩).2
theorem direct04253_check : direct04253.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨89, by decide⟩

def direct04254 : DirectRecord := (checkedDirect007.get ⟨90, by decide⟩).2
theorem direct04254_check : direct04254.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨90, by decide⟩

def direct04255 : DirectRecord := (checkedDirect007.get ⟨91, by decide⟩).2
theorem direct04255_check : direct04255.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨91, by decide⟩

def direct04256 : DirectRecord := (checkedDirect007.get ⟨92, by decide⟩).2
theorem direct04256_check : direct04256.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨92, by decide⟩

def direct04257 : DirectRecord := (checkedDirect007.get ⟨93, by decide⟩).2
theorem direct04257_check : direct04257.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨93, by decide⟩

def direct04258 : DirectRecord := (checkedDirect007.get ⟨94, by decide⟩).2
theorem direct04258_check : direct04258.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨94, by decide⟩

def direct04259 : DirectRecord := (checkedDirect007.get ⟨95, by decide⟩).2
theorem direct04259_check : direct04259.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨95, by decide⟩

def direct04260 : DirectRecord := (checkedDirect007.get ⟨96, by decide⟩).2
theorem direct04260_check : direct04260.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨96, by decide⟩

def direct04261 : DirectRecord := (checkedDirect007.get ⟨97, by decide⟩).2
theorem direct04261_check : direct04261.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨97, by decide⟩

def direct04262 : DirectRecord := (checkedDirect007.get ⟨98, by decide⟩).2
theorem direct04262_check : direct04262.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨98, by decide⟩

def direct04263 : DirectRecord := (checkedDirect007.get ⟨99, by decide⟩).2
theorem direct04263_check : direct04263.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨99, by decide⟩

def direct04264 : DirectRecord := (checkedDirect007.get ⟨100, by decide⟩).2
theorem direct04264_check : direct04264.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨100, by decide⟩

def direct04265 : DirectRecord := (checkedDirect007.get ⟨101, by decide⟩).2
theorem direct04265_check : direct04265.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨101, by decide⟩

def direct04266 : DirectRecord := (checkedDirect007.get ⟨102, by decide⟩).2
theorem direct04266_check : direct04266.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨102, by decide⟩

def direct04267 : DirectRecord := (checkedDirect007.get ⟨103, by decide⟩).2
theorem direct04267_check : direct04267.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨103, by decide⟩

def direct04268 : DirectRecord := (checkedDirect007.get ⟨104, by decide⟩).2
theorem direct04268_check : direct04268.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨104, by decide⟩

def direct04269 : DirectRecord := (checkedDirect007.get ⟨105, by decide⟩).2
theorem direct04269_check : direct04269.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨105, by decide⟩

def direct04270 : DirectRecord := (checkedDirect007.get ⟨106, by decide⟩).2
theorem direct04270_check : direct04270.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨106, by decide⟩

def direct04271 : DirectRecord := (checkedDirect007.get ⟨107, by decide⟩).2
theorem direct04271_check : direct04271.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨107, by decide⟩

def direct04272 : DirectRecord := (checkedDirect007.get ⟨108, by decide⟩).2
theorem direct04272_check : direct04272.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨108, by decide⟩

def direct04273 : DirectRecord := (checkedDirect007.get ⟨109, by decide⟩).2
theorem direct04273_check : direct04273.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨109, by decide⟩

def direct04274 : DirectRecord := (checkedDirect007.get ⟨110, by decide⟩).2
theorem direct04274_check : direct04274.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨110, by decide⟩

def direct04275 : DirectRecord := (checkedDirect007.get ⟨111, by decide⟩).2
theorem direct04275_check : direct04275.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨111, by decide⟩

def direct04276 : DirectRecord := (checkedDirect007.get ⟨112, by decide⟩).2
theorem direct04276_check : direct04276.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨112, by decide⟩

def direct04277 : DirectRecord := (checkedDirect007.get ⟨113, by decide⟩).2
theorem direct04277_check : direct04277.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨113, by decide⟩

def direct04279 : DirectRecord := (checkedDirect007.get ⟨114, by decide⟩).2
theorem direct04279_check : direct04279.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨114, by decide⟩

def direct04281 : DirectRecord := (checkedDirect007.get ⟨115, by decide⟩).2
theorem direct04281_check : direct04281.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨115, by decide⟩

def direct04282 : DirectRecord := (checkedDirect007.get ⟨116, by decide⟩).2
theorem direct04282_check : direct04282.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨116, by decide⟩

def direct04283 : DirectRecord := (checkedDirect007.get ⟨117, by decide⟩).2
theorem direct04283_check : direct04283.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨117, by decide⟩

def direct04284 : DirectRecord := (checkedDirect007.get ⟨118, by decide⟩).2
theorem direct04284_check : direct04284.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨118, by decide⟩

def direct04285 : DirectRecord := (checkedDirect007.get ⟨119, by decide⟩).2
theorem direct04285_check : direct04285.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨119, by decide⟩

def direct04286 : DirectRecord := (checkedDirect007.get ⟨120, by decide⟩).2
theorem direct04286_check : direct04286.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨120, by decide⟩

def direct04287 : DirectRecord := (checkedDirect007.get ⟨121, by decide⟩).2
theorem direct04287_check : direct04287.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨121, by decide⟩

def direct04289 : DirectRecord := (checkedDirect007.get ⟨122, by decide⟩).2
theorem direct04289_check : direct04289.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨122, by decide⟩

def direct04290 : DirectRecord := (checkedDirect007.get ⟨123, by decide⟩).2
theorem direct04290_check : direct04290.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨123, by decide⟩

def direct04291 : DirectRecord := (checkedDirect007.get ⟨124, by decide⟩).2
theorem direct04291_check : direct04291.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨124, by decide⟩

def direct04292 : DirectRecord := (checkedDirect007.get ⟨125, by decide⟩).2
theorem direct04292_check : direct04292.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨125, by decide⟩

def direct04293 : DirectRecord := (checkedDirect007.get ⟨126, by decide⟩).2
theorem direct04293_check : direct04293.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨126, by decide⟩

def direct04294 : DirectRecord := (checkedDirect007.get ⟨127, by decide⟩).2
theorem direct04294_check : direct04294.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨127, by decide⟩

def direct04295 : DirectRecord := (checkedDirect007.get ⟨128, by decide⟩).2
theorem direct04295_check : direct04295.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨128, by decide⟩

def direct04297 : DirectRecord := (checkedDirect007.get ⟨129, by decide⟩).2
theorem direct04297_check : direct04297.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨129, by decide⟩

def direct04298 : DirectRecord := (checkedDirect007.get ⟨130, by decide⟩).2
theorem direct04298_check : direct04298.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨130, by decide⟩

def direct04299 : DirectRecord := (checkedDirect007.get ⟨131, by decide⟩).2
theorem direct04299_check : direct04299.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨131, by decide⟩

def direct04300 : DirectRecord := (checkedDirect007.get ⟨132, by decide⟩).2
theorem direct04300_check : direct04300.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨132, by decide⟩

def direct04301 : DirectRecord := (checkedDirect007.get ⟨133, by decide⟩).2
theorem direct04301_check : direct04301.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨133, by decide⟩

def direct04302 : DirectRecord := (checkedDirect007.get ⟨134, by decide⟩).2
theorem direct04302_check : direct04302.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨134, by decide⟩

def direct04303 : DirectRecord := (checkedDirect007.get ⟨135, by decide⟩).2
theorem direct04303_check : direct04303.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨135, by decide⟩

def direct04304 : DirectRecord := (checkedDirect007.get ⟨136, by decide⟩).2
theorem direct04304_check : direct04304.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨136, by decide⟩

def direct04305 : DirectRecord := (checkedDirect007.get ⟨137, by decide⟩).2
theorem direct04305_check : direct04305.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨137, by decide⟩

def direct04306 : DirectRecord := (checkedDirect007.get ⟨138, by decide⟩).2
theorem direct04306_check : direct04306.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨138, by decide⟩

def direct04307 : DirectRecord := (checkedDirect007.get ⟨139, by decide⟩).2
theorem direct04307_check : direct04307.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨139, by decide⟩

def direct04308 : DirectRecord := (checkedDirect007.get ⟨140, by decide⟩).2
theorem direct04308_check : direct04308.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨140, by decide⟩

def direct04309 : DirectRecord := (checkedDirect007.get ⟨141, by decide⟩).2
theorem direct04309_check : direct04309.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨141, by decide⟩

def direct04310 : DirectRecord := (checkedDirect007.get ⟨142, by decide⟩).2
theorem direct04310_check : direct04310.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨142, by decide⟩

def direct04311 : DirectRecord := (checkedDirect007.get ⟨143, by decide⟩).2
theorem direct04311_check : direct04311.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨143, by decide⟩

def direct04312 : DirectRecord := (checkedDirect007.get ⟨144, by decide⟩).2
theorem direct04312_check : direct04312.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨144, by decide⟩

def direct04313 : DirectRecord := (checkedDirect007.get ⟨145, by decide⟩).2
theorem direct04313_check : direct04313.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨145, by decide⟩

def direct04314 : DirectRecord := (checkedDirect007.get ⟨146, by decide⟩).2
theorem direct04314_check : direct04314.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨146, by decide⟩

def direct04315 : DirectRecord := (checkedDirect007.get ⟨147, by decide⟩).2
theorem direct04315_check : direct04315.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨147, by decide⟩

def direct04316 : DirectRecord := (checkedDirect007.get ⟨148, by decide⟩).2
theorem direct04316_check : direct04316.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨148, by decide⟩

def direct04317 : DirectRecord := (checkedDirect007.get ⟨149, by decide⟩).2
theorem direct04317_check : direct04317.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨149, by decide⟩

def direct04319 : DirectRecord := (checkedDirect007.get ⟨150, by decide⟩).2
theorem direct04319_check : direct04319.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨150, by decide⟩

def direct04320 : DirectRecord := (checkedDirect007.get ⟨151, by decide⟩).2
theorem direct04320_check : direct04320.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨151, by decide⟩

def direct04322 : DirectRecord := (checkedDirect007.get ⟨152, by decide⟩).2
theorem direct04322_check : direct04322.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨152, by decide⟩

def direct04323 : DirectRecord := (checkedDirect007.get ⟨153, by decide⟩).2
theorem direct04323_check : direct04323.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨153, by decide⟩

def direct04324 : DirectRecord := (checkedDirect007.get ⟨154, by decide⟩).2
theorem direct04324_check : direct04324.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨154, by decide⟩

def direct04326 : DirectRecord := (checkedDirect007.get ⟨155, by decide⟩).2
theorem direct04326_check : direct04326.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨155, by decide⟩

def direct04328 : DirectRecord := (checkedDirect007.get ⟨156, by decide⟩).2
theorem direct04328_check : direct04328.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨156, by decide⟩

def direct04329 : DirectRecord := (checkedDirect007.get ⟨157, by decide⟩).2
theorem direct04329_check : direct04329.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨157, by decide⟩

def direct04330 : DirectRecord := (checkedDirect007.get ⟨158, by decide⟩).2
theorem direct04330_check : direct04330.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨158, by decide⟩

def direct04332 : DirectRecord := (checkedDirect007.get ⟨159, by decide⟩).2
theorem direct04332_check : direct04332.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨159, by decide⟩

def direct04333 : DirectRecord := (checkedDirect007.get ⟨160, by decide⟩).2
theorem direct04333_check : direct04333.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨160, by decide⟩

def direct04334 : DirectRecord := (checkedDirect007.get ⟨161, by decide⟩).2
theorem direct04334_check : direct04334.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨161, by decide⟩

def direct04335 : DirectRecord := (checkedDirect007.get ⟨162, by decide⟩).2
theorem direct04335_check : direct04335.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨162, by decide⟩

def direct04336 : DirectRecord := (checkedDirect007.get ⟨163, by decide⟩).2
theorem direct04336_check : direct04336.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨163, by decide⟩

def direct04337 : DirectRecord := (checkedDirect007.get ⟨164, by decide⟩).2
theorem direct04337_check : direct04337.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨164, by decide⟩

def direct04338 : DirectRecord := (checkedDirect007.get ⟨165, by decide⟩).2
theorem direct04338_check : direct04338.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨165, by decide⟩

def direct04340 : DirectRecord := (checkedDirect007.get ⟨166, by decide⟩).2
theorem direct04340_check : direct04340.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨166, by decide⟩

def direct04341 : DirectRecord := (checkedDirect007.get ⟨167, by decide⟩).2
theorem direct04341_check : direct04341.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨167, by decide⟩

def direct04342 : DirectRecord := (checkedDirect007.get ⟨168, by decide⟩).2
theorem direct04342_check : direct04342.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨168, by decide⟩

def direct04343 : DirectRecord := (checkedDirect007.get ⟨169, by decide⟩).2
theorem direct04343_check : direct04343.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨169, by decide⟩

def direct04346 : DirectRecord := (checkedDirect007.get ⟨170, by decide⟩).2
theorem direct04346_check : direct04346.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨170, by decide⟩

def direct04348 : DirectRecord := (checkedDirect007.get ⟨171, by decide⟩).2
theorem direct04348_check : direct04348.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨171, by decide⟩

def direct04349 : DirectRecord := (checkedDirect007.get ⟨172, by decide⟩).2
theorem direct04349_check : direct04349.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨172, by decide⟩

def direct04351 : DirectRecord := (checkedDirect007.get ⟨173, by decide⟩).2
theorem direct04351_check : direct04351.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨173, by decide⟩

def direct04352 : DirectRecord := (checkedDirect007.get ⟨174, by decide⟩).2
theorem direct04352_check : direct04352.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨174, by decide⟩

def direct04353 : DirectRecord := (checkedDirect007.get ⟨175, by decide⟩).2
theorem direct04353_check : direct04353.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨175, by decide⟩

def direct04354 : DirectRecord := (checkedDirect007.get ⟨176, by decide⟩).2
theorem direct04354_check : direct04354.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨176, by decide⟩

def direct04355 : DirectRecord := (checkedDirect007.get ⟨177, by decide⟩).2
theorem direct04355_check : direct04355.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨177, by decide⟩

def direct04356 : DirectRecord := (checkedDirect007.get ⟨178, by decide⟩).2
theorem direct04356_check : direct04356.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨178, by decide⟩

def direct04357 : DirectRecord := (checkedDirect007.get ⟨179, by decide⟩).2
theorem direct04357_check : direct04357.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨179, by decide⟩

def direct04358 : DirectRecord := (checkedDirect007.get ⟨180, by decide⟩).2
theorem direct04358_check : direct04358.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨180, by decide⟩

def direct04359 : DirectRecord := (checkedDirect007.get ⟨181, by decide⟩).2
theorem direct04359_check : direct04359.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨181, by decide⟩

def direct04360 : DirectRecord := (checkedDirect007.get ⟨182, by decide⟩).2
theorem direct04360_check : direct04360.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨182, by decide⟩

def direct04361 : DirectRecord := (checkedDirect007.get ⟨183, by decide⟩).2
theorem direct04361_check : direct04361.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨183, by decide⟩

def direct04362 : DirectRecord := (checkedDirect007.get ⟨184, by decide⟩).2
theorem direct04362_check : direct04362.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨184, by decide⟩

def direct04363 : DirectRecord := (checkedDirect007.get ⟨185, by decide⟩).2
theorem direct04363_check : direct04363.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨185, by decide⟩

def direct04364 : DirectRecord := (checkedDirect007.get ⟨186, by decide⟩).2
theorem direct04364_check : direct04364.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨186, by decide⟩

def direct04365 : DirectRecord := (checkedDirect007.get ⟨187, by decide⟩).2
theorem direct04365_check : direct04365.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨187, by decide⟩

def direct04366 : DirectRecord := (checkedDirect007.get ⟨188, by decide⟩).2
theorem direct04366_check : direct04366.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨188, by decide⟩

def direct04367 : DirectRecord := (checkedDirect007.get ⟨189, by decide⟩).2
theorem direct04367_check : direct04367.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨189, by decide⟩

def direct04368 : DirectRecord := (checkedDirect007.get ⟨190, by decide⟩).2
theorem direct04368_check : direct04368.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨190, by decide⟩

def direct04369 : DirectRecord := (checkedDirect007.get ⟨191, by decide⟩).2
theorem direct04369_check : direct04369.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨191, by decide⟩

def direct04370 : DirectRecord := (checkedDirect007.get ⟨192, by decide⟩).2
theorem direct04370_check : direct04370.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨192, by decide⟩

def direct04371 : DirectRecord := (checkedDirect007.get ⟨193, by decide⟩).2
theorem direct04371_check : direct04371.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨193, by decide⟩

def direct04372 : DirectRecord := (checkedDirect007.get ⟨194, by decide⟩).2
theorem direct04372_check : direct04372.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨194, by decide⟩

def direct04373 : DirectRecord := (checkedDirect007.get ⟨195, by decide⟩).2
theorem direct04373_check : direct04373.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨195, by decide⟩

def direct04374 : DirectRecord := (checkedDirect007.get ⟨196, by decide⟩).2
theorem direct04374_check : direct04374.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨196, by decide⟩

def direct04375 : DirectRecord := (checkedDirect007.get ⟨197, by decide⟩).2
theorem direct04375_check : direct04375.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨197, by decide⟩

def direct04376 : DirectRecord := (checkedDirect007.get ⟨198, by decide⟩).2
theorem direct04376_check : direct04376.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨198, by decide⟩

def direct04377 : DirectRecord := (checkedDirect007.get ⟨199, by decide⟩).2
theorem direct04377_check : direct04377.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨199, by decide⟩

def direct04378 : DirectRecord := (checkedDirect007.get ⟨200, by decide⟩).2
theorem direct04378_check : direct04378.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨200, by decide⟩

def direct04379 : DirectRecord := (checkedDirect007.get ⟨201, by decide⟩).2
theorem direct04379_check : direct04379.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨201, by decide⟩

def direct04380 : DirectRecord := (checkedDirect007.get ⟨202, by decide⟩).2
theorem direct04380_check : direct04380.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨202, by decide⟩

def direct04381 : DirectRecord := (checkedDirect007.get ⟨203, by decide⟩).2
theorem direct04381_check : direct04381.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨203, by decide⟩

def direct04382 : DirectRecord := (checkedDirect007.get ⟨204, by decide⟩).2
theorem direct04382_check : direct04382.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨204, by decide⟩

def direct04383 : DirectRecord := (checkedDirect007.get ⟨205, by decide⟩).2
theorem direct04383_check : direct04383.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨205, by decide⟩

def direct04384 : DirectRecord := (checkedDirect007.get ⟨206, by decide⟩).2
theorem direct04384_check : direct04384.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨206, by decide⟩

def direct04385 : DirectRecord := (checkedDirect007.get ⟨207, by decide⟩).2
theorem direct04385_check : direct04385.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨207, by decide⟩

def direct04386 : DirectRecord := (checkedDirect007.get ⟨208, by decide⟩).2
theorem direct04386_check : direct04386.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨208, by decide⟩

def direct04387 : DirectRecord := (checkedDirect007.get ⟨209, by decide⟩).2
theorem direct04387_check : direct04387.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨209, by decide⟩

def direct04388 : DirectRecord := (checkedDirect007.get ⟨210, by decide⟩).2
theorem direct04388_check : direct04388.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨210, by decide⟩

def direct04389 : DirectRecord := (checkedDirect007.get ⟨211, by decide⟩).2
theorem direct04389_check : direct04389.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨211, by decide⟩

def direct04390 : DirectRecord := (checkedDirect007.get ⟨212, by decide⟩).2
theorem direct04390_check : direct04390.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨212, by decide⟩

def direct04391 : DirectRecord := (checkedDirect007.get ⟨213, by decide⟩).2
theorem direct04391_check : direct04391.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨213, by decide⟩

def direct04392 : DirectRecord := (checkedDirect007.get ⟨214, by decide⟩).2
theorem direct04392_check : direct04392.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨214, by decide⟩

def direct04393 : DirectRecord := (checkedDirect007.get ⟨215, by decide⟩).2
theorem direct04393_check : direct04393.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨215, by decide⟩

def direct04394 : DirectRecord := (checkedDirect007.get ⟨216, by decide⟩).2
theorem direct04394_check : direct04394.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨216, by decide⟩

def direct04395 : DirectRecord := (checkedDirect007.get ⟨217, by decide⟩).2
theorem direct04395_check : direct04395.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨217, by decide⟩

def direct04397 : DirectRecord := (checkedDirect007.get ⟨218, by decide⟩).2
theorem direct04397_check : direct04397.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨218, by decide⟩

def direct04398 : DirectRecord := (checkedDirect007.get ⟨219, by decide⟩).2
theorem direct04398_check : direct04398.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨219, by decide⟩

def direct04400 : DirectRecord := (checkedDirect007.get ⟨220, by decide⟩).2
theorem direct04400_check : direct04400.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨220, by decide⟩

def direct04401 : DirectRecord := (checkedDirect007.get ⟨221, by decide⟩).2
theorem direct04401_check : direct04401.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨221, by decide⟩

def direct04402 : DirectRecord := (checkedDirect007.get ⟨222, by decide⟩).2
theorem direct04402_check : direct04402.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨222, by decide⟩

def direct04403 : DirectRecord := (checkedDirect007.get ⟨223, by decide⟩).2
theorem direct04403_check : direct04403.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨223, by decide⟩

def direct04404 : DirectRecord := (checkedDirect007.get ⟨224, by decide⟩).2
theorem direct04404_check : direct04404.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨224, by decide⟩

def direct04405 : DirectRecord := (checkedDirect007.get ⟨225, by decide⟩).2
theorem direct04405_check : direct04405.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨225, by decide⟩

def direct04406 : DirectRecord := (checkedDirect007.get ⟨226, by decide⟩).2
theorem direct04406_check : direct04406.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨226, by decide⟩

def direct04407 : DirectRecord := (checkedDirect007.get ⟨227, by decide⟩).2
theorem direct04407_check : direct04407.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨227, by decide⟩

def direct04408 : DirectRecord := (checkedDirect007.get ⟨228, by decide⟩).2
theorem direct04408_check : direct04408.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨228, by decide⟩

def direct04409 : DirectRecord := (checkedDirect007.get ⟨229, by decide⟩).2
theorem direct04409_check : direct04409.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨229, by decide⟩

def direct04410 : DirectRecord := (checkedDirect007.get ⟨230, by decide⟩).2
theorem direct04410_check : direct04410.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨230, by decide⟩

def direct04411 : DirectRecord := (checkedDirect007.get ⟨231, by decide⟩).2
theorem direct04411_check : direct04411.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨231, by decide⟩

def direct04412 : DirectRecord := (checkedDirect007.get ⟨232, by decide⟩).2
theorem direct04412_check : direct04412.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨232, by decide⟩

def direct04413 : DirectRecord := (checkedDirect007.get ⟨233, by decide⟩).2
theorem direct04413_check : direct04413.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨233, by decide⟩

def direct04414 : DirectRecord := (checkedDirect007.get ⟨234, by decide⟩).2
theorem direct04414_check : direct04414.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨234, by decide⟩

def direct04415 : DirectRecord := (checkedDirect007.get ⟨235, by decide⟩).2
theorem direct04415_check : direct04415.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨235, by decide⟩

def direct04416 : DirectRecord := (checkedDirect007.get ⟨236, by decide⟩).2
theorem direct04416_check : direct04416.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨236, by decide⟩

def direct04417 : DirectRecord := (checkedDirect007.get ⟨237, by decide⟩).2
theorem direct04417_check : direct04417.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨237, by decide⟩

def direct04418 : DirectRecord := (checkedDirect007.get ⟨238, by decide⟩).2
theorem direct04418_check : direct04418.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨238, by decide⟩

def direct04419 : DirectRecord := (checkedDirect007.get ⟨239, by decide⟩).2
theorem direct04419_check : direct04419.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨239, by decide⟩

def direct04420 : DirectRecord := (checkedDirect007.get ⟨240, by decide⟩).2
theorem direct04420_check : direct04420.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨240, by decide⟩

def direct04421 : DirectRecord := (checkedDirect007.get ⟨241, by decide⟩).2
theorem direct04421_check : direct04421.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨241, by decide⟩

def direct04422 : DirectRecord := (checkedDirect007.get ⟨242, by decide⟩).2
theorem direct04422_check : direct04422.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨242, by decide⟩

def direct04423 : DirectRecord := (checkedDirect007.get ⟨243, by decide⟩).2
theorem direct04423_check : direct04423.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨243, by decide⟩

def direct04424 : DirectRecord := (checkedDirect007.get ⟨244, by decide⟩).2
theorem direct04424_check : direct04424.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨244, by decide⟩

def direct04425 : DirectRecord := (checkedDirect007.get ⟨245, by decide⟩).2
theorem direct04425_check : direct04425.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨245, by decide⟩

def direct04426 : DirectRecord := (checkedDirect007.get ⟨246, by decide⟩).2
theorem direct04426_check : direct04426.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨246, by decide⟩

def direct04427 : DirectRecord := (checkedDirect007.get ⟨247, by decide⟩).2
theorem direct04427_check : direct04427.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨247, by decide⟩

def direct04428 : DirectRecord := (checkedDirect007.get ⟨248, by decide⟩).2
theorem direct04428_check : direct04428.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨248, by decide⟩

def direct04429 : DirectRecord := (checkedDirect007.get ⟨249, by decide⟩).2
theorem direct04429_check : direct04429.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨249, by decide⟩

def direct04431 : DirectRecord := (checkedDirect007.get ⟨250, by decide⟩).2
theorem direct04431_check : direct04431.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨250, by decide⟩

def direct04432 : DirectRecord := (checkedDirect007.get ⟨251, by decide⟩).2
theorem direct04432_check : direct04432.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨251, by decide⟩

def direct04433 : DirectRecord := (checkedDirect007.get ⟨252, by decide⟩).2
theorem direct04433_check : direct04433.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨252, by decide⟩

def direct04434 : DirectRecord := (checkedDirect007.get ⟨253, by decide⟩).2
theorem direct04434_check : direct04434.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨253, by decide⟩

def direct04435 : DirectRecord := (checkedDirect007.get ⟨254, by decide⟩).2
theorem direct04435_check : direct04435.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨254, by decide⟩

def direct04436 : DirectRecord := (checkedDirect007.get ⟨255, by decide⟩).2
theorem direct04436_check : direct04436.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨255, by decide⟩

def direct04437 : DirectRecord := (checkedDirect007.get ⟨256, by decide⟩).2
theorem direct04437_check : direct04437.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨256, by decide⟩

def direct04438 : DirectRecord := (checkedDirect007.get ⟨257, by decide⟩).2
theorem direct04438_check : direct04438.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨257, by decide⟩

def direct04439 : DirectRecord := (checkedDirect007.get ⟨258, by decide⟩).2
theorem direct04439_check : direct04439.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨258, by decide⟩

def direct04440 : DirectRecord := (checkedDirect007.get ⟨259, by decide⟩).2
theorem direct04440_check : direct04440.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨259, by decide⟩

def direct04441 : DirectRecord := (checkedDirect007.get ⟨260, by decide⟩).2
theorem direct04441_check : direct04441.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨260, by decide⟩

def direct04442 : DirectRecord := (checkedDirect007.get ⟨261, by decide⟩).2
theorem direct04442_check : direct04442.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨261, by decide⟩

def direct04443 : DirectRecord := (checkedDirect007.get ⟨262, by decide⟩).2
theorem direct04443_check : direct04443.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨262, by decide⟩

def direct04444 : DirectRecord := (checkedDirect007.get ⟨263, by decide⟩).2
theorem direct04444_check : direct04444.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨263, by decide⟩

def direct04445 : DirectRecord := (checkedDirect007.get ⟨264, by decide⟩).2
theorem direct04445_check : direct04445.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨264, by decide⟩

def direct04446 : DirectRecord := (checkedDirect007.get ⟨265, by decide⟩).2
theorem direct04446_check : direct04446.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨265, by decide⟩

def direct04447 : DirectRecord := (checkedDirect007.get ⟨266, by decide⟩).2
theorem direct04447_check : direct04447.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨266, by decide⟩

def direct04448 : DirectRecord := (checkedDirect007.get ⟨267, by decide⟩).2
theorem direct04448_check : direct04448.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨267, by decide⟩

def direct04449 : DirectRecord := (checkedDirect007.get ⟨268, by decide⟩).2
theorem direct04449_check : direct04449.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨268, by decide⟩

def direct04450 : DirectRecord := (checkedDirect007.get ⟨269, by decide⟩).2
theorem direct04450_check : direct04450.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨269, by decide⟩

def direct04451 : DirectRecord := (checkedDirect007.get ⟨270, by decide⟩).2
theorem direct04451_check : direct04451.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨270, by decide⟩

def direct04452 : DirectRecord := (checkedDirect007.get ⟨271, by decide⟩).2
theorem direct04452_check : direct04452.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨271, by decide⟩

def direct04453 : DirectRecord := (checkedDirect007.get ⟨272, by decide⟩).2
theorem direct04453_check : direct04453.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨272, by decide⟩

def direct04455 : DirectRecord := (checkedDirect007.get ⟨273, by decide⟩).2
theorem direct04455_check : direct04455.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨273, by decide⟩

def direct04457 : DirectRecord := (checkedDirect007.get ⟨274, by decide⟩).2
theorem direct04457_check : direct04457.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨274, by decide⟩

def direct04458 : DirectRecord := (checkedDirect007.get ⟨275, by decide⟩).2
theorem direct04458_check : direct04458.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨275, by decide⟩

def direct04459 : DirectRecord := (checkedDirect007.get ⟨276, by decide⟩).2
theorem direct04459_check : direct04459.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨276, by decide⟩

def direct04460 : DirectRecord := (checkedDirect007.get ⟨277, by decide⟩).2
theorem direct04460_check : direct04460.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨277, by decide⟩

def direct04461 : DirectRecord := (checkedDirect007.get ⟨278, by decide⟩).2
theorem direct04461_check : direct04461.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨278, by decide⟩

def direct04462 : DirectRecord := (checkedDirect007.get ⟨279, by decide⟩).2
theorem direct04462_check : direct04462.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨279, by decide⟩

def direct04463 : DirectRecord := (checkedDirect007.get ⟨280, by decide⟩).2
theorem direct04463_check : direct04463.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨280, by decide⟩

def direct04464 : DirectRecord := (checkedDirect007.get ⟨281, by decide⟩).2
theorem direct04464_check : direct04464.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨281, by decide⟩

def direct04465 : DirectRecord := (checkedDirect007.get ⟨282, by decide⟩).2
theorem direct04465_check : direct04465.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨282, by decide⟩

def direct04466 : DirectRecord := (checkedDirect007.get ⟨283, by decide⟩).2
theorem direct04466_check : direct04466.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨283, by decide⟩

def direct04467 : DirectRecord := (checkedDirect007.get ⟨284, by decide⟩).2
theorem direct04467_check : direct04467.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨284, by decide⟩

def direct04468 : DirectRecord := (checkedDirect007.get ⟨285, by decide⟩).2
theorem direct04468_check : direct04468.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨285, by decide⟩

def direct04470 : DirectRecord := (checkedDirect007.get ⟨286, by decide⟩).2
theorem direct04470_check : direct04470.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨286, by decide⟩

def direct04472 : DirectRecord := (checkedDirect007.get ⟨287, by decide⟩).2
theorem direct04472_check : direct04472.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨287, by decide⟩

def direct04474 : DirectRecord := (checkedDirect007.get ⟨288, by decide⟩).2
theorem direct04474_check : direct04474.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨288, by decide⟩

def direct04475 : DirectRecord := (checkedDirect007.get ⟨289, by decide⟩).2
theorem direct04475_check : direct04475.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨289, by decide⟩

def direct04476 : DirectRecord := (checkedDirect007.get ⟨290, by decide⟩).2
theorem direct04476_check : direct04476.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨290, by decide⟩

def direct04477 : DirectRecord := (checkedDirect007.get ⟨291, by decide⟩).2
theorem direct04477_check : direct04477.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨291, by decide⟩

def direct04478 : DirectRecord := (checkedDirect007.get ⟨292, by decide⟩).2
theorem direct04478_check : direct04478.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨292, by decide⟩

def direct04479 : DirectRecord := (checkedDirect007.get ⟨293, by decide⟩).2
theorem direct04479_check : direct04479.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨293, by decide⟩

def direct04480 : DirectRecord := (checkedDirect007.get ⟨294, by decide⟩).2
theorem direct04480_check : direct04480.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨294, by decide⟩

def direct04481 : DirectRecord := (checkedDirect007.get ⟨295, by decide⟩).2
theorem direct04481_check : direct04481.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨295, by decide⟩

def direct04482 : DirectRecord := (checkedDirect007.get ⟨296, by decide⟩).2
theorem direct04482_check : direct04482.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨296, by decide⟩

def direct04483 : DirectRecord := (checkedDirect007.get ⟨297, by decide⟩).2
theorem direct04483_check : direct04483.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨297, by decide⟩

def direct04484 : DirectRecord := (checkedDirect007.get ⟨298, by decide⟩).2
theorem direct04484_check : direct04484.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨298, by decide⟩

def direct04485 : DirectRecord := (checkedDirect007.get ⟨299, by decide⟩).2
theorem direct04485_check : direct04485.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨299, by decide⟩

def direct04487 : DirectRecord := (checkedDirect007.get ⟨300, by decide⟩).2
theorem direct04487_check : direct04487.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨300, by decide⟩

def direct04488 : DirectRecord := (checkedDirect007.get ⟨301, by decide⟩).2
theorem direct04488_check : direct04488.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨301, by decide⟩

def direct04489 : DirectRecord := (checkedDirect007.get ⟨302, by decide⟩).2
theorem direct04489_check : direct04489.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨302, by decide⟩

def direct04490 : DirectRecord := (checkedDirect007.get ⟨303, by decide⟩).2
theorem direct04490_check : direct04490.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨303, by decide⟩

def direct04491 : DirectRecord := (checkedDirect007.get ⟨304, by decide⟩).2
theorem direct04491_check : direct04491.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨304, by decide⟩

def direct04492 : DirectRecord := (checkedDirect007.get ⟨305, by decide⟩).2
theorem direct04492_check : direct04492.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨305, by decide⟩

def direct04493 : DirectRecord := (checkedDirect007.get ⟨306, by decide⟩).2
theorem direct04493_check : direct04493.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨306, by decide⟩

def direct04494 : DirectRecord := (checkedDirect007.get ⟨307, by decide⟩).2
theorem direct04494_check : direct04494.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨307, by decide⟩

def direct04495 : DirectRecord := (checkedDirect007.get ⟨308, by decide⟩).2
theorem direct04495_check : direct04495.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨308, by decide⟩

def direct04496 : DirectRecord := (checkedDirect007.get ⟨309, by decide⟩).2
theorem direct04496_check : direct04496.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨309, by decide⟩

def direct04497 : DirectRecord := (checkedDirect007.get ⟨310, by decide⟩).2
theorem direct04497_check : direct04497.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨310, by decide⟩

def direct04498 : DirectRecord := (checkedDirect007.get ⟨311, by decide⟩).2
theorem direct04498_check : direct04498.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨311, by decide⟩

def direct04499 : DirectRecord := (checkedDirect007.get ⟨312, by decide⟩).2
theorem direct04499_check : direct04499.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨312, by decide⟩

def direct04500 : DirectRecord := (checkedDirect007.get ⟨313, by decide⟩).2
theorem direct04500_check : direct04500.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨313, by decide⟩

def direct04501 : DirectRecord := (checkedDirect007.get ⟨314, by decide⟩).2
theorem direct04501_check : direct04501.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨314, by decide⟩

def direct04502 : DirectRecord := (checkedDirect007.get ⟨315, by decide⟩).2
theorem direct04502_check : direct04502.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨315, by decide⟩

def direct04503 : DirectRecord := (checkedDirect007.get ⟨316, by decide⟩).2
theorem direct04503_check : direct04503.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨316, by decide⟩

def direct04504 : DirectRecord := (checkedDirect007.get ⟨317, by decide⟩).2
theorem direct04504_check : direct04504.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨317, by decide⟩

def direct04505 : DirectRecord := (checkedDirect007.get ⟨318, by decide⟩).2
theorem direct04505_check : direct04505.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨318, by decide⟩

def direct04506 : DirectRecord := (checkedDirect007.get ⟨319, by decide⟩).2
theorem direct04506_check : direct04506.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨319, by decide⟩

def direct04507 : DirectRecord := (checkedDirect007.get ⟨320, by decide⟩).2
theorem direct04507_check : direct04507.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨320, by decide⟩

def direct04508 : DirectRecord := (checkedDirect007.get ⟨321, by decide⟩).2
theorem direct04508_check : direct04508.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨321, by decide⟩

def direct04509 : DirectRecord := (checkedDirect007.get ⟨322, by decide⟩).2
theorem direct04509_check : direct04509.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨322, by decide⟩

def direct04511 : DirectRecord := (checkedDirect007.get ⟨323, by decide⟩).2
theorem direct04511_check : direct04511.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨323, by decide⟩

def direct04512 : DirectRecord := (checkedDirect007.get ⟨324, by decide⟩).2
theorem direct04512_check : direct04512.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨324, by decide⟩

def direct04514 : DirectRecord := (checkedDirect007.get ⟨325, by decide⟩).2
theorem direct04514_check : direct04514.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨325, by decide⟩

def direct04515 : DirectRecord := (checkedDirect007.get ⟨326, by decide⟩).2
theorem direct04515_check : direct04515.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨326, by decide⟩

def direct04516 : DirectRecord := (checkedDirect007.get ⟨327, by decide⟩).2
theorem direct04516_check : direct04516.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨327, by decide⟩

def direct04517 : DirectRecord := (checkedDirect007.get ⟨328, by decide⟩).2
theorem direct04517_check : direct04517.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨328, by decide⟩

def direct04518 : DirectRecord := (checkedDirect007.get ⟨329, by decide⟩).2
theorem direct04518_check : direct04518.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨329, by decide⟩

def direct04519 : DirectRecord := (checkedDirect007.get ⟨330, by decide⟩).2
theorem direct04519_check : direct04519.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨330, by decide⟩

def direct04520 : DirectRecord := (checkedDirect007.get ⟨331, by decide⟩).2
theorem direct04520_check : direct04520.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨331, by decide⟩

def direct04522 : DirectRecord := (checkedDirect007.get ⟨332, by decide⟩).2
theorem direct04522_check : direct04522.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨332, by decide⟩

def direct04523 : DirectRecord := (checkedDirect007.get ⟨333, by decide⟩).2
theorem direct04523_check : direct04523.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨333, by decide⟩

def direct04524 : DirectRecord := (checkedDirect007.get ⟨334, by decide⟩).2
theorem direct04524_check : direct04524.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨334, by decide⟩

def direct04525 : DirectRecord := (checkedDirect007.get ⟨335, by decide⟩).2
theorem direct04525_check : direct04525.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨335, by decide⟩

def direct04526 : DirectRecord := (checkedDirect007.get ⟨336, by decide⟩).2
theorem direct04526_check : direct04526.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨336, by decide⟩

def direct04527 : DirectRecord := (checkedDirect007.get ⟨337, by decide⟩).2
theorem direct04527_check : direct04527.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨337, by decide⟩

def direct04528 : DirectRecord := (checkedDirect007.get ⟨338, by decide⟩).2
theorem direct04528_check : direct04528.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨338, by decide⟩

def direct04529 : DirectRecord := (checkedDirect007.get ⟨339, by decide⟩).2
theorem direct04529_check : direct04529.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨339, by decide⟩

def direct04530 : DirectRecord := (checkedDirect007.get ⟨340, by decide⟩).2
theorem direct04530_check : direct04530.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨340, by decide⟩

def direct04531 : DirectRecord := (checkedDirect007.get ⟨341, by decide⟩).2
theorem direct04531_check : direct04531.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨341, by decide⟩

def direct04532 : DirectRecord := (checkedDirect007.get ⟨342, by decide⟩).2
theorem direct04532_check : direct04532.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨342, by decide⟩

def direct04533 : DirectRecord := (checkedDirect007.get ⟨343, by decide⟩).2
theorem direct04533_check : direct04533.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨343, by decide⟩

def direct04534 : DirectRecord := (checkedDirect007.get ⟨344, by decide⟩).2
theorem direct04534_check : direct04534.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨344, by decide⟩

def direct04535 : DirectRecord := (checkedDirect007.get ⟨345, by decide⟩).2
theorem direct04535_check : direct04535.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨345, by decide⟩

def direct04536 : DirectRecord := (checkedDirect007.get ⟨346, by decide⟩).2
theorem direct04536_check : direct04536.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨346, by decide⟩

def direct04537 : DirectRecord := (checkedDirect007.get ⟨347, by decide⟩).2
theorem direct04537_check : direct04537.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨347, by decide⟩

def direct04538 : DirectRecord := (checkedDirect007.get ⟨348, by decide⟩).2
theorem direct04538_check : direct04538.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨348, by decide⟩

def direct04539 : DirectRecord := (checkedDirect007.get ⟨349, by decide⟩).2
theorem direct04539_check : direct04539.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨349, by decide⟩

def direct04540 : DirectRecord := (checkedDirect007.get ⟨350, by decide⟩).2
theorem direct04540_check : direct04540.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨350, by decide⟩

def direct04541 : DirectRecord := (checkedDirect007.get ⟨351, by decide⟩).2
theorem direct04541_check : direct04541.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨351, by decide⟩

def direct04542 : DirectRecord := (checkedDirect007.get ⟨352, by decide⟩).2
theorem direct04542_check : direct04542.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨352, by decide⟩

def direct04543 : DirectRecord := (checkedDirect007.get ⟨353, by decide⟩).2
theorem direct04543_check : direct04543.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨353, by decide⟩

def direct04545 : DirectRecord := (checkedDirect007.get ⟨354, by decide⟩).2
theorem direct04545_check : direct04545.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨354, by decide⟩

def direct04546 : DirectRecord := (checkedDirect007.get ⟨355, by decide⟩).2
theorem direct04546_check : direct04546.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨355, by decide⟩

def direct04547 : DirectRecord := (checkedDirect007.get ⟨356, by decide⟩).2
theorem direct04547_check : direct04547.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨356, by decide⟩

def direct04548 : DirectRecord := (checkedDirect007.get ⟨357, by decide⟩).2
theorem direct04548_check : direct04548.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨357, by decide⟩

def direct04550 : DirectRecord := (checkedDirect007.get ⟨358, by decide⟩).2
theorem direct04550_check : direct04550.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨358, by decide⟩

def direct04551 : DirectRecord := (checkedDirect007.get ⟨359, by decide⟩).2
theorem direct04551_check : direct04551.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨359, by decide⟩

def direct04553 : DirectRecord := (checkedDirect007.get ⟨360, by decide⟩).2
theorem direct04553_check : direct04553.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨360, by decide⟩

def direct04554 : DirectRecord := (checkedDirect007.get ⟨361, by decide⟩).2
theorem direct04554_check : direct04554.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨361, by decide⟩

def direct04556 : DirectRecord := (checkedDirect007.get ⟨362, by decide⟩).2
theorem direct04556_check : direct04556.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨362, by decide⟩

def direct04560 : DirectRecord := (checkedDirect007.get ⟨363, by decide⟩).2
theorem direct04560_check : direct04560.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨363, by decide⟩

def direct04561 : DirectRecord := (checkedDirect007.get ⟨364, by decide⟩).2
theorem direct04561_check : direct04561.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨364, by decide⟩

def direct04562 : DirectRecord := (checkedDirect007.get ⟨365, by decide⟩).2
theorem direct04562_check : direct04562.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨365, by decide⟩

def direct04563 : DirectRecord := (checkedDirect007.get ⟨366, by decide⟩).2
theorem direct04563_check : direct04563.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨366, by decide⟩

def direct04564 : DirectRecord := (checkedDirect007.get ⟨367, by decide⟩).2
theorem direct04564_check : direct04564.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨367, by decide⟩

def direct04565 : DirectRecord := (checkedDirect007.get ⟨368, by decide⟩).2
theorem direct04565_check : direct04565.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨368, by decide⟩

def direct04566 : DirectRecord := (checkedDirect007.get ⟨369, by decide⟩).2
theorem direct04566_check : direct04566.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨369, by decide⟩

def direct04569 : DirectRecord := (checkedDirect007.get ⟨370, by decide⟩).2
theorem direct04569_check : direct04569.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨370, by decide⟩

def direct04570 : DirectRecord := (checkedDirect007.get ⟨371, by decide⟩).2
theorem direct04570_check : direct04570.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨371, by decide⟩

def direct04571 : DirectRecord := (checkedDirect007.get ⟨372, by decide⟩).2
theorem direct04571_check : direct04571.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨372, by decide⟩

def direct04572 : DirectRecord := (checkedDirect007.get ⟨373, by decide⟩).2
theorem direct04572_check : direct04572.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨373, by decide⟩

def direct04574 : DirectRecord := (checkedDirect007.get ⟨374, by decide⟩).2
theorem direct04574_check : direct04574.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨374, by decide⟩

def direct04575 : DirectRecord := (checkedDirect007.get ⟨375, by decide⟩).2
theorem direct04575_check : direct04575.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨375, by decide⟩

def direct04576 : DirectRecord := (checkedDirect007.get ⟨376, by decide⟩).2
theorem direct04576_check : direct04576.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨376, by decide⟩

def direct04577 : DirectRecord := (checkedDirect007.get ⟨377, by decide⟩).2
theorem direct04577_check : direct04577.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨377, by decide⟩

def direct04578 : DirectRecord := (checkedDirect007.get ⟨378, by decide⟩).2
theorem direct04578_check : direct04578.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨378, by decide⟩

def direct04579 : DirectRecord := (checkedDirect007.get ⟨379, by decide⟩).2
theorem direct04579_check : direct04579.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨379, by decide⟩

def direct04580 : DirectRecord := (checkedDirect007.get ⟨380, by decide⟩).2
theorem direct04580_check : direct04580.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨380, by decide⟩

def direct04581 : DirectRecord := (checkedDirect007.get ⟨381, by decide⟩).2
theorem direct04581_check : direct04581.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨381, by decide⟩

def direct04582 : DirectRecord := (checkedDirect007.get ⟨382, by decide⟩).2
theorem direct04582_check : direct04582.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨382, by decide⟩

def direct04583 : DirectRecord := (checkedDirect007.get ⟨383, by decide⟩).2
theorem direct04583_check : direct04583.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨383, by decide⟩

def direct04584 : DirectRecord := (checkedDirect007.get ⟨384, by decide⟩).2
theorem direct04584_check : direct04584.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨384, by decide⟩

def direct04585 : DirectRecord := (checkedDirect007.get ⟨385, by decide⟩).2
theorem direct04585_check : direct04585.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨385, by decide⟩

def direct04586 : DirectRecord := (checkedDirect007.get ⟨386, by decide⟩).2
theorem direct04586_check : direct04586.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨386, by decide⟩

def direct04587 : DirectRecord := (checkedDirect007.get ⟨387, by decide⟩).2
theorem direct04587_check : direct04587.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨387, by decide⟩

def direct04588 : DirectRecord := (checkedDirect007.get ⟨388, by decide⟩).2
theorem direct04588_check : direct04588.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨388, by decide⟩

def direct04589 : DirectRecord := (checkedDirect007.get ⟨389, by decide⟩).2
theorem direct04589_check : direct04589.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨389, by decide⟩

def direct04590 : DirectRecord := (checkedDirect007.get ⟨390, by decide⟩).2
theorem direct04590_check : direct04590.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨390, by decide⟩

def direct04591 : DirectRecord := (checkedDirect007.get ⟨391, by decide⟩).2
theorem direct04591_check : direct04591.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨391, by decide⟩

def direct04592 : DirectRecord := (checkedDirect007.get ⟨392, by decide⟩).2
theorem direct04592_check : direct04592.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨392, by decide⟩

def direct04593 : DirectRecord := (checkedDirect007.get ⟨393, by decide⟩).2
theorem direct04593_check : direct04593.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨393, by decide⟩

def direct04594 : DirectRecord := (checkedDirect007.get ⟨394, by decide⟩).2
theorem direct04594_check : direct04594.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨394, by decide⟩

def direct04595 : DirectRecord := (checkedDirect007.get ⟨395, by decide⟩).2
theorem direct04595_check : direct04595.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨395, by decide⟩

def direct04596 : DirectRecord := (checkedDirect007.get ⟨396, by decide⟩).2
theorem direct04596_check : direct04596.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨396, by decide⟩

def direct04597 : DirectRecord := (checkedDirect007.get ⟨397, by decide⟩).2
theorem direct04597_check : direct04597.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨397, by decide⟩

def direct04598 : DirectRecord := (checkedDirect007.get ⟨398, by decide⟩).2
theorem direct04598_check : direct04598.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨398, by decide⟩

def direct04599 : DirectRecord := (checkedDirect007.get ⟨399, by decide⟩).2
theorem direct04599_check : direct04599.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨399, by decide⟩

def direct04601 : DirectRecord := (checkedDirect007.get ⟨400, by decide⟩).2
theorem direct04601_check : direct04601.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨400, by decide⟩

def direct04602 : DirectRecord := (checkedDirect007.get ⟨401, by decide⟩).2
theorem direct04602_check : direct04602.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨401, by decide⟩

def direct04603 : DirectRecord := (checkedDirect007.get ⟨402, by decide⟩).2
theorem direct04603_check : direct04603.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨402, by decide⟩

def direct04604 : DirectRecord := (checkedDirect007.get ⟨403, by decide⟩).2
theorem direct04604_check : direct04604.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨403, by decide⟩

def direct04605 : DirectRecord := (checkedDirect007.get ⟨404, by decide⟩).2
theorem direct04605_check : direct04605.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨404, by decide⟩

def direct04606 : DirectRecord := (checkedDirect007.get ⟨405, by decide⟩).2
theorem direct04606_check : direct04606.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨405, by decide⟩

def direct04607 : DirectRecord := (checkedDirect007.get ⟨406, by decide⟩).2
theorem direct04607_check : direct04607.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨406, by decide⟩

def direct04608 : DirectRecord := (checkedDirect007.get ⟨407, by decide⟩).2
theorem direct04608_check : direct04608.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨407, by decide⟩

def direct04609 : DirectRecord := (checkedDirect007.get ⟨408, by decide⟩).2
theorem direct04609_check : direct04609.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨408, by decide⟩

def direct04610 : DirectRecord := (checkedDirect007.get ⟨409, by decide⟩).2
theorem direct04610_check : direct04610.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨409, by decide⟩

def direct04611 : DirectRecord := (checkedDirect007.get ⟨410, by decide⟩).2
theorem direct04611_check : direct04611.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨410, by decide⟩

def direct04614 : DirectRecord := (checkedDirect007.get ⟨411, by decide⟩).2
theorem direct04614_check : direct04614.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨411, by decide⟩

def direct04615 : DirectRecord := (checkedDirect007.get ⟨412, by decide⟩).2
theorem direct04615_check : direct04615.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨412, by decide⟩

def direct04616 : DirectRecord := (checkedDirect007.get ⟨413, by decide⟩).2
theorem direct04616_check : direct04616.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨413, by decide⟩

def direct04617 : DirectRecord := (checkedDirect007.get ⟨414, by decide⟩).2
theorem direct04617_check : direct04617.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨414, by decide⟩

def direct04618 : DirectRecord := (checkedDirect007.get ⟨415, by decide⟩).2
theorem direct04618_check : direct04618.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨415, by decide⟩

def direct04619 : DirectRecord := (checkedDirect007.get ⟨416, by decide⟩).2
theorem direct04619_check : direct04619.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨416, by decide⟩

def direct04620 : DirectRecord := (checkedDirect007.get ⟨417, by decide⟩).2
theorem direct04620_check : direct04620.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨417, by decide⟩

def direct04621 : DirectRecord := (checkedDirect007.get ⟨418, by decide⟩).2
theorem direct04621_check : direct04621.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨418, by decide⟩

def direct04622 : DirectRecord := (checkedDirect007.get ⟨419, by decide⟩).2
theorem direct04622_check : direct04622.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨419, by decide⟩

def direct04623 : DirectRecord := (checkedDirect007.get ⟨420, by decide⟩).2
theorem direct04623_check : direct04623.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨420, by decide⟩

def direct04624 : DirectRecord := (checkedDirect007.get ⟨421, by decide⟩).2
theorem direct04624_check : direct04624.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨421, by decide⟩

def direct04625 : DirectRecord := (checkedDirect007.get ⟨422, by decide⟩).2
theorem direct04625_check : direct04625.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨422, by decide⟩

def direct04626 : DirectRecord := (checkedDirect007.get ⟨423, by decide⟩).2
theorem direct04626_check : direct04626.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨423, by decide⟩

def direct04627 : DirectRecord := (checkedDirect007.get ⟨424, by decide⟩).2
theorem direct04627_check : direct04627.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨424, by decide⟩

def direct04628 : DirectRecord := (checkedDirect007.get ⟨425, by decide⟩).2
theorem direct04628_check : direct04628.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨425, by decide⟩

def direct04629 : DirectRecord := (checkedDirect007.get ⟨426, by decide⟩).2
theorem direct04629_check : direct04629.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨426, by decide⟩

def direct04630 : DirectRecord := (checkedDirect007.get ⟨427, by decide⟩).2
theorem direct04630_check : direct04630.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨427, by decide⟩

def direct04631 : DirectRecord := (checkedDirect007.get ⟨428, by decide⟩).2
theorem direct04631_check : direct04631.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨428, by decide⟩

def direct04632 : DirectRecord := (checkedDirect007.get ⟨429, by decide⟩).2
theorem direct04632_check : direct04632.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨429, by decide⟩

def direct04633 : DirectRecord := (checkedDirect007.get ⟨430, by decide⟩).2
theorem direct04633_check : direct04633.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨430, by decide⟩

def direct04634 : DirectRecord := (checkedDirect007.get ⟨431, by decide⟩).2
theorem direct04634_check : direct04634.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨431, by decide⟩

def direct04635 : DirectRecord := (checkedDirect007.get ⟨432, by decide⟩).2
theorem direct04635_check : direct04635.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨432, by decide⟩

def direct04636 : DirectRecord := (checkedDirect007.get ⟨433, by decide⟩).2
theorem direct04636_check : direct04636.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨433, by decide⟩

def direct04637 : DirectRecord := (checkedDirect007.get ⟨434, by decide⟩).2
theorem direct04637_check : direct04637.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨434, by decide⟩

def direct04638 : DirectRecord := (checkedDirect007.get ⟨435, by decide⟩).2
theorem direct04638_check : direct04638.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨435, by decide⟩

def direct04639 : DirectRecord := (checkedDirect007.get ⟨436, by decide⟩).2
theorem direct04639_check : direct04639.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨436, by decide⟩

def direct04640 : DirectRecord := (checkedDirect007.get ⟨437, by decide⟩).2
theorem direct04640_check : direct04640.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨437, by decide⟩

def direct04641 : DirectRecord := (checkedDirect007.get ⟨438, by decide⟩).2
theorem direct04641_check : direct04641.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨438, by decide⟩

def direct04642 : DirectRecord := (checkedDirect007.get ⟨439, by decide⟩).2
theorem direct04642_check : direct04642.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨439, by decide⟩

def direct04643 : DirectRecord := (checkedDirect007.get ⟨440, by decide⟩).2
theorem direct04643_check : direct04643.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨440, by decide⟩

def direct04644 : DirectRecord := (checkedDirect007.get ⟨441, by decide⟩).2
theorem direct04644_check : direct04644.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨441, by decide⟩

def direct04645 : DirectRecord := (checkedDirect007.get ⟨442, by decide⟩).2
theorem direct04645_check : direct04645.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨442, by decide⟩

def direct04646 : DirectRecord := (checkedDirect007.get ⟨443, by decide⟩).2
theorem direct04646_check : direct04646.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨443, by decide⟩

def direct04647 : DirectRecord := (checkedDirect007.get ⟨444, by decide⟩).2
theorem direct04647_check : direct04647.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨444, by decide⟩

def direct04648 : DirectRecord := (checkedDirect007.get ⟨445, by decide⟩).2
theorem direct04648_check : direct04648.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨445, by decide⟩

def direct04649 : DirectRecord := (checkedDirect007.get ⟨446, by decide⟩).2
theorem direct04649_check : direct04649.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨446, by decide⟩

def direct04650 : DirectRecord := (checkedDirect007.get ⟨447, by decide⟩).2
theorem direct04650_check : direct04650.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨447, by decide⟩

def direct04651 : DirectRecord := (checkedDirect007.get ⟨448, by decide⟩).2
theorem direct04651_check : direct04651.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨448, by decide⟩

def direct04652 : DirectRecord := (checkedDirect007.get ⟨449, by decide⟩).2
theorem direct04652_check : direct04652.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨449, by decide⟩

def direct04654 : DirectRecord := (checkedDirect007.get ⟨450, by decide⟩).2
theorem direct04654_check : direct04654.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨450, by decide⟩

def direct04655 : DirectRecord := (checkedDirect007.get ⟨451, by decide⟩).2
theorem direct04655_check : direct04655.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨451, by decide⟩

def direct04656 : DirectRecord := (checkedDirect007.get ⟨452, by decide⟩).2
theorem direct04656_check : direct04656.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨452, by decide⟩

def direct04657 : DirectRecord := (checkedDirect007.get ⟨453, by decide⟩).2
theorem direct04657_check : direct04657.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨453, by decide⟩

def direct04658 : DirectRecord := (checkedDirect007.get ⟨454, by decide⟩).2
theorem direct04658_check : direct04658.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨454, by decide⟩

def direct04659 : DirectRecord := (checkedDirect007.get ⟨455, by decide⟩).2
theorem direct04659_check : direct04659.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨455, by decide⟩

def direct04660 : DirectRecord := (checkedDirect007.get ⟨456, by decide⟩).2
theorem direct04660_check : direct04660.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨456, by decide⟩

def direct04661 : DirectRecord := (checkedDirect007.get ⟨457, by decide⟩).2
theorem direct04661_check : direct04661.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨457, by decide⟩

def direct04662 : DirectRecord := (checkedDirect007.get ⟨458, by decide⟩).2
theorem direct04662_check : direct04662.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨458, by decide⟩

def direct04663 : DirectRecord := (checkedDirect007.get ⟨459, by decide⟩).2
theorem direct04663_check : direct04663.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨459, by decide⟩

def direct04664 : DirectRecord := (checkedDirect007.get ⟨460, by decide⟩).2
theorem direct04664_check : direct04664.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨460, by decide⟩

def direct04665 : DirectRecord := (checkedDirect007.get ⟨461, by decide⟩).2
theorem direct04665_check : direct04665.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨461, by decide⟩

def direct04667 : DirectRecord := (checkedDirect007.get ⟨462, by decide⟩).2
theorem direct04667_check : direct04667.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨462, by decide⟩

def direct04668 : DirectRecord := (checkedDirect007.get ⟨463, by decide⟩).2
theorem direct04668_check : direct04668.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨463, by decide⟩

def direct04669 : DirectRecord := (checkedDirect007.get ⟨464, by decide⟩).2
theorem direct04669_check : direct04669.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨464, by decide⟩

def direct04670 : DirectRecord := (checkedDirect007.get ⟨465, by decide⟩).2
theorem direct04670_check : direct04670.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨465, by decide⟩

def direct04671 : DirectRecord := (checkedDirect007.get ⟨466, by decide⟩).2
theorem direct04671_check : direct04671.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨466, by decide⟩

def direct04672 : DirectRecord := (checkedDirect007.get ⟨467, by decide⟩).2
theorem direct04672_check : direct04672.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨467, by decide⟩

def direct04673 : DirectRecord := (checkedDirect007.get ⟨468, by decide⟩).2
theorem direct04673_check : direct04673.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨468, by decide⟩

def direct04674 : DirectRecord := (checkedDirect007.get ⟨469, by decide⟩).2
theorem direct04674_check : direct04674.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨469, by decide⟩

def direct04679 : DirectRecord := (checkedDirect007.get ⟨470, by decide⟩).2
theorem direct04679_check : direct04679.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨470, by decide⟩

def direct04680 : DirectRecord := (checkedDirect007.get ⟨471, by decide⟩).2
theorem direct04680_check : direct04680.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨471, by decide⟩

def direct04681 : DirectRecord := (checkedDirect007.get ⟨472, by decide⟩).2
theorem direct04681_check : direct04681.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨472, by decide⟩

def direct04682 : DirectRecord := (checkedDirect007.get ⟨473, by decide⟩).2
theorem direct04682_check : direct04682.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨473, by decide⟩

def direct04683 : DirectRecord := (checkedDirect007.get ⟨474, by decide⟩).2
theorem direct04683_check : direct04683.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨474, by decide⟩

def direct04684 : DirectRecord := (checkedDirect007.get ⟨475, by decide⟩).2
theorem direct04684_check : direct04684.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨475, by decide⟩

def direct04685 : DirectRecord := (checkedDirect007.get ⟨476, by decide⟩).2
theorem direct04685_check : direct04685.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨476, by decide⟩

def direct04686 : DirectRecord := (checkedDirect007.get ⟨477, by decide⟩).2
theorem direct04686_check : direct04686.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨477, by decide⟩

def direct04687 : DirectRecord := (checkedDirect007.get ⟨478, by decide⟩).2
theorem direct04687_check : direct04687.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨478, by decide⟩

def direct04688 : DirectRecord := (checkedDirect007.get ⟨479, by decide⟩).2
theorem direct04688_check : direct04688.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect007 ⟨479, by decide⟩

end DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
