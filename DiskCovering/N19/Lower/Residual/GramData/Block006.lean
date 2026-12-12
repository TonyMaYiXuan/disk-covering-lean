module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block006
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨5886, r"4FOX@2k0&S)~J9Blz.1hfCJp;0lwad;zPH*n&p52uY[bi:*0W3*TR4olIVah&9cBIxz;yV2Lk]HARQVBL@.U.27@310JQ/@G7SI$3R*w@xmgQI02H:200u#z-.81MAU#TzxCj.C)Ts?U6ygKl-p6S1J+ei4f@^WSNaP;9N39TrQZvBF&.yUavMo]z05ylFz^.954Q#bYXaGi~9#Vw8HW.qx0FMzlPRs;2cL+y3VN#;3pcSwI$P:A&N^AsIsU0dtj6w%51Y,$ETntf&[x2:1Evx]6q+QKqAQzTOAoT6VfCfIMB@aSX3-,jA2oqrf09Zh;7N9/D$?Tt^9C.sMkQQwLJ:)f2UGWJ;1:y(*@PlY3WMZjl%JF~%T9IcMwJAJF3TMek0KBmPASsF.5#s?e01Kpun*nkDpS7tJ2Xncs8j&Q36*3J(i?(Oa!mA5rU:QHekKns%!?tt8(*f^]qLuh~et&q)&Tgo^=Y*Ysg6RCCAl@cZeVrtf*23_q?oXU;Z[wvHsR8*7$ih=V01AP^rikW,8uteYuwPv(Wc=M#KBxcoO(.Y77eZ0DvH/7R(cCY*fDkIzVUaWaqyZH5*A$@H/w9;W8tsoVT!sixCRradQ/Rx$F#ra&A~2XyN,#45MSiz=#:=l3bfcyka9&J9Xx.JKl8NdnLca3jTm~pk^I##i,40Elj1I1n+2i~FsGtB5M:c^Dki3H&Dz&vn802JUkds/=3IK]6f0-PF!T#2ngCK,wbfwcn7$?WZOC1(oVJaz$XFPnvHV7yw%e,gMIU*DiM/p28RD2(xYbz$3Pu0_8NLT-/wuJ=E#VHVNNYosWlin&Cb9YKJ-uOZnT2dD]BwJ(1ma5Wug]~CZ+nz/5SRI-9-d7$W.v28uK-etC%g9qe!Ed2.c.HGZg&+1m9RZ7pql?^UUF8^(u!rSQ3[*zBbXkr#jUAAHGUWUQ;q2(Vj2YoLehZGX,MFdJn9j4/)HHvOX~1v+*Qgw9G;c=dEDwCj3p[ls6,n!+8W9S,bFgbu:0ir8YvA5c-OKBE&7$kA@A~QLno+qOx-nVf7:+@!.?,qQZQ7dD1IeAd1n)IDiC!:$K_bYW=:AEGB-q,x:f(k8H[]V^O*z&ksSn?TMb6Ya8hjfgV5S5i4W?-@R&/-Nn:NI@S$Nx#SxQ,P7pC1!Ny$Lf3B;$&Sq46kOii]KyczZzCYiFJR#M5IRA:fMr(3V600?s~WX3/MRz~rDViI+V7zuaD4wa;tWsErJ0[a6aj3D9p6UqchgJV)950nZ.v)7J,W7bF/n5mx-[JJKvQV,xFi*qnSz)mh9%#;3OHUPXyPlOe@X~_P3E*sea3:.P@BB-1go;;-lh*2-nx_9U--[a!Re5e0A0tOJ(!qbGpFdkCa1T3w.Zu08n;cui?NL&GcA,#Y@cx6lLx@LxqTv72*06G,dV1d8=s7Kroy5#X^yl0fT@6rQxozUac05wn=1jfc(1o7;5/ey]6zb7Y3:YEEMwphZF8h.XI10et]IlIVw3h#+LlL^psWUcfl0u=7/X8OYS=ZXU.5/8fwXsir~tm(cNl?Z@**@JH7Ss!/#9EKU0(+NTFwRhbToB_O!-Dt&92YqZN!uy@g7&^vE$[kW@UJE0w1-Ge4L1FBIq$)XsDrXM)MkxR+s.^H]W4LW,nk+9OeU&/@c+?tE:3DOMgyi$ExdEV]VF@I7POp4Xli)nCoN@.x0/y9wU6WX^a7)5t3tm%gKlhgV/(GQ;JNR55OeVm!q_:$dATW3Ue!E*zv4HivG18/d;=G7gAm%LvWy%xkwA70sE3i,%n]1F)y:?/BHI..s;;YI3S]tllzkvY&k^d_EWJRh)Xe--ua1CF_hzHuoiL%[_S0bOQu5!R]SQvH5D!?D6(~w^AAhH0MFcL=cpmuUP?rxU8?l2dB!iVflm88_]c[-CO2MPcKD@!1hO[p[Z]6HvrBhJTy0R@[@YG9zCw_H4Uhv,j~Nvy$wBH,mK3IGPOxhO#bUhf+btY-#.+WYfvkh0_9y_&kk/1Afp3)v6?w5jl!&VB.$0hx6bWw3:2&-W.T]2n_Ja(-k0uoX)=91KH~HQXXHV*nS_B81lL[REGO1)u=ga&Xc1BF5-zj0XcYKE!2EAMuVy2v/?lhHC~fBLEcJT,+ClNa5fBKTA:_N^$q4/CXdRY&9xQB]2u5761#BCv#aaN._hKqyR=2@K*O*fK8AErSSl~PykuL0t@)SHIufmgb$y00&L(_JfPw(AMv]f?]KwRF:7Q%Bin#mn!EvgPnXx~/+bzY7-%90vN2VS1;dU:(zY+]WIskTWij751SLALAC_~kiC+K&2pC9#K7tucFfd;53qGh*0SFr)5d*(4Af?D?vndQb18@!_z(os49d!y)%V?q#fN+GhUI#0!6cDYs/[HX#IwgToQA@IFT5#o201#d+@rQ=dpImJ5N2LFHyB6hw28D3;FmSjkVNH+(OFe2!YG,7%CP;tI&oL^91N&A89vChtD7sC_XqhZBXgvK%pB;R6(Co&UU@E[ba3d&q6[X-L9!,$!-sv9&#jk791Gw]+!2_0LOI^l(?EvETR)Zx!5DTrpqE!P9%fMB$77?j41Y5cDaB$*caR^Ed@uMF5@Vhra@yI$YB#]Rw$IM_GvX~L[krZ&e@5#jFG;:%P!7x]qeCu/$p%m&P$&b,*VZoV6Z99uLHq:0dOZOSquK%yZLR=CbDWaAVE(/dpMF9:tMW/Tcj@^^K^DA~]h6%[5M?lhMs-#//6G%E),(WHCG%XEJKlk9I?I8fR!7:zaIQv[M5xvLAWyDs$O3VC;GD8BAc$Ky/-8FaB8dyM6Ci:Xx)7jexuzD=#vEK4LXi97U3x-&E3hY5i*s&&CQH?wn65h-AgE0:H$9]qJr07YqZ?QT*y&X4WNL/KcZ7kL1z%Sg8g)t/-Eirf%&Io+FQCtGU-4r^J)Sg-S6v6_aK5=/OrV[DREdUf#i4Xh!#Om/$=Af[VO+E5n(v54rvI;U)-;-]vSTcBRB.BBqegX(twFzFv#U:O27zFd*#37TjtcjUr65ZW)YS4%y2t/4io3%2S&l9fk.Cs1Z6*gljFgA2q@;IzCeyy36v,u_doemAsIygQ&1XtBd2,*H#*hEPqUWie!,f@MU]sav#ovlJ*pr:c(OeoV)#MDS?%#XS;HYyd~;]0pT1PvrVKJuyP]]JB#!1U~gn7f%2UbH8b!m%W/E8ioGPGPfQxT^SvC!3#kLMmO*=1E/&o(3&1Y?pxrzjc0KFvIPXfFF@m0kG?Z9Gs)j8sa-*NQ3,RcX3z:xX+#Am3zYiM=sXh;hg2T5-yD=;6]wP.v,%iK]Y=FwriUm,Q5a,C!~M+h*M(H[!hl4pC;Tyn))a*Jp8amTLrhk$@$9WT.A~1j)L=%W]k=%en^%qGjLTroGpY7ykp$,&KJd)jkBr2(vScD&4:/fCKGk*C,sq~dYr4do:/hpdcu@=q=-^_+Mnk.F;wWWt:%tN1Vc/_?;sk6e=GI9=2hq,=6]S(gd&uG(xu33ugL0me~E*?nwkO$zKt$q,~:1p9yr0yc071E#doEV$jyHLpij7[(AlE~iq?cTNNQhZqZ#kTkWw%25)ohhSFXaULb1l$H-mCiG5(_gUk3;+]$^Cvp$d]QJ(I;CT^!%3!%ESwMYIPJt&&p,9YuSw-Vl6aL^QC_VR)5Z2u;3knU^ocGHPVRD6Z;M;pD%~P3;/gutQ7x0l!E:F%(!Gjf7c=2pf=A5x@l&iM$cMnW-0EWM/yJnSQ-KdnQ0Mc^,vqh#,jKhhaVdzxMejHP$#5@aTseR;thd9x5j%ET)JN&y]pah;am:Be]DV2,iY$(d2kQl.y5Swj!n?g%O+xD__L5[_$Xc9)qKwiotViT1,Q1Dl5az;u]5c@OyLym6)#m)VQhNFhUkNEC4(Fs/*kVx6Y0JOE=L~(b8A(IpEfBdHp/jiVKxUL]92(d-k?s2m?j45!E@izF4s!*Ki0VWQ~8)5a0m-)lQlbIP+VKEoRmE&4Y#FoH^kLF##;R01E&~WMGlNVo6O%SyG@BQs*p:vo-R6[S?hmTmS.C4FE;6c&MMJBgZ7,Gu1h2176ML%:aOom0f-!@+[K*[rFtD#i8W+S!%r;R7]Hl2Ye^[U~j*,r=-67+kV5g)YrYs+Wdvef=d5(ejqwrv:]41&A0MO0kERmM4SKuj]ky=0HoXS749@f=SZfgUdBMoG#b%/b9N@j9zT4#ZRFP&/aIC(wthb_E~pb9v@D5TXS,]poHK:)TGhSV2=aqkC??6u=h:n17:Lsd4D7^#I4mhpTU0^YY,GpM%mELxQS^7?*C4%Uw&9gJdpQ~CI[D=6@:nL-5k*?;K?RrqzXk.m$M2a4TkxFN6u.ydIlKo=0CAjD9!ShXa![bP#G[(:68Hiqsl:_e@ocooBapXuS&S6YExRP:t)NtV(3mVg._kthiK%o5160CEO1J9L=ZcAmi09?H(-wLr[[*J~A2ArNQ&;t/au6ak$_ZD]X6*P:2YXDgjUm3fe&Qdlgl4qyrz9jYuKZ)+3dBz/iKEW023gL~eadc-iG1zGL;,6p$AAwOY:+mBv05gZOegjpzME]2Q$b@G=1-on/Uew!=,0_MSn!yZgZud4EO,~w5CDUOiPDNw@5uzVrantDP)z/0KaNG-%6O.y0=Wn9K]SWbu7d):+Cpn7g#Zh!-r4f*ci](i+!Q%jdjyK~qE0x+prB9z$[[h:H/G%=HKHLzF3(!!034nuE2#?GZZWfX6bBppwak91)CSWcuvajFDc87fND9sn03G2/0rMnrWGuNr$+U-E,pU1aghI6Xb:cH.6?/,*QZl-wS^WLXN0HQIhzDVa%y(sW@2U2w)gp&OTC;H4pbek])h9Wvyhds!p_I9B0bs-tv&)d_f;5K#h(D1U$~8WOB+(j:?3:@GrQFs_QRB^mSL0GG0KCd)n#umL052&!]92nxRJ)qVc=0r&jB,*:Pjgv6b6GkKUL2H.Wd2xy0k56Saxf]xi^A7NA&p200yn)=0PP~cMvH_EO1vo;FCoI,B_8WE^C%x$QHJSG4@i?mr2kiFof0t~@J,+0Ho^YhwJf(0NR/oL$)XIu0t]wut%&Fl!2=Lg!#gTK3f(2yjM=o/Bn?zy2%%]JpA1FdsXi[w!aHC~y^X@/fs,0ca)M)G5V8ZIwj_[&I,)/Z9*=cC3/$;lXeMJ/B]!A51Xv(Q=o7%pjur%SHF~%Ozc6vNMRdL7t7xni7@L&m0QfrUsKVvMGmU)O$](GV0oC;C.6@xh.u7#DJBxulrJCduHBcq$9!Ezun91676SYsWc.BHu-pz_=h,&dG5hwSi-jx:c;g6ynr[sAV]U;8vRT,+)K1do&pzVd14p*xTY5zVDCV?FW7^r4N/O74s4i_Wr%%iCSbh(P-;z%HV%AJTc3S3D?VmuReUno4CgWe)IridDHn^G$A3~H,3@9hbvk7Wh(:qvzXfu]wag7e]rurS4H;Bh,d!8r:5nRhstLlZtZOi,A*2c9T[8Lu+^^NdL9,(lkiaDB6O.IcDldFS;(03d1A@Sml%NMJ%,q@&s_Q%diQ[Z)9JWRUiNuu.Dx8WAffUj,h?Np36uK]ak$21r36zOP@8[$t^(+1?:RZGaxBrjYM+aKO+yqiD9GMtUfIj2xGgl;pb2;WMUvZ2rC^W$S9M,s[mSfB*$@7!t_WvU.4*e-0c5@bZCz(x#2cC;TmE^Nob(b15+))Xo3a=Ejpw0k:Z),GNiI)!Wvk*0Yc+o[C?Z+%?$.oy]c54u67wcpwC*=KXP/:uN)@/w/SWu@A0%vK%.;gNf4ypNk2J1o^bHEaj9PirO9D@[?odgb7=-(7?:2l9S!jtr7JfBGUTE=BeOMuuvO6yH~p7.3:*;ggecIEt;kn]9sdHwm5+P4T*)-dSl?~&:lu36G+$z04ydOxdEHZfC%N7kpKVF[wAYNe22!)1IZqH=rnND,OlO6eVVjUU_#4[[_94#IS(yvdv@D^JFN(U.-okh$EC[bg0&Zum8fmNdH]HQZ:%C]z*Srv)rO$lDuXUjpzmOP9YRurYuBTQQJZ&p]bl*7H)1nivdR*P#qF!4!&#%m=1%-mfJz,&JrN6(x+HxgoIxq(Ie^&lksHPG;HsA(?W58z&f/JX*4[=ci*!df+C?KMj0yc(/n$PWaKQY^(odST^M3Me*qTxQ1+P%CiV4Wu49~Yr4tArrs*ArSG%,db5:;8I$^ch*JIfY%$l,Z4u.IZ]=A8pc7;Xl2qBE+AkNN*wL/c2h56i!cEsXDJg3Qq!Wc:E04vtyIul&YvfDSk4WNY_6U3.XyoVek8MPj7rP_(bw1,gf?G?vB0&0e*S,v-L3D,/Qm$Rdeol[l=-ENRLSznr(5Bh3oZT1.)UROPt-[ulN)BWNEW0sq,!9&^#fGgjqvaYwF6Y#?)97@Ckd-(L7.2O$Z;kb(+wqo@dQZ@fXB6uUrcS6Du+Iw.dgdrST5!3FUbZW/mXP=l5x?-QUDl[gfKFoF).9#g+MfR,Pna1DZ27*8mG17M8p3[LKy8VN?efl-4C3?Btbv)/zxoQ613Pt+C;xe]VRqypV=#*b~NN/ax/@k@UFlursRC+/2MFCLuvpCLXZgk$]tqhF@%A,o~_BFT$O9snfQKobYy]V+U&2[ry%zF5.XelKS6amc6v,n~GOpBN10CeE?T0(dc,++-2AA4K?w3-3J]A8N6o052*~jLv[^(ZSIb+6jal4UE%@aa(]S%Jn!1R=@ei$G*-(k~jbZe~kc),1y[;BVyed8cQ%IroUU10Av80-Ol;=?/,fyI#mle?Bh,Q3(h-5W)=c@Qyw[@0ii;60Ur#wSSTDj5Su(*-ripkyT(FRQW%I=1oJc?Ih&_[q-r*#D*#vSOAdZF23F*Mf1Z40+r0E6e4M%n06/e@5,5]?.t*lqHj6XjS3.8lcxrUOKq0&M*,^:X*pltG^HU)3#Lkp&9~^w+-JS4=PLzBSq1;Ig?O$9WO0tIjYmmT/0mTW_jiiS,7ZKI^kmM@STIF)RnlegoZ0H^@.@(Lyia=]Q6gY5e,.&0TB4a+[oP!svrV]-6av$WQ0;G!rVYuhjPe_l6xIpIy06Y=vqsTy%.gTlA0@TpR8ZQ&d76~PuhW;=F5FM?uu(5LZTw7M-?J3zVzo@!tx)JRV?A,Kz-U=kYbGFJH]plm-8%EoisM)e1X)T#)vH:VU,$).rMtb?s+cr2.v,UPo4+xv2,G%=)E--N%oTxG/*F(r-6q=G3pt5B5!RHeHFlxO4D^nT!kU)q11&,;y5Wg-!GAKXvB7aB):@?)Z/GApNJ%P?V0*z8&o3.-;2IdDlYD5GJ0xR;j[MB7xkeHk!YZsg/5)MhnoMuRpCYeZpwgEW6-lV_-827,,PWd;hYXk)Y9p3fI0C]]6C76WUG9sG95TI-]fSC(PwNuf@8Hu)Pav7Z8(nNA+TBJ)_KY&f_4qk+aMzlaLBK8o9H=/,]!q6!k0]B~:ZA/xQYd_viit)6lf=y11Z7hX&9jX_~BpSv5pep$[xF+^#NSWy(KdVyVjrVg^WcjR)M@66WMGIC)uoKNBJDSP#TbPI8#VhipcQupvUibjlyVV@@f+t6L&V/@~5$91i!^AoH(EV)]bXp78x-u@sr+_@/Ey*PaZ*pqGSw-Fp]OHV/BF4,Bfa7GY9nfFNgaXYRA[zwl05D^U7WRIbf5F4WQoWEOK!L)I-qxlM58Pv+.]=bU2mqq=AT)G.67HI-k;:oh34)6@I54o#9;#G%(a7*GCMF6s(4A8XsZP_*DF6SCFdjB&yGM-2jte/XxIGJkO*%P#$bbLrzwreL;K2XH)5ggifrKF/1A+;ci4@0.PJxNuBhd@O#%UtZXD1+og5DY+(4kY3P*0WrWj417W^lxk;D5wk5C8&19SVtM;Ir*^5y?4EPqqV67UCjz^NpPDtc)0t?Bv,euD7q./8cPq2vDsAscpVAG62R^;Y?o4y5Q8Nz=gEj*E$P2*Qqd(5C;D.g9k)G8;wUSI77uAHMMwgB]Z/j,yyJuANcDd[:u+NhSQregF/sPZ!G8pCq~5D96(*zg~Y.a+sD32vsqig/j.n]8Ygz5r/mQ5$UrbB(=KWUQ$yq8[i/Lu0G]RT,,A%PD*-Z^,~T-Uo&p:]k2B6Vd,e_rA=]E,bWvpFd4m=Y9LW5Ph/rcCO;7#V!m(j6]r9^u1.N(;r_eCIrA,HspNNzo1aM6#g23.-EW7)O8!CDiRj$!)D#5#E4YdnuME$_,!DK/yFou)#dYz)Vfxwb%TY3NlxOw^$dpN$/@ZP;@JbHvEWdxA~X9io~QQ&vQ,#^SrIo@:mf^P9---uszBLA6Hln1xd/Ey^iG=7brM2,UisNi8zidB)toR&0Q)SU5-[OUk%01!U=Z&rOFCAx5pQju.!cURWz=hGgk#tzL+?]&:pxUTlUiRHq-6M@JfSv2H,M:vSGT+4?J!lxR*1^1sH@KXf^otn&vXH.:/e~9eA[0xTwGN[ie*0;5csBu_ZWjK8%2ErPL!rE7Im#Q;eWlMR=O&xw$;]aF_mF$d1AwcA6e8i(n7FOU1qN5rZ0s.$T;f;J*T).+)9&KOvW5#JD.:xrZ5U1Jw,~a#&0t7NTt0K!ZWTkt9=To1ad%Zm)-27NSE[ZW@(.$SFqIYhF[upHJpO--]QJfU=J%c+b6(N:b0FeL)R3[zv-kXwm.9u1A8#9AJ@G!HW6RH+7AMl1kAr%I4q5;)E#xSNI=W5,!PuB+&6qH!4D0r9ICY3Vf(fPd*XH7nWWg*T14x-[=uz4l,WP1xGLJ47ET*2-#D/Mw0lni+SkMy*AqD@$l4jEBD,z*h;,aT3~^5XTek35$3imJhZ#RIzULC5.2/ZSp+)B0cKRcjbHE#OAp,Y8sao(2hc)mcZ5;;ka5C@#zwJ@S*ouR?)-UQWb=7qZ3:qjmfQ:79G:00FQC9kL?/4?v7I%4q[@tX78fHyP&jQX+1cXh)#ai3;mV#%rO&UXC_4t7#UqM@9KrM?j92g(geQv)_F@A#X[7un/(f4d#,Yfx*HTAe:g32L_k85Ypx~0)YT5QqZh_B1VcR5ef!_MCJyr?luEeSePgP.By9NIZ^ysCS[!3/]0xqfDA(OTPFm.2Ta~.3KfU=Ps9uh#b=&BFerfd,Cp4^F,&w;&as~Y*5^#-$UyOtu3-lbE/2hX%&94M/QHpMun1D$Z7N9QLgN5~bQP$Kn!o]bySF@~Bca41fop-5wtxg/1JQBMJSt,W&/8zhIV0g:W]hBT1c#AxT,VLkRyh#l%ysL0KVJ^U]ruR:v-fN_4~5.%w9.[9lY)AjEfSMNN$(,6yoO^Ic=0;SODvSnmvdP@QUC@_)/(A641G!5gaBUvUsB*ZAQylIy8sFQ*br+hlm=kxfvI-jk;z2h7)&LS3sTnN0&D#MKoNi1Pa4Z6Jo((#0fL^4x&RaYpRjD7+5?GycZZ5BfZPA9Z7U7Ps_jPo7j6LHadMq2M@XMJlLQO.$RC#EgZ*T~C/eJ()*X1x)39J-C/Q1nlne+PSoGzi@#gsv&ih:cNC5*]Ucg1m8TOQYJCTRik3_&g4^IaoiT^oYM/KXMHcS!bcJcXLYw,2;86kZUKm.f!V39HavVQIzqD*eNn1DivBMV4Njxinf+ypdmA0r]/5TmT/!l)x)8L@/E;M[?j4#BRa2pcXSS??$yy:1/n)SP!YeU:Q;Zb9I=Q_)l:By1t5M3cT~J:w/oqegaT&Y+gDR4dp5CUBf9M=Rs2CpN%=bFBGRtOBsjehq823K0Q?Fc?FAKl~8A3D,7n00N6zKp?5[d6IL2pUUr~@RA^N?*_;3irlX;Ysp(%kb%ZLq$qs6$^6W4md#VWOt%n$1V*kFNAbmsE4l42(sO,8(82JiztCR$stQt-PEVFI],I1u9XA=ET9z[!8aRI%4LBeUnb;nH8yr?2!Bi#JNyt~f=VZ6DwEq6t3]*r#F7kDPx2(8o?lV0lYZ*W1i+n+M5ak&RWxR8,z3_-#VlkaHrbVwJ3qo=ObvzfR#-h?@)_k@iHP-P20A9.@ghOtyW;8Xv;z;Jng8mbjK8eYT;y$O+&r*]W-&ZR??].e(qCV[;9rbXt6K.Vizz9R_;B;FSWaPQMtH!7lD(e3#^8_)9ELGaS9@;$u1H,r;mQh:*rjlUDsTsp5q,rxm,L,;d(mWtJ[4]iPi4Xt#dYRF2?@za+0!V%BOYt2](4!DY&I%FCOI#^8*X/5-[67,cAMgSWJMS,)!xV*:0=QMa4QD2ahtE!4c5Alz8kUG8wN02vQWdm?%@[iVG7zB]OF]hRvu?[-bU+4Y3;:RXVpq=J1$ueOt?axBr[q!-BBU&SqAo5gsOkSg:i%--Z6Daq50&56AGjkbMQTcZ3dR6FH,XY+40KE]=d(Onu5qI0v?vn=e^oxe8+VlVEx)1E]r~CK5fJQ$B827a@FI5a@?8M/*gDP!+?tH3HC%fXKu~@4GLAnaq9BSONi1+MPlSivV5+LoteCc&bc)h9vJF].3CxdeKm(hIj976b@UU^BHQr:.OU%7S/Bd9?I:%x(wNP,2Mvf0jf:r7z325Y@Q1OYvuHKuaA4IoeoEQ[yh,tz=Ow;_,-RXw:LLi7*&bP.NTocuvz:0IXSD~WD7Lfm[)ki0V/#3*)Qn951Ih_6hWuBc:[+[606L2ZvDyl.wu;BxD0q^gZ$cv)mkN?JOw~$2A92)e44d1mAqQ(odB__k$eE_UBg@;Ob/Wc4sy[YbN8EYBv]dd[:i%;)IJ;gNZO/2A[x[tc1IK;wMfB*c9vXCN@YI$;aA?LBe&iv.2=Vg!w3nOqWnJG:I*IG&us/M#WG9JyQOTp,5[uck.i6Z9_g98):V;qBP(~P!HJXmRJ8U=#eL7H@32g^dXy*-mZ:zPdcqBJ@=hT/6*4=fgOQYHbPLH-dGqTG(:&a?cF-Xu?NEYT_.0]Z~k,uiR2OWCZF.VZA:$mpT9?=j5)2@Q_:8#W@Z/76:;0iJi(G%=I/.cumL4J?^:LX2@DCHck]i1ahg+fg*=5zpuOFAq4jwRePkY(QNiLLpM&5]v!!du+6TL-/e)-i-l^jBMdgr@/E=K$UyR;SC%XIETM4=C30pZZx.x$BRoPe&nT=*T;fMBgr#-m=DpEfx:-ubRvu3tJnxc/=m[h!fe(S-a&-tpXX/KyLJnvC+4+*WwCL)r2g*sd)BvEiIu[xDs3u1ZjWQbAg1tE[rHQd;HADJCO=XoG?CK%zo*kkEsTn~H~BU[z5RjpcMO$Gy?(/Shn4Fu1b@O-vx),/KCmK)93(!Y&9(Ws0s(j#co0zFxFus)F!vO6jA2xbQQSd-?v4x!]Gka,k,#t%erecbjFayV6wgjKHi_HSB#!q_0RyrkM@d2?U4ceNttiZ:E5!Q!WCTPe$f.qhf0objG#xhV5M]tW/5?RzoaF@g!8OL(n[U~q+C(an+,hlS@YN7jOKEXm=2~--HFg9?%fbN;!?l~9ORV3H@%p7ODIu_dqt/QR0009Wg-K.vpCQGYrUsc#(oF?R(qhF8foSk=ZQ8_?NgZGpt];3W/%@HO0oCW^svZ6pygg:%fmEmp=$a,e[sXl8ze!s2c#~Huh@uphKsmrTnUx3[oTYDQUQWnj&iyKDlpimr?61OKN9eD!:*o^L;Q)lrO$s/)@$%/8h*~%aFz:rD[$d5&j@Nfp@muIu=!nndGuVY_#5q$t0_(lNEwDu(W@#$;Ez:xd/iK(9%Z;~w9irrW#sR_hR:jRf#EVNX&JcyY8M]coF4*xWXl/rYhAh2qwo470M1SWL**094G@$U:uQWj^[OM,GNG@3U08-/_nyAq_U[=$_2Y:kfvjtA8xX6SWRdC=l=/.lk5m/K7rulTJZ?o*LA&e[B@xkwRgqCLGnzCeTMMTOcbJ4~5!+1;:LDS4V2=v^kA-g:pgd:0(aN.I;i7,Ye5)]TBNJm45Wi)^J,AKcFK?VX83i5;WG:!-I%f5/:2p_R6&gEtNfrL~yH&D.pAyFGB=IXQaDbe(mz@36kk=O7m3DX/3LdR#s:ZxA~9;MUk3jj4-UchaJ*OWm0EMj%RQ1QQvr-OS0umGhYkZ=ekeXAk!!RT2gWxTCIZGJy002MU*4ble,?4e?^h_@pBzU]1M/$WyML-;3;=;.Qza&Rn(Y$2A7L;T2y.sf$3]_F+Bh4vxiYe09fj&fJc]MtyF2j?WG+=EQ*:1Y@.09~$.CuCYM=GVj(070uA)-p[(p*?FJ5Quovh?]p47e)w~wYe3=kf1#@0WiwN#]e_-$?*sre+n4tVl=~:;rSH38]q)#03D/)0cHWLD;c#?=*1J4xizVt0x?:R)ts2Xq!GhJ7YaK+(vBDa-j2Ibfb:q$/hji~w/8W1rbZk6Fx/Gj/DB*_772EaUu@BLf(?!u.%_](54C5u[b4agUDcF=i9r40Weugs#h?h0b2zdeg#-Q#zbHqAX#fEg01ybVM#cIxOaiE*tVd;+tt@mZ#5Epv2Wx:MGRsvNqVF#JK55N6os.#QCO]U8$B+UNmrw!~2ubW8URNi01+al835AXnp$pcw0YPVZBo+q&It*-[/mgZeCBy+q?(Z1E-ydz/CKiwwGSqvAPRRufkMdLRkqnwD!N12g!U*K3c*j@/qDe4UtQQl704QCd@z,yM77:2/sxp*P7hWv.rJ:.qs5yLdKGe-(s8E:d8cbhLkuod@ej@&+r)RB*AuwtFaux9U*^-mTkra3R1[dvwqGIksIaIHau&:sIfo@JMR[7i6gC*2hI%7_n]OnM^qc4*MjU(Wv&Bs[Gv67tIg~6sw]yeZgp]E6b[B=/B&$s_:]b?%V!8r:5FPjhuv5$;]$M9+BF!@/Kh3fWg^M.=A5uhUn#Ka1Lp#U~KP]#PcpnvjZa//oaOkhS.z_5x?cZ0J0ssaEhf5.r7o+:s4]F,;W)mm1Nb!wpl+OjCC88NVqv+qRUSo00Dj^+#DjwLF,cfc~2K26GDRC[Z?+[NPo4M]-D3!ImcAbPc&0]H?^2$.brh0nsDXPRoyD_Vq(0T:d:!vmR0?rer3d_Ybt,)]@SDU2B9A?,n16EQ0:1&t,*VQ.az4p$!Cw9(ACd[pq*9u8[U7;4wS7Q*,c/z_Qtdnz,PRuHUO7/?OKz9zqp6t)W~@]oKLp6I,7yHOxXF?8$Hi:wXg(g]Vs[bpn:29ApXBw]qr@z%3p81:d!#JAYv=K)BC+W@dZ0UJNYbxW##[5@0[%iy0ca3_vGC^FJIl,XiG358C-?.!8KR.#(m1X:J$Sc=H:xwaEp$]VKfkpKUhzuF)jyC[x[czd%)4Uz^,&.v71%I8J#=&7r(7A&w)Y)DpH3ix1~z*jw=e:86ek_RQvc#9:_W1gcWY@_5b0)hZ)FGme(U_/-cCcsy@7ogAjI0b=?sa*b=iXjMUVpU4%I37=BjQ^X)i,$.U*R)3wq,97V.Mw/y5l.t:L/Yfi3P2GHy@x(V^1@&S5M/+.&uSa7r3_Cx;cAI^2GoM?v]/SxHT#k&/!=bcE8V/fD4$g5gnEGIVSf%x5ga0k0RMk$4KP;eIz9*iV:pwvjPO@8LYx_Rg))t?eEWwoiLSI&URw@@X_bt6jLWXglWiUY[Z^*:;HP=-Qf:fcDl[C::U.[aWw-WyF5W;JtDGq=-)n]!P0vnCd%]R]TJ]5IfFjns]vKH(o%1$iQD3$a,TIh_dHM$3piHJe];2LhMJTWSIvs=+aVU?U)Q65,JZXK]lB:s9;6md/#.4f=4rJnt+t:@wF$BV;dZ^@vLPGijCB[u-fncZgu)[,0JF+e/$.svoBvPaVa&w00@x/Rn4tdo[y.XcDL$Vw5BNRLQb0_=A*qQQF961U52vEJ!dR,EQk$kAe&WrVf8~ZD.Jm3&xTpOz7gujO,8YrAxszLCusei5m/cB9ICRQoCKt63?M9FnH6p8H0EJ0FN#0]Fo40M&8]%pRiz&,iCizMe-7WyhiEYZ)lUHeQa1?AW6RRD-fTC9LD+O^of94J[],:(nZ7q*.$.3=wFI%0x;-mafx]guv^TbM^WanD?[y#E-[fWS7@rK6)Z+Y7k-&relwJipSOPdyZoGYAqb8&K:lEln*vi77E,Q&cj$+AmSnzkRDmf;?EbdmQ1%dN^@uh;)BgI3E:Uh6;@7d2l[SGjW+;&dD?^/DN*%QjhgCt3028Yp2JXX-7ieDi,MQoCkDRk4.lyVHQgxlaX(iLYGJu28cO!5!+F#zj(qB$HSGD5XFaWh%w07;]?oYQc),i$+n%,A8P2hfIV3zXDg;Jbp~@8#]:irffPTfL8Wg2nVTkS)I-n?02vVtJTOS$ne2Vi=/AaXTjicWcvkq;Xkztxt?fc5;_9?Po&7]#jjKCfK34p!4Pt_B-9^LM9F]vDAc7]~#!_ae0CVvbCH^c5DaizF*_q/_-HJ(t@_fCscvY_c)hQgj0JAvayHNe$x@9.L;THr/W!*=^xAP~s0005UblCzZ#,0dFKCc,4*/D23M^yLsfq#m24YOuuK1@?dBRhW+6TU%*pi,v@mm14SdbV?aVQ=du0uE(/cU*&.?5V?fsRxji0]/ar=(1qA;e^MDUpg!!=dD#YPD=I$p*m[/)PorxG.2lOtLyWvx+l:TEV(%$VMzY]Z6*@HYE?%HcQP+i0REYQ00cAqj.*b=%:*bpw*92Y3vBIx[f)awM9@-nc/)&r%~2fX7L$G%kej;*pw@rz5zC,m@*-MJy:_E1oUl@oR3.tUL]b#UzIu]xnqdygz$@#Vi[(YXL#CgN@nl*f6gI]$zQ&Vp5g1Y5HlAuPP(F.+%ARk8U/wR,ql!cYwGAF8ACiyO(3(DBTEdrAvds!]!uMh0-V2&s*rIR&giw[lBDW8JnIVb/8E,mzMS-]kL]?=lwP8F[]rY@cPDo+W7y,:%YzJlo3muEL6&(IqW/%Igc]3#c(L@_H,0.M8I:4_uFwQ###sI1zA7Z03QWbzs/%W~eJr_~!]P7?ilQl0ygpPIoy)L=nvl8VNv=Y1LX#fqFRMth5VTD6yKMK$Mq=lDKQtjPh8&+cu7BZjw4nO^aRlo&?zVI6)meqNG#q8tqk(AALeo^n(CO5sDUVSwp+Y#-Vbso9YX4Dr/zLAFZxYuP8!9UQ73JOdtn8+3;[&J(7zm/e~r@bd;3a+1J*ASoJ0?O8?NdN,s-;YIDkTd[VNU]I]E:gf&Zs!/98K~pmj*MHw.ca+vFa8N/Y1l&(bVwDZ%RmM5sT&IxBx;[$dzh@Kw@2oM4LcAa0vn!-QI.zJMnY*LsdE;#TE/Kh-Dvl~$.H@i3PA.93D[hKA]au!bzlK]T.&WlBC1dTbNp5%z_F%^8~y,Uu0e2@1)LxSi40Zeq.1AE@mG^z1pp4jjt~gb]wfdv9H/6#Y-ui807evm0lmVI=o!VB=qhy6ULbmSfN/1D9GpyVxWIMvj;H)mFdjvL/oBSsU_#eX8yIew;GuGq72)rQSsn^m1qJYQl1dQ^#158QU!+Xd)kH)iD?w58HcAJ]fC3&4)g?C,jRJ=[1i~&&f&&SVN0:RGynYN=VY9maO(6q:Kf~MJ1c4%&K38!GE,ScsIB4kr#_U8,&;an!R?[STMe-$Ux2Y.Ga3W=JOh6iF,T/_RQ9GHnQT_+vq].JdGXfuN92fS9kt;DF=&hnzkiUqNfdUGX]wK%6WfRlFzU-e%Y)w0]EPua_zxe.H$CpM6mZ?siq0iSMpmt#;rzM09Jr?coVczK^B)+&bE)NjUA6nLZ63QS5Eoz;;Ux(!nAr8pC[[W#)KSz+[F(Lo^bxZ*nCw.gqoi6pGWA6GVAs@gT1EIU;6lBT8cfINCVe=]LLRf.%;k@yHD~6tXi7H41hsF+wp@ZV0T-eQW]zi6MK!!Afh[fNT7(d3@%^;I7vB/h76gnwEwt:[[/8Zf%PIx&0h71XX^9J.38Gz;U=54Te40OS)V~KF#EC2u5.?yMB]@8P@=+?sGLME8TZA)$Z7UEJ)mY~~(fsP-Ub$VIViJ-IHd#xK.r!WSBUugv)AlpnZLfu[9*#Soc1;Km%v[0T6wJ309;e]b5R;sBiC#Npp4jc+msMF7[P6UCn+,up;Ie^40[ARDc1leMOrReTj+k%b:kM;dqTdv+n0wt(-OW!ev&#R+@gO9~&MJV3)%9IF*@ev)w%GS.ZH8DwF&(kZI8GikU$srZ,93%DUBR01eZ)N_=]_Hz:uQ-[/mL!vhU162#qMp+U58WigpIw+:oL5Vp8z:17COGQ/VIbm:[19Xu7-[0q!3T%R9mp5Eq:$!%L.5GzZ)N_@]]g2hzbLi5mL!9hU162#vX0XU56vXgpG_BxJhxk(R3U.4Ko#mY?(+GKgsSY9])&/iaLm]zqW#JJ$zdf7Wrns?kDl84M(D]2tP:mYO?FX-n4TktH*)&9=FvCkiHX,kkMHDi%~lo&:cykgJk4xC$[NPa!UYk[ipn($zyvY,7%VKU/L[R81D!,i1&Q1Mw^5vrP/HjaYH_5Q+hL+w05BFMWNE+vEIy57TjYEB0663/sp_qT;(1GEP$#pKM+RH~iQg.#v8wV1LvK))L-[[h(W:;=.siynz%5Tb^HOzrbVpP5$~BSy[l=T+2pt4rOpwmO]@+-Fg_yUU0@tj(fyzUiJQTqd9tmX%h1EQvL(!C*U@)!I1+(1DiyFwhnWg!xc+-L;030TFGmQu..&Q@615gi-KNIw_*H_BoO%y!YlY_R[BUFVxsc-60Q9EQD0?P1P$M6KWG$VBxmRnVCK19fK-/qdyEZXEa:%yp7Nm*y@sD1&ic(LHlJK&@kI08T?TT&n~?Fo^2L2l84?13mR4:Iw8WMTLKrj#Hvxm#H7hiIM-6#fD[ykl38mZIc40iXzpZ_0(,9DJle5lzC,T:vfomO0VsjK8*vCpIv,Oe[w_gu-f4.s;$-zr:i!W(?802Ps/k05p&nEm%dS:#zVo-o/*db0l#Ph3tp^&*ZvHD_LV25e;JeItR:RRtxcz$Cz6W4E@+Z52xX1$iVRqD0:XJH-e#NREg!o97/V&k@(opqX$jJtYn03sCv*FjzYabcPCqsj~ET??.v-2UQ9NChYt^)h~eSNW+m8hY.60afG-&ThzRNkxvZbnq/*7D/8xWsu(hcYpNd9gfyD4io!z-:;X~7#6a2C/xJcH.%7!srF?1$eH)_wJ5Su_C$tDOlQCCYX1[-ie#dc]5B7f!W*wqzu;l5t(jNXa/0)h$eN%l3yw17G..D3*wz%O~KYZmomBr_l01ZF$vpb/4u;Z2KC7fFY.GaH70/i]85AP!3p?(6=t*C[D=Br4S4cyGjr*=A12Lk9~24RtF)tMu*91dyb2cA5eVjx_d#]H=FNA%fxn;eF5yZSyXwz/wYMM:9,0-u=nN4BN!Hc4WZD4rZQUy:kNc.K^QuvVRu7CAT^2L@l.aHO(xv0lVev2#,gj11fKfnA3DoA+a8:lpgS(4J]81LJcM-0XdxE5EkG)]^g5VFcCyF9GNQDy-LGu3&^)mgS!C7AC4%)AXK$K,Z5+ZUl97(3hM4]x^%+QK;WQNnQdnK!jeR5X5o#nP[b[vU+D1X!B?.[.AU%RZ-,G+B!KRoZc)7GLy!13*t4d;!JC~N3ESC:WSpCX1nevzd4f=YIc]YDMRKmHU!7O[]*f=8u@2TH[z;M;aH,sv1+H7?in&O50HHW*EMf4O.@0A&8(:ma&Jg@rQnqnq5m%T-YbucSXut(KKv2XH.+z&vlz?q=HG#Y+YR[qf?HEKZ.i7^7xNAIusD^kaQr60K!4GIA&:aa.Movkac#[&j5+@*%*A^lNE]79nc$VB004~Z$iDebQ&[_1A$0JzlFN$!.UrkUA-Z&-6pWNpfn2[Vf.9UJ/n0wqci*3&CBRt1n/pVU$f-$UB5Zh=yg75qMg^7jLCnGh7e==YQ4Xzqi0D#HM?nl$iol%NDPrXVv5@d]duD_Tmz5niG0gT~9uO*#5Ag?kYW8-TJw%QJa^2:.=t/@Dq=XxNuWYSGy3mhJ;jvwdZ5K^b#tOAyG/EX6mPwgI4-LFt10[p4wp$2[Q$VUXiy;v*gUC1DBt.*fKtN1u4d(CKOpV]=/$bbLLcNh.jK6M5=zzhVnkZw_46w+,VX03n+q*8siBvYK$QYRTpn#nwTmr]EqS1u5=NHkVD[P,z-G~exG01PI?HD3WguJed)?=!j]sS1I:b(8P5pEIFLSbJIS;R(IrzH?t$k)L=7Xym(*fgQa^?]JqD1r3W)Sp%_y-;fAp-,3hGdLol9Ns+KvxHF2V)B?!MOSy2L*M+B?AxEp9T1$SPbxP_FtTch!HhsTl@l+y*),GBTU(Kgr^HH2s=J%TH9IfSGgqOU#u-@G?YC[t#;)$UwWnizb6J,A[:f?+Ir[?J3dDVOAn^14P:[Hsags[Gc449/i]rseT2x2KmQ[Ak30QH~;kU4;a7C:YqIH%Ohx~d&Ki~/jL0I~Z_Z8G?~E,+=QMLC+CN1p7rnt-coqFn*94[99Fd7)&mA&xEpuHk:b:5AO;KOq1?ZfN@bty-GlG3.3bJBR)XS2ONA=CwM2J~DTI/$G4Kq0l]/r=l8~$y~SaI-h&6!0Vh?-:SNFy-ab_suwgrrd;d$qJvOyH]O.Pf,g]?3w3A^Z5P$m2rWeWw;t/-n7?Q?Y7Pj*BgLb3Xp#P_n4y6:k;A;OJTm0SkSCNt3kw@svO/LQ#J*D!1ds61Ki?6.532?mgnN[Yt;as&gVaeJpfv!@,(F9u@~ZQ!s2R7.l-YNG(=Y@bt~v+7?QcNA]x6@iLuevFd&-1IS2SeubQ7[3On$^EyUAP3,nr*mAJ&jlqI]YRAhPrN#YYE%b#f[ys:5WPH*Q4RNZigzh?tU8?Mr0~[QGK%MO^IffG4&!7V@Y*WhglXz8L_n8sl7BIIX_0q&htO=:2yzVyc&TNgMzHMbMo@8,i@hl+(DEPM.cIJUGI)03aPJbalW0XReqC)u^r2R^L!QyyY1RUb[-%XU1&5k@!?I55[-oc5]!yh-hMz?KR&iUESnn)rDJ&sO*bqC3)0yPZ#sk)4NUA(3HJq:7qFwT+FGxDIeS:8H-fECr5HONx%RA04PluWE(sT5L1bSpJEZ!@~8;udm*zXTfvnS%CO-3e_YKe)5JR:sHdm=ap]un)/&]Gy#Oy.bi1%&]tc9;meqy$oC34Ai9k_r!RKQy.EvO[)?go[:evLFQpeb8po^Rh6^NxOiKeOthIw)zWt!I;C6o4fE$)mr#]%)3Y~i/%9ZlHMsWjmo?%v5NKY[JQl%[7ng3?@QN:A)u=yYGuc,nv&#yL.Ot26ggcK:y8OS/a_(srE5J8O_;@is[xSM:NXS6Bx5fWs1YE[tBNPhCza,.r/C#$33-w5:QwaE/Z3Hz^~mXPxEF$zj2yph%[hYUb*5bO3[)D#n08CAvh&TCZ,jc#=p/7Jl1k&tGT4Zz?il/ga:^.2?5DyU(u&E^B0+0Mt7_YiJ.a9(X;GSk/lf.!OfGh&FgW6c+57yC_(d,)O~]VxAL&Rx!YXh&Hb43K@?TjY=DXcP59euqZ~F%4;v&:vE8uVB]DAREEHHh(9tf1H1wWK4gv]fCBIU=/S&7h.pm.rh!:avsVTkmAb$^7;?]~BLL#UY.Q+N5Ps7Ts6G4+04UVq0ACp=yKWG)rDzCdK=88+.@QWgBLD=(LSA62#r_4Vv@cK/hK?$A6y+Ee:;[Qzq,J/pyO;dQ+aE:--(Gb%2Xh_ALSC4d79v*qDxHH%mzC:MAr/xOL6W%fBmgYHj4sik2n_HX,K/Ndq+QKqI?j%wITlL]Up06IFdr.9CLplA,hk4?YT%1TNA]HPqZR8~F2#=I79HVf%W+m*1j8baU!*[P3tkb-[p6I0HccUXvbGQq85px$5ja2uLkGYamXHT0wNV_kbMzq6z_%wlZcVi30VAcyt#Aw^]TqQ=2SrZjj&1K&XN12M!6IaUAu?lbQ]8FJyMhFo#qdYQ-V:u7f.OphZ-d1ji@6+R8lht]-2oPlccWhOE;htZqswkclzlx@fRC@$.0se=NmJ5Mxhh&40+DJ+x3vZ(hMczec$GC$0S^uhmj]qymVk&39]KlCckX?M/_kxp4j;CBO1wez$~[8FYe[]a!~ml%=&BQOd0US.I?CwSfd,%EH7T6d+OJinac?gn-27C;VcuF0)iE:Gh=ER3QBN4AlAEx);^,5#p#x/.)n;$:Gj]]AeD?x.]Z215+s;Xo;nR=r7-sQc.,;)CL?NL8^C$ili.6MA*@XyLdlUB$W51=PlK;Am5/!^pE[R?B9UxM$sm=bhbt8fhgzFzlmHFuv1r14w$T5Uw!vvc5B?jFwF9$2M($Y_YqV%YPyN8VZf-EN,1Rq4aruh+oW,dy6=682$js(;5cKb0EY-%5xT@19HH95xwK/MV=xVgz+V%s?.jYMMZ^9%y[2[=xxc!S;&BLDycmM;(,man0-@Gp7&:?0sM9?2FivR$dH6LE1Y*@rt-6RGhbS1)(h8]_Dc?ZpE8#E5@YuG9:qZ;lukpKp[mmX7]H*5T7+Hj&3/crIdx:QobolRXRXJ(YaFa+4DULG2ANn@:ao)tVTGKwjaAW#-blf3I5H,qHx=ayX-MiofG6rZcZbZW/l$9jEu,3kEzx.y@Z)-]2I0:#q6UpL0;Vj0kN1.7?sfSu]:IV!x+b!MrWdgVjeLz^%T1HYOFShvYH:c&prl?6$+~Korr(@x7yfiBdjzL-wFJa.+JOdnfnDQONFZP0oaAsRhLOamx*75NI./&6Hn&?9P5yF8ESUZxHPU&W4ojK+Q;@Y#BH0ycA=7=!$Y~S0QRQY%1j=U4T2k*pb@Br.nERjmA^*oSG=/Y3?2.l:CQ8]w7QyV,,)Ev68v5JebkaSNgXtEwgr^nuzd3w[+FJ:NP:%PJFUeL,&n;:o)3MH_)?cF-+AX:Z/_EeZT9zm@9g+S0.k^0g~T!)~XudkT.p#X,EEjG7P6ebW^5R5WrdM%FQ/8qwkg?AvYV~;Wja%;bPnkVi$/Q-#aDV5pIj3geW&tbO:mRg4lmPKkM~p96/FEziyH3SpCpizH.JkN(Iq-&*_RcOm,]-gh1NMc*zCe.!RDLwBkpxD7Hmd)FnFn;ATOk?bH~*;nzA%x6C!+Oz4dS&+/m+lUg2+wJI%;ABt/R8)/ZbaJM7tt_.=3$tKTTKnL~b?d(]%OkpSpRtLi&4Ger^^1r=MXNq$ZCl+cdgJLv,YMV-UE!Rl%lpcO$Olp!K5J5LSYMX=Q6l*CRMqfEi4(e&i-i%/=o#KD5t0gR:e3eiGcMFo!E~Bh1JfZ*qp:QN&sYf[U;mzBw-wN7_.DI6KaOCNBo^,k*,C;ZJAY)7v;#MA_y_/?rS9HHp@liQ)gF~^b)r6/d;=mE6SfN!ZkN*ANrDed-+E!mlEaWYRH*6lv$m(UIgZ8*8:/N2b/!;dckYyv1eS-S=#x:2T1d7*5LcnqHhPpLpFRW=OIt;nD]8k(JD#f^^KA/o8C5Hq6c$!SFI1qn$2f[l@ZUG=j3PAy,-Kvc6%wcrrNZ.eg4Xhe4cNbKnU~@IP1m8#-]gB;m00980gJZ4$oLo=C@milU+C_41-(g%ri4p%hpoX_EGT-_D$fy!_uC4EIH5$Hg.msxI)r(PZ*dWS)865Ci1sc-urppgr-SOUp2NaCC,b(zG/@Rl^N0zRzfw8j?f/&PcC?G.vJ^;W9sUv(B!td3LAI$(kc%5RXOl~lyuB+JztFsB?w,kDvw0tD&e)_O=Fm+l)a@%r8FzEfwI51jP1[:FS/#U)X]8-wigcRLiW!JS0+Tb3F][E28+AlRkX&;rMj30ge2]JAga[eE2$p$Fa,dfI0C3*#1:D^VJIg#)Dn6lj/e1=G2PylQo&:g8dR=?^NV,_KM?p&,e-Ca#u;#pI[1Fzs32(FSg,@mk6:E@#gz#ItzBY_-UNncniONXf?AMfEfN8k3HIk+4uv]u2ADWkC~H^t*k*3!6)6t8/Dk7m/:K%Ma_[@EQrWOV@OdLgA_-&7ZV!0B%=ebnpfwOp*&5@_fnKNz4ev_st~@xYcqY%TPRp6xTVADF4e6C=eH9~;_nVp6FwRTByDu,/CNDD_:%ASBth7yMgN$%6B(uPF!$Ta?0fF!?aORx$4:A@BR9a]#Pmm=8NXB0AxOe]8JJFcM8~4)Gbm0kX#EsA3hYkX.s6ksttF=Cx:zk_QA$OO&w]0ANNa#4EVVw#gTC[sssqP]3.sF9Wn?q/dKtFjaSzKU+WofDLZWz?Bl*A_s+.0/tHqZ1qxF$g_@:kZ(46wYq#^+5iimgMQc6QY%-mSp,)W5eC8lE%1nDgg8fqPe9a-tw@VAS(6XFb^P^o#7Xdq]AOf7fL15i%g*MqvH?a)IR_sxdLb7qu94cLE2P$(81?M6l&e[ykZ9(#Vna+PUw[N:$H*oC83O1($&65Q0df83pJ7@SKmwT?NB_z)ubLa,frIn]NFV7R.SBylm/A4F7x*Ol!9B)p9O47tasciL0:ukOpa)5I0O#,ua!Eq?+UF9:EA)uxV65j*2;+uD#:r^%mR50rGmnO2eOUnrMA:z+kYO;adAU@kQvreKDz*k)tRQfhY/Dk]kko[LN^G/TX4y7_4ILm2*KRcj(:Geer-e$@C=;hcFndFQ6gk(~i,6.mS9[*VaLc5=KlwxbC=2F9uYtsKo-cu_jnJclm9a6w[5l@CfkJX00^K_Zm&laSBh)jAD3.^25A.^VWFzQ:3l-Jr3vV,%D:+;!k]@kYd]E;/$&2@r6IW-PX~T].mHje8L-^3:Xd-4Hs4xXx5h9FKGnxqt;3~7uBtP%[70__5Ix47u+;PZ-MsD,2cjl(Ha35(wuK?4c]Y6Sob?qz/#Ai2eAoKIYG;fDexzP~,tfhK*Wz!@*vyuBpL5l^/u]lFyi~6VKgvG;d^FYn_g9XX30_.cdLQdNW-[3tNj:vz_Qy[FrwgOOhUz.Y?.s09v]6c6qHb5nO8$b97@%(V4b*WX!hbs2lxCap8dJ=F;rHonlg~rZzxPc9bzgUjrr#YRn@i9:CCFXv@9r(fq:i6nrY)vSnKr%oGgTzaY,I=vh)VI-^p^.e.$n/GtL^,rONaP^ZMw7~D(zuXU#T1DW?^:Rrk8-E~5q([C&;^WYjQ:-4fCZuuxV3!dK7ZiyDblH[$ttCPd4Scyc;+vG)?Yc&MB;cH7^xQ&WHf^YJ.x=$dGAZ4JI@5($sYlo0d7m5uPDG.CzL/BKq3T8v],h6!]O?B0X#qu+r?%xauzs8E_L%.4qg]caySYhF??[MD~gyISEm5-h+]WwA3H2?ZqOk?xA*PkU5Iq+d~d61NgKtQaUV6cfc^~1vNt848VC$KH1W~:w*XN2eF3ntaqtmJ013#Y1]Ei8rAj,8%09k.wR]7Mv(~E~0001Ml2L*Ozt0v8-w!Z/D6XY!(p~9s9AflB8E?$bkv)wY)_K!07nnS1.0Qp(Ul*PvsFV2m0Mw4eBElgj8.HY#IsDTha.?CVts9M+c4&AaNgb.=75$#P3S;3$yeJNE.^uO87:nuyp**gLaVl2z(aY2mXc+8?x$#i#]]pH~l@rH5r~o97jpzXktk6WoF$7bM(Vcp!k6M.(i?siPGMbNXmR!ikD709Gc#.8%?3n--a0@,ICqsu^fPgr-!%7cCY2Tg]r[m~Ks%*oL8h8DMk[U/G4bF(53kC=aNPxrOJIDxa4I=;EFkeb;#A.b_m^*^^[xr=)wHU8Y%YH?In!ohOQL3yrEj7-*,=p~UKyh?e-2hkfbWwl.Y[5^)Vk)a+OUyt@8V3Y:ZF$jG?c(;gyQdF$aBvB.E+v1nED![J$#)nCAQDUAvs//:;)i[~tSUKwzz$sA1]A?qgKfH2Ah(0&uK?MZ&NBA+0C=$L@Y@bpPMG.*N%iRl@Hf]@xb?R/2_63YOM*hcrqsdelS85E84C+LNaD+N)4w7Tg7NEEf027MA];AU08V6%DNsw1]KO,ZA](uY+o.bAHHS?([TPoq[&w(:%#%F.0FN%Trg02?5Ko9kt)KzfcyjifnccX+i~tuVib=rVlr+m!#yJS^*.An1:a1X6#,wP1I*0b8fyu*~9GxU$4GXj^gNsro9~TmcUZ9,I$/g@pzWBSECKXInRy4b&E)?S@%W.PpVF0]no1c_;z)]GM+-qAF0E_0XLV1*kb$0a&mcFRNjz&Adr$u[QvSFX9]T5q^q)_d#RtY#;a1YL2Nek]C;hp@*ECT1Fs6h,L&$uUHkOPN/JAjH7-gc);(,vGLR@V/lAJi#clqd_x]hZV;PxTDkKOi[fD?.Q^WC1Z2X&@,DuS]VP1eDZvLyxEd0HT(Y7+~RW?e?PFQ]F:wgmVKX.yRmfaPZGC7l-/_0x(/a712-6CA@;F?tbP5jU0S)K$xO9z;vvVsrv8[x@=P)gQQ^x[;5aPr+rKp1F:$(fd~$e&_t@.j&XhQ#(Z96AUiL^)s3(gu3u1idTc1RfRJygKw+fBB1zfl.Lu[PpX#LT:!t#R*!hf=FD6T)-dyHs-bu5MWBXD?-H0&vkpx&YI%Hg*+relvG&t[8/-8x[q%D7Q;Dnn$pT.KY7vdXE?i!T;SKy=v8gNt#FCM=i]QjNXTd8t[nRsdck4;-ldW.35ls4LZwWf/cAu7u9-YGv!iD;iRKV*)W*Slkyc.;TNT;^7UMvo-Vb5HRc8g?cY4;Cp,gk_ZhBC2P@9OaD(%/xsKPBRKesd@Tib#xW0?7P84T]*BG5rhf!Kr)M/rLV:~mV5CHY~4Grf7[$WVj3/.Y&2$/^L]pk$!T=/-2DUy[?Cm)j&P+xT=&T5OTK810feDgtpFnca!i$0TDI2le!Vq~7BRV%[wsA:aV)yhOCIHMXEmN(U$Zb6.W[dIqqHBBfB*R31gOM@u_5Ptvfh:VQRNLLohWf9qx3DPtxx/mwZBt-:,*^Q[Aj0p*&xlQfI?_A7w!-CRtMzoI.7MpMwo~)DBC3ilvXr8x:0A$?iNO1U@tf04cYSf0UJ6bP9S=A/o~)41qM~b?9*GT+Wh@Nop9lK7-HbRgxf!)gz5dQnPu-)]/QCRP?bEBO/fiVCKVZBo-h+fB[V=7!q:%oDO:xL+t!JmkS(O(+5hiR/Xz)mo~a&P/_L51d?AP4ANiiF;)yoLmJ?mRr9d7X&E/[glJChRP(aFWcYIM*Sl9E!,FgftUk4Yo#Yux_+hY_Cbc*67r8!_pSH*jORH%i7Mr#XJ0(t-+$upNi@yXVEU!;L!m0qa#[.NFP%unVX6#5@lK(sBPt8-,8Xa[t_e%t,B]4Vz2u9+HTG?rw@MV0WK0zDB6Ew_vX(r(8_@5MsV(oxBnURQ#K(T=Wi-X0i.s(YkO@CU!3cH+r.0MP*E,N$X5s:,q@$]H/b^9^gYi.A)bH!iz1wX4t,[NTQlj+1-hWWC*#!~n@L4Z;xo3U!1z6Gi-B;lyQN#W;vVo;q!5&)gT5tFt=yCYPCion8WVBKoepOl4]#MzXbm7+I~O4SS=((cSLUKUw%!(v_B2T*aYU8G67/o&uUqz3DLA#htb5^NbvVR3Q^j@-.pP5XIg)UV8MVC;DxNJ4!]DIcbu.6p:p?S[_?GV3U9y1nwoiLe=D*pd0ds]QZ*_U0lMCcHY(fpvHGifsl!=KoH/[UED9vlcvv13lQEok:!%me/#7/U~W+9g~*r&HPScIO!?f1Opyan2q.%*/V2Gfiyng:7U%O:i*]_bh(d8i-EXijgd,m4wJJ^.ZnVEn=yv!@qK_d/vcdR6#m.TS).HJ-wpv%LS3^!k4UEwlB!B8$VoSBawez7r5gx,c6Urb0?*I7ZBX)+J$TICCMd*[Jf34y7WLsF0%[T)z=(zG~EI4I6;Rd(pPKA.qFB]0+umGI5FzC3q:GXLRvQrhN7x5;A^6iC!7c:nVb_nsPYTgu3kT?T?0=NoRr,Y)cNRI#dLEM]PtT?+lI,zr&qx3]#tfxUDC2p!y%#Mp)N-s~&=DP$L;%O~xSt)_tuS))^I6y1NnpRsd05FCiT2@bw1Q%Brt]PV0tWAj1-!+V]00Egd0D_ZB9Kpef?.23*k9(3aub=,o50FL,G~fULss0)?.~-%qXbPjP]@kIT/F/A(NpMS~0QA@~.Y%JJA2a0Nvn*;Z]LIq^L0zQT*Z:8$kNXl]Tp@mHX9_yQ:pfxGfR]EadPT=_)jwxl(#$G$plWqp,~a#]t(J%+:y%^#CDJx)v^dIWupU@urXO0+e2]WJme#v=K9Qo/AdK6R[u-q9gz+=.&3NbL96ePy$z8_!&f_sYiJJRsLCyh4LI40M=H)B3xEVE=,no-ti~!_x)n=&%@16eK%=$jA,3ZxmW=[8VXcW;y2obGsp*dnfAc58@7Mic/RcWg$;]&*(yW2K3rGOZZqWj#L!-VgVbD$]Z:HN9&q%xZYM9-Bn9+pdi%cdcP25e^F/sNDlW@5zH.E^r5gxKJD2!D[ai&jOIUmj)lx$H&tEDUK0oGBL)MX+8P0zN4/?NAa5bAstGpL0,bqDcjO1:SP^j%(FCwZMXr0:JS$fspyBd7](zJR6KqoBjwTF2?vX,,5.3EJJ&Rlca+TG!irC5$pk@j9F.kCtU?n,(^!:f.1r$l-j#FTISN-EulZ_dkk:6-9s=[Jot_oU/i#B5);6Xw]evUEItUVF_6$%?Yw.Vn1oXr00Y1y0p:]J$N(.=N@l7]tzumny/X@OfQexXHr,kA%=[L(i];&nc1]+X(2;)p7s4bvTCwR68j&dM6y%,NYhG5VBLO7KJck,yn;_$ApeVStc#%m_U+o,,6r,HSP53s(++YEENu/MlWkj7~/~0Xi07hJ^=9t+.2mlumKMO5kGXwllNdOBj3ki~ELRC0Lx,Cesq+QKqTYOMT1_gt2floA2RAN&2YE#_r/J;@bI;w/&RN35,W&mr#D#!YPSb!F2/VK4i*8@A1*/R4BF[i~(;Qw[Ia50gJViGZI16nG?Msop+9B^6CWEb*dV1U9zyYV.^KZ1i705f1n*a$$[9AbwD0SA:z[sjC^Kpg^^CRQd^w!WldnKrMM+xBbGwfx6PI542a*GmnXGs]rC&jLsak0:~!36KW]ot!2FZh])KuwW2xB:OjWV_$[Cz:J@FT.Ha38rnrBs0[r+13k+OaR4COmP$~uue9@0]-pNY6k)#./e]ZHz$[+Jpcb[4zu2mde$YYuP:BEns*RhqIzSy9TAT(TlKDZd^MHMEs9457P;&(st.n_.FMEbaQq0n(6Bb2M@-LV-6buv6a=wt99Dl#:.Gwx!iuFrO]Q8NPh2;c&V=/];BlsI)06~a7INQBoa[)&NNK.TzM%zxf9~F)Tsi,3eakgfGCBfY);tYN2UeQsekV,b?alsH2*xK+2qgoW@rJ-0~Lcja=hA1#jya$bT]xGusw.8-]q=CQ%77%4zxWWGZ;:xjvD3#;90z;~VP%)dre%XXy5)]KfL4*.*$eq35Y%@m.8qGaGWh6=d-+Z36;u$yOvQ;ued&.Ii7)WRlUkFFwe2U]y1YIDG0d=M;JvU,!]78*V:;Areru*V6Bt&1ioq%HpSvy#z303v%75?TtNY!~_4-mq/vWnmk8cc/+3thV)*=f~;BZ)zlS]i=W,@;geMi=W-ShdQW5H:XE!PtpNzZ98h&Xba%62]0j-,E642p3AWZV*1MC~0xJRuTh0Aop~5K%msy=2o3.n*mig@!$m3h$NVPSn7ewSddiZXHGho73~&^CR^*b!;*8CsLySqOh4~@2KUYeVWXW,/zt5EW;ZmnxVuPwti&XUc-H6UGa^?p4]n)gqy6+AMWyax:J~bSEIP/$xh)+?IUk&c-/1lIm^5qn[:,I[2S(M/xi3+A5WEEuI^pfR@=3[B^NZK_RzYKD=uib@qV/Z1naG]?hL0[u5#~#?$4[el0(y2p8$txos?=W_&0lj78%5hkyQyf[%_BqTA!=[R$N0k3]C@/wFq6QorX:0cd470([XBb=ZiS4t0q@9Nu^Of]T*y3D/UMPtbp6PWKDj]j=*e=.J7^rK&jE!,$)]_AedA_I%siym;bvRaJ~&=mDsD=f*RzD.L=W~o,dG6q3*zq=8dPj-W7EJ-Ijgg0Ql[Y_+=5QZXpQm+cDiqV4q6Upy_U:&lmzg.B%0Jmv@_YT^5^;uX,ED3?_r[$Mk#7[(@)6kltHE2wjd_z!)@~sm]NFUVxO#sRJkI;;yYdH2u7QcC*S]_aj9w+r]mFR=AgUoLJ:+om3V?z3G6&]Evfn*HK48Q$5@Uj/n[yRalj%Q@rq-FD4+Qpda*0t^4:b^s?qXI0g2p*RGqw!FRGO+2-R!y1qiRTxKal?z_Nc1nLn2HC-2b_?~7eyF*biTZ@,-:4M8/[iiOy30!^mLAtjq%/7xJ:KNFHm,.t:I$9OK%MS2SYgeMk=1Nz1SoZJF)(?GE^:O1):b#7:pKg?9-nTN5]1&cf,AcrX?El7!U25j6t/A2!*UJ1Y6$:O+SVyG]RVjp1;JfZ,:%p+uB6&=H:G$IvBlpw9y)D7ik4V)8eCO*aGapQ/oTdpw5X01%FDQ*#U*r@Mj,QAuF$CvD6xy+^_jFUg$2mqr7kNftOR8;1zIq]gZ!bPgC3u-D#NpWl^q(-VA213!.(T0koFx3o~bDsw&xfx22RLU6L6s^jTIxRqDCqyT8w$,.Stqpp]TK%nbyx_$BiIanYAxqce/mHQ2U)x8(#cl!kJJkXK&Zl5T2QyDbLf[,Z+NcIHbEGQ8ryR:WyhP6~uLj1%07:ATV=;17qc!T^WhG+?65C^^UGnqR!WBf^9.b6M/nyxd7)W^D;MGB6#-FIEC6+QIP?=xDztj[A;V_%8raXptqKdhpyAEB8rwfqpr%MMHtC7L5*u4~8m*YA@P5/M@7bhr!.RaB[Cgorf&Q&8-Yu3%bQF(QHvzTOdnA^cGk:#Obdkn5*n=l7DX+;]Q]4KSkAnC~L5;U;0EEmAi3#IHfk]sX[kkUXhGh97;c!Z&!S@zh^/pCAa88^e(]!2eQ/8zSe2w:SI*/if#4NwEApmkg5NX5Kdddb^-aR3aKvUT-7[~G3,30-uM@!;LNp!T@P)GF~+SxU12/6QF[s8ERwkYWi_x!z=zvt%sxNfu01bTm-1e9rwSb!u3,a5H[Z-kyAixxREi1[T_76$NLrTzPm!8%d:APgC%wfVzX6s*W:r6IpAVG&!u2k(s&RI.qRs18Y/BykWC!.G~@uz8VuU1=HxqCxJ3gfu#dX68;^~t)&E&C:=spxG~cbz!M3;rJE#qfcO_z[UP7_3+,u%RkbmM8jL=n2XSe#.d[owV-hqR;ro@:K2lW~ung7^JfuKn0MB3mP==KO:herxG&v]fRsxUW*$s499WGK+EJHbf5YJ*6-fozf1c;9x5y;a;mOKLFWMUB&Gl~~-AGSsV#F2R:&8-MV03():;id2v5=WSUXd~ta]0R9O/[zs0paPkOb]nB(]5ZlXwMf7@jQ~.OA%K]cAMxcwEGSE.UlOr^8j)k)8LJvHpW;YGX$fIxKrabm9l%(bkc/h_s]j$m-~7QLW1)Zr5^L0dA@Pn+JOCYq5piNL09k-i(GMO.UPB7[V+-ldWwLw707gWBtWm7?z]BAf-9G9iJsQ&~tuP+N1;dBD))=$G]HEFyfLbf:bT?e%H&HLXEy*PaTwcKAw$/JY]1+/7J&yMPAp:L]ZFxt44Nmp0%h&*f0&;bXKropA1S#^wC&0wF75/tTED$(AAQu[8K_)X]s_b@30Yx7-2L@IikZwHc]E1I6IXKpl(400J9u7G!!O+?kWW*te/(T[Bp]pwcpXcv.^4Re~=;f[yF9W6o01#Qh?[?C*]rwafsW_h%:0WRchn&P%w6=xlb@Wg@[Vx(lhGM7r0UB5le69LAqD$vH4g/0TK*4VDjuI+z*IYxuTe3R(1#X-7Cq(gzq5*+pfN=bQSA#KfIC9O,O/FqbMldlrPyhWpI*Wuwye6xBuYBlUp6M3ybfAesV8noyGr&o,9l4&%w[x%$pDCy*zy1:Uq(DBW;+@7?Y@j:Zp9NNFg)K.0(7zb[gp!IsIxYYi+.?ob(6kx*yhqd]pIdI2rGHbRb9ks:P.&v2/km*:J$-p$u=.&q]6qdAW)RD2CKP%C+EOAedR4t0Hc)z7[o(,OzFw2N^L-J@n#c&jcta-Q(-(ES($,k+xI:1YE@(Aa4V]#bIvbV+3d)?FjW%eU6@5l~1~De,8:f)~Hh/rWba8FWQA^AUHV!6VgQB24Z(eU04WnVj3QPoa4ILX1tc4yz+u8B=#k%^T&)*p^U5cLJZgPHcoiJ/4DfCUF8J0BM!GC#NN)rJU:)W0=t)XAQHYSyditCdycyr#-o,afGJ!rrlWGJiQw-hZ6-6EaQL=WRZshf)kxc^,&-g0IPdgP[Oi8g#bQovoU42VT9jBF8zWq^u#YX2Pf1^+5^z;5Nq$r:.ul$p/sMOY+mFft*A5)7n541PkWO&8W/V-FhIj/)s:W@;k_L+p%#gcJTc[3Rg:$Ax4D&BqyD.N.BFNT1;ZXJ3i6IaNs[1_s$F0n]atS~&zDDMS$l.2nX6B.rq^GHyA9pyW;=R#@[1/M?F5JgeFnJmErNxbCJ8PB*.#54sIN*vQHU,kZJZJ7b0FzG3ToqRLQ3hy6D6H;#-zr3)hNx#u$TN/1iyn86n1PwCdQ4NPPN)wmqG/~AgN.,)Vf?c;=?KneoXmmEM41TwvzErpf1BJya4Km=AIsSAJrzB2YG[TJ_sCDwN5w.=#/00&^1434+_8jhd/R4bh0vmz_u6iYkF@nVY5VYha_xZum6rHbJ^,Rz0TT[+cJ&?#Sow[[X4Qylh9xCQ[Ri%.~.n)P4O2aOxJezBoQN9W,&TjY^)UU7?aaS*JE0CVl.IONJqeG5WUZ:+=G@/K-0RvIIKd+HwULnmNq2^_=R,=n+bNIcs&/3XeNWXtZZ5SCgicHYdnm~#?i#X.(psaA!ELI)gdWy6!uguBV9fQ4WJ7Epa(gN24Y@-yX9SDH4mjYIeg+[Zs-m@QQ_&[4XPA%.v^aieFNfR@SU+%P8+aK1-&OWyAw):IBFO:KXaaN~(K#4O3a)MiP,I,ABz3S(i2BOX.YOofjCe*o;+!szP5D%IS_V83ljnRs0sQnqMUlIz!=8yp8!Wt8/bWwnU]#.;66C2fNYCQIt3y[vcP].0!sC?$RGIo&~Ez~&Eh8tj3/gP29nT,k@*V1Rd!4vv69917F2hudhH/puoIi_BX_018aiy1EV)L.zBCbt9bNqUeBGvwJU~11IXsus_gzMgmj.+x)tqQ2:R4[0GD(MP@QnR0I^P#ABu$Y+ig5[&iF(dza8/x8fFEUtGBm6CryeiH2o80~6b^[,Ceu;R[dNWO7B7:$L;B-Q+isFp,iN0M.Dp!3sGTr&g&HZBjdOyNdSy=8sGLj0~SovVUl+A4tRNq7b_H@w]#O[1rtK,CIv=4WZ!*!-D.l)QO.S!pYK@]SIq^H/!:Uurf;ScQum!&yWcAn6d#d%U^Lo3TO#H1s9cwzyxtVJ/4RAV~aP%0D~cJKZd-i&:jLs#cj2bw_vIyd:M/vMWVaV#Cx.CsEgz%sNp&rv^@sfLo[AKMI/F3g5bcy2tRA,V9Eo7*#HFh=]!Ou7SPq-ksu)f27jqJELuPt)u!Z7O)O7U$Q?^3df..dDI?f.Ah.*?n&!8F^6z@wcd](0gt[wLS=P#@iI4.;h!@F]^2D+:1[-c9g6Bi.0BV8ZNFif^)H~)ve2byml7),GExjyn8^+S=(QyDCsCjq=f%l8X?%6F*cClIVyO=s/DvvJRLqn=iJn]0to+2rcp$$v3dISMgU[6%+32-uBAUZ%B;*t$QEN,MVa&JI3+$Z9[RS/MYFS^X727hhn(r;[(2NM:/:eCGacIoXL#H_+7794,SHbg?mUN=:/%YARFBjx4Q%T[Zdr]qxkxK^x0,69fC$s7J9]bWGN-%)[&4~AL[gnUJTo%w!p-=:f(voG#57vdl(/SE7DO;y@J!EirHl5hxdUGD@KJb/5U$NYSc3:?SrDD1n-l2eC4PD$SKlFHC95(=HPbQy:;ZWL1%9H!FO^EHFG]g_c3;eJ(kiPdr:s_h#BAvwfam.R/e7!a]sjy,e_!Tilr5WMvPXYR33Drx0NZ4w0.!I-E,Zxfc+Nce*FPAE%VsCsk)4Fkg,,XpeVuY?PaI5ViGqtpQENn=i.!AJc@$vu^zCG7^K#$uxfI]8uQDip!-Tg?ks6T*[~1Y+^cvWnmU]o-lM;$.UU*cs)yeon#]5A/FS&,5]b3[l;ftElHoc?6qktXOOzpKr0X$Zm&4X;^coON[VKIe15y#S+T,-V+=luR3F!v-i$P=NHn/BWaXlSs/~1Lk.~j].N:)Renwf+N7LF19H2&gP6aT&Kr:%qG,-AA?-)75L4(@v(c!E(Xm8]$fuor:JByz=uf6qLWd9YSk]*wor%CeKWSYlr9dGjFd9%Ly:JA8VQ!k71VCeg;h~le6li:T?_K5+]yY)RR.jtp.Kxa&XJkMBeii?IJF;oB/g_H+T#(Nj:5avRUoayQOK^D$?3SLEqBBjXUUvvEr,A:NMr,sQ]e]DE#^av[f(8rCr#BY1fDjxD&a-A](/ye:K?i=hRUYp_i9?0zbIuuku^;?.&2fd[#HdwU[u/OZ[;fbc(5Iclhk5k2D3KqfQPH2taqcWA,)AAJz),^Oqfx*Ej=Ok$QAIr(OF5#e[#Zki(hNwlCV$[ggMc~L62Hr,B0;);,aQi?V?(:B6uY9,s6(Q(qVY5&,[d880Yg9kIfFFKehlIvN,oxBem#y9X8y3(=hD9+SwMC!I6dA/M/68F&wc#.zSpOD@.7)O6&YHl6?3vNa:a[@!NyDUiKXg9J/uYvZFRdC#0=6gunPE6Qe_P]xB#!xt6GWM.z%Z/-_ND,)3n1F@a~d[D?i.eJSN?n:U0t7q8^nbyOT0tAclYc1v]]8-?E^AH9,$L:QVu7FXC_3?x.u,Mut&D]7s/$4(B/Jmf6AWV/K&zdXvfBd%](,eQoH;730&=m,$mH5lVE~w+MSjsr.%C9O+9osj2/cz[IvOHc,@gTPWk!DA3!F9&6%)H,lJ+CEc3.Qk@,-QUHRzyg?Lk7AGX9N!.)oR2^8QMTNrbe:!a(NI/QF[+@MZdlg0;&(k-?5n#SobrPq7?eT,3QUEVNqMc1:TipW@.y$h0m-253SN_9#2E[$,:=dWnI)0Z-c$26-0+1&ZZFj76Ehf)K)h5XDHr+Feb%pm]X2.gYV*;W&+qgIMnE1AbtP]QLlo;~O06HEZ9Yw!C.-6l;,kD9EzQPlnA#6NcKmh;E?H!J&v5c~6,312a(ub@Y*7IPva7/anzHi+O$oEbN:-V&n*T2wlA1)GQU;VSDf8N]42m4At7=pD$nJk-wR[,L[([E5_MKDh)u6lu([9#EYox_UDgv5:(tsG+O#~nDf#]t#[U%yqC@$rNjqZX/YYY@CQLJ;x=P2XkF0?ok[M0MGv/z/BoxNGXkPDsMa!~gs;Z9/j19?%np.VXr:rhm+ao~arUcd0=SeLRs;84ZL=kb5;aluA8AmdZ_W4dNG~ZaRoV[-QQ~pXjh.Z+wuYIIB0Y$A(Y2:CJrALbl;#K-SQ%2c^VN1PH,cDqbK0fD^zc=rZGYYn9HZ8n#LC00#t10_PTl$$?.D6[38p]h3Mk0e:5O8U3,xfB*n2+3;[&F1SM,vc;;^0pxbBHc6&]-Noc=$yj!FiMRk(Zpt&E/irpaIur]D]&?S3&/QZdPmE9F2AQ1EUU-2D4yGJSP7;jY#-dKOiFvV@e*$x$n+mHOBl.X+4Qfu;fB*nU0LoC41ojLFq:hM@4Xv[wq,2@aCmp4t3RcESf!#29,#5.@1+z6+Up@PO.y_5+Na/,6S*q=drW:whbt)rtCEdVshAQ4K24#T:1Sf^$yON![&q)*t7g,S#PG8+7])I+=Gs;aSh$n^4V*?r(z,*.KaW;8/m&MtKN@D^!-C;r=8g).38lhy&ldk7iD4S_zwFy9]M2(37N_vEJREpTs,=K1uzngLP2OaMTuM!_NG0?MT6?bz~j104HcaFK%8H~:*ZPIr6M@Ld@*H1i#eLWnPcn2,qOU&72(~?3qaU3!RBq[^rnU(6+$:I=ODe^QAFa@1WQzTbEkRSsV5ABc#fUm)yrWz/DIJJDESG/D9rxImuD]VnQf;A/Bava-~H^zU6UOWC.-M;oIOm+JKh+B9FgAU8!a0Wz#1E$bdpgj$ayC&[9dQAFk72Ffe=VYs)FlI3@dqy=(jahqN;GN3uLc51~$hZ(d+eJbkpg]nRjN!(#gaTV@)d)^3fJP?^yb~c]xKub2K]tT8R!)V7Rj$lg8dzz]ngSRA%7cSLXd/#$7,3vC%i]Q-7edabU-rbD#)(Ry+LUG.kV7&CEbAu).!YBE01a$3lFCFDUYoLr9aK]44nJ7Vy.4fs00HDI0QCg9WB;a]CQ=WCgm0=;LLpAce#)[5&loyxpJLBQv@#JXzBS5A.i%,.&-Yzoc?FLQa9yB@Kv#CK-P$(FnDK]V0R^vW3BpGh(SWPuA!Z*9mhL#ji~u7YG10zDX%wv)eJlyv[HtqYVJKV#T_c/RfZ]O#:rygc7EMtw0dy;JKbTs;v_#48Bb:[yjZ0SmtpWB$E5.E],ACodEvnGp]h~eRbND1YgR$YLv]yu6@5rQy$K^+)7#]pC0R^Ev[egaqYzP/_0z!Zpz/8(L:P;B?2r,)mm2*1@0LQr6vN2,P?^lX-xv7h!6/JDcH2Gg~CRL-9#DK,m?M;t*:HyP.n0joCsCVCKCKt1:xFk$~yvYJ?@!Sko@hNvM1.V5094,tgmnQ)XPK6P17W*@^!vHM8kkE5;74zAP#*2yqS/:d%#3P4cKx-jo#Pl4$XH*;Kz[IOcG#W2mRIjVOUZ^Z5-v*a3/Emv]&[!M-oXx,hK:?YL.0zR:aQ5ZXJT.:;2PS$I6z.7HRo8m^ilB@:1o:?K95k4K;r[zc1-Z_C]cVjPF@BQy5)Tw!)crgzFCwF@[d^$nuvK;IyRp~7Gv+dv#p*%F8CUT1I-g5~crJ3)fKCK#sp9D*+,1,)NO8XnvLg2@bynx9,xa#GP6+=8[]+eO$Yj[F17=zgKMfD~)6uC,c_S&Vey-cL-K71&n.Kz.;~dh_Q0Y4,cd+QEnkcYtMi2k=:@ra5RaPO*kNS#P,z)H3h~s6^u&wjm+*p]v/~UqRx1J$=i7XwS,*WtK?+pVAa1^U00x!D4j.)q!fHC4-=.HNa+dMGufAl2@HrPFfa8Bn-@6E!5)H365ei5wmj:xzvCM2VUNCFr+PBX(%]ke/g@HdsJ-silb5tT$llve-;LK,k7c8]&ig;xGNjz*lNk96OUzEQ+uVnhG@4A^CI]uT&yVHKLx434]ulpVam,%H4SIX0q6aLy-M19O#aC%*=CB%mSRsL%-u*iLX:jFlM,/nbK,5:ye1*^;2My=fvHr&]&cFD.&6Zi;Z9y(Qn4jhz-;1cMX^C%WR[ix9cpjibll90iTRPw^DyHh/HQ4j(,ZrX-[xycZsFcgYF-JJ#~UTDt^T3mw%!-V:H$=%Z.Q&nnieIMZK3f8KKJ5Q:kF^A%MXLOUV.nAQF~H;&u=(@MTk!l-PRH;(.jsMV,eT//w#JffC?)hN;9.hrPnB~o;af?ub/ixY.[hvPnVWaeai,wQvJy$Aq+:UX~q=DB^#.R_X~[(iNP5L_3@,+@r&IlXpV*8HoOjoV$!$$mo/l@veqdN@JJ#~13k-4f/$Me2X4xVT@ngd!H0olM,/3,M-4&u+F(w!85wM.:#SH!(j%wZO=E*$GC?5qifXL2rM_k%Dgy08q;wv%gFoVaon00(tjfeuFcZG?79i,16iBSpyg]^3&tI1/c~vRL(%9RGfq?aDPOyu6X,)tb#gRlc9yoqCG*x2-Q?n/g[Yf(7/ez1SiqJ^8ch6h=~I=1?Snx4f7Dzu4bY%VvKq0)ox4JT-K..D0wj3=ph6im*Qta?04XX7?k/nXc#+@#jloH#eQ@GlN?.$q_GzsC8b;*75M:%mw.SVgl/W[&n!2TRL-(g(YpiWXCpFM$bX2qs,J+!X5R1wx-xkSzc+vU,V1FMtmR%M,d5]oBq&:cJ((pruI~eAi~.yz2uBl&i8T9X=D/#K4couj?%r[;rO7):2sX+85-^J3XIZRLvZbajR=TD7C3fY$lZ3k=H-7FV45DN9CW@I?7(+t8;3M0CF&qE=?vXP#N-v=d;a@rt0K$k,.5p3A(ctw$0/Bd:FE;~QzcIljW=mg9k@qM&yxLiu$HJ;RC(gVg4M/nl0x7c!In+fiCzLxk?Ii-;JiWv;nfWY5i4EPg5$RC?M/Nkyyl!:htcHktOgT7sbTY0%n&@O$T1[)YbOUpYE/fBNZ~xX=1d44A!lDj(([ud1]^;Xo7,C[n]1ggcAb9Li+HgAmqeLfg6:FJXJ:eDE.dqgoqC.y$zXG63Y;8,xs9a#wBXHRdcQ*hi;OFea)$+_-rLcA32&S91;ATW5yI-3n2jF^~UQv*Mv^WAn;7][,D%VbJt,u?378^TIDnq,V*aMF=2?.3h)S~kS$BP7@:#~g*1,sbEmdPjC000as5O8(CqnscNc3ryfa2uJ5HVX01r#^h@oH.ZdTmVwck3mqzzm;ibDUH_14j:t;:NPIaF1YP9$s7?VV/_;hLeClXRvak_tn/+gRUST$gkv?zqw5PoFaV/Dy[uer001l]1t:kh##e8gcr@hM*-u0E)83LOt;(d2S8/+OkSdKW8J8=4g6!]_9M3P&VB;$R4lhZ2[wULbIP]vVD5eEY1P7mB/d6#vq67bN)5Dwr8b?_ACdcOWR,,-llmFc/ggwMP4T8n&9b5bTIvOxYr%EitfO:W@&vji0nL(mQ[$q2-k=71!mfVYQ4Uhq7UbZC*MH:alWZumvQ2,(bIJSraO4.]7A)F?t/GG!lkeY:czbAPNS.T0FT?Dc9k&T=s;2z)+Q;BY)*lxRdQG!/PB.!%chFb][fmh*]]c~V#Ok4XLZj1(Gt3Sl=+L/tYJCPM)!%O!PSVTf1Ek;rqJ^9i#Pkj#sGACO5q%ery]N1Y;v$B,v#)hJ=Jcc&@EF*3SmEzyU!,9vg8kWV/ln0;3[O]4X-yBiJBK((&WPO+e@(#r=$Bx:rqL[&qg7iaEB~!.VREVAy[krRz7@!NXJ+yZ=81ElbbVq3G;FZSB*22sY2S6W.vd^DxVm+OU0pbx%SR%Us071nLwpK]8zw-xK(:~1v8P)~],fUsJKoO$fX3]:)0U4fP;+sO-s]2%qfihr*(5aoa:=5HY1RudRrD~bPKF#IO=?tdh]h%eehk1@0v4ui0pcjG%ePJd]IE~*3Q+h!GKQ9abQpfoxs+a2l00QN1D0]/P=(Qf~1F*tVK7do80Ur=(fFtDyQK/Tvkv-k*yC%L[m@SoEJ0w60!w(n$f[$,icm+53!-%0Nfi??uD_)R1q*4kd/CW6ohSE^l35,CG3t$-%nJKhD9@UZUqGNF)3(Nz_,+;T~7.HgL3rTouMRcMU/6RH71[diCKfR;@SLqh*$yJMFIa~wqjgYM;uTh1AeJwc5yP7f%088!r0x9_sW5+lKiF]Ci93Tff)He.Yr,ZSSKAa$V&l]N;M=Rv~WmSN~St?+PN=I(11q~UM9iAm4Y&k/]-M%_5kszXCgeejQ^M.MfywL)Wv;,rviJ4LZ1WYL4Wy-$a]]QGR2vD4d1=s[Wfco8i$0WO?V6E]@L-wGOYA,C^u:%wjuWL$iKK6U(Ad1BKA]03#;g6,cI,ELX$=0%;#rX:9Q2+oQB9Ne#2!c!Z3$v)/AwV(,^38Vii4Xt%L+v/ZBv2FaH~~N&kfbFd9xdq?s6igv5_,o=@uROKsQdrT#xNxB[M&.Tx2C4*E@6gdj/ToCnS=T)IJRV%+;36tIRj-$qyPTu5K(b3j9#-z)*l5;j2#t[r$h8i[~SDCld:QGk:BA#z_m@)vV_Dj%Ki@0?,/z:=+ns@07j4hNEAo=xs)95,.(k2-X]lClyabDfS?tCLt,I#p?]brw/;6b82Ch0?-vyD:bxu!2,prJje=qrreFtyLM?lPY+_R:suL6awWWrM1QDgc(zYv5ojgW@?Ec_7.VGCbM~A$AzWL;vgTM6iGe8rJm0AKDb0Ya_;1Hn@x3]RB8LwM$w!@sUByu%a0gwo#83)Mxu7(7&JY-BUSJ_~=@w)@.l6ak:Lh~JYKw!S)R)wSn6d%CG%c7NiOHs2+lxUEzrpD20DWQD7g,7[y1RxWNglg(Y#@z08Uy%X@JsuY)bW(YwC_]96K,R_7Q2+qvieV@8;2nZ$(@;qw^3)wWa$p*ZkM(-A7_GT(P.!S!.QhV=rVOVC/+AFN$eP]#6n]#p#2N,Jz;!*7t9Pp^ryxN!TB(iB4MGO*J)C0OYx(^H%Q]/l,Obs,z$LalGzcuM/XSz20t2*_#Yx,%Lr920IShgDO%n8/9(##F001x,z+i#E@dqbb8,VH%YyGGHSM6Zcl=~w^umaPPZU_HOD%&;w#w0,8sWCU+T3BF[Ng7,W!(z1v!2VMPG^s#Ypxor@PV6ap#V:X$NlvXsz#5Pu=CbxSOv#W5qovm9tKePF4bkJu[,3ei*=#[X%2Gk%oB]G&%7)4VSp](Hz-J%4aXKcC2Y8aUWsq,RD@&4PQ=!H4BWmqg5(.,gpDF+%Rjn1*!.L?L*I/.YG@s~eFhkNh1VVWtA@&Sq!H,m2OG+JH&u:dD5RkO;Rb68OHHdQxk%fumma,%M77.,OWFzmIoQR%~s4HYE25h#%jp6F/7y;Q=EQ!Q5tAs40Y2nD6lV]D5ePy]]E=k0#Ig9Zbg1W.b3%NVjmMen8z-7=O/]]_f/B~DDzBVVG9@yD(V6mZh+3Tmlui8tnF5@$Fb#Il7guih-00A3"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0105Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0105Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0105Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0105 : Input :=
  mkInput 35 0 .bound
    (2173576704963245158945994273952201784286687098894931 / 9999999949999999990000000050000000000000000000000000)
    half0105Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0106Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0106Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0106Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0106 : Input :=
  mkInput 35 1 .bound
    (25415681501660549852179077571169915761013303348416536971860689233677247 / 272187398713512579595573716387548573829216725187500000000000000000000000)
    half0106Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0107Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0107Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0107Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0107 : Input :=
  mkInput 35 2 .bound
    (81475977801097233529438801019365586397270829586914015592502183749968667629701769 /
      544374797427025163546145838321288854464763153413755399500000000000000000000000000)
    half0107Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0108Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0108Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0108Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0108 : Input :=
  mkInput 36 0 .bound
    (1437807243803756406999613351325125495936709 / 6249999968750000037500000000000000000000000)
    half0108Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0109Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0109Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0109Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0109 : Input :=
  mkInput 36 1 .bound
    (40406094197246914463146358729604756028542616532542248972062774011186669040417372754203 /
      1259971727519443538757349026145046900540515710619650337270698125000000000000000000000000)
    half0109Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0110Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0110Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0110Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0110 : Input :=
  mkInput 36 2 .bound
    (6597982441791527267133179353148146050280239981986483617289895945502773792823710920789 /
      50398868395193578372910566872996753012835798844078365802759750000000000000000000000000)
    half0110Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0114Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0114Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0114Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0114 : Input :=
  mkInput 38 0 .bound
    (4703609473889725754020867549775352314458087 / 20833333229166666750000000000000000000000000)
    half0114Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0115Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0115Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0115Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0115 : Input :=
  mkInput 38 1 .bound
    (172622454595404014795025886183483552108276113768640650201480703 / 1471283251002089667598332796178294283750000000000000000000000000)
    half0115Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0116Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0116Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0116Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0116 : Input :=
  mkInput 38 2 .bound
    (20871418611616176845924577852162118339019129817783764960540978527990898809038953 /
      147128323481797395954154345336106349996779345944765702500000000000000000000000000)
    half0116Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0117Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0117Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0117Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0117 : Input :=
  mkInput 39 0 .bound
    (2792416690060925767900388483562489099414771437857 / 12487512412587412649850150000000000000000000000000)
    half0117Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0118Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0118Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0118Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0118 : Input :=
  mkInput 39 1 .bound
    (1447751468793094701127422568273809347867882425768072326331743694450953161 / 10887496013865479332340800667414646149933733801500000000000000000000000000)
    half0118Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0119Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0119Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0119Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0119 : Input :=
  mkInput 39 2 .bound
    (381436845666219995881689688290165155306090168361392905340505021953380457 / 2721873998022621815264964465042789800154366900750000000000000000000000000)
    half0119Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0120Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0120Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0120Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0120 : Input :=
  mkInput 40 0 .bound
    (14394084614054784987738249200968584186607529824993303 / 62499999437500001624999998500000000000000000000000000)
    half0120Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0121Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0121Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0121Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0121 : Input :=
  mkInput 40 1 .bound
    (352518493776667070489611482150522628982996778965061221911987400080369947339 /
      2956933627445957157512283397727157772651349641638027343750000000000000000000)
    half0121Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0122Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0122Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0122Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0122 : Input :=
  mkInput 40 2 .bound
    (1450897355928618725016526098316431376298038117615640011022375417956841 / 11354625208874851878843380009671331862610997500000000000000000000000000)
    half0122Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0123Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0123Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0123Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0123 : Input :=
  mkInput 41 0 .bound
    (110328654880138713406017088790658621033482261 / 499999998999999998500000000000000000000000000)
    half0123Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0105, half0105Geometry⟩,
  ⟨half0106, half0106Geometry⟩,
  ⟨half0107, half0107Geometry⟩,
  ⟨half0108, half0108Geometry⟩,
  ⟨half0109, half0109Geometry⟩,
  ⟨half0110, half0110Geometry⟩,
  ⟨half0114, half0114Geometry⟩,
  ⟨half0115, half0115Geometry⟩,
  ⟨half0116, half0116Geometry⟩,
  ⟨half0117, half0117Geometry⟩,
  ⟨half0118, half0118Geometry⟩,
  ⟨half0119, half0119Geometry⟩,
  ⟨half0120, half0120Geometry⟩,
  ⟨half0121, half0121Geometry⟩,
  ⟨half0122, half0122Geometry⟩,
  ⟨half0123, half0123Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0105_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0105, half0105Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0105_check : half0105.check = true := half0105_accepted.1
theorem half0105_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0105Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0105Rows = true := half0105_accepted.2.1
theorem half0105_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0105Geometry half0105 = true := half0105_accepted.2.2.1
theorem half0105_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0105Geometry = true := half0105_accepted.2.2.2.1
theorem half0105_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0105 = true := half0105_accepted.2.2.2.2
theorem half0105_source_rows : half0105Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0105Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0105_source_check

private theorem half0106_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0106, half0106Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0106_check : half0106.check = true := half0106_accepted.1
theorem half0106_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0106Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0106Rows = true := half0106_accepted.2.1
theorem half0106_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0106Geometry half0106 = true := half0106_accepted.2.2.1
theorem half0106_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0106Geometry = true := half0106_accepted.2.2.2.1
theorem half0106_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0106 = true := half0106_accepted.2.2.2.2
theorem half0106_source_rows : half0106Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0106Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0106_source_check

private theorem half0107_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0107, half0107Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0107_check : half0107.check = true := half0107_accepted.1
theorem half0107_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0107Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0107Rows = true := half0107_accepted.2.1
theorem half0107_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0107Geometry half0107 = true := half0107_accepted.2.2.1
theorem half0107_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0107Geometry = true := half0107_accepted.2.2.2.1
theorem half0107_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0107 = true := half0107_accepted.2.2.2.2
theorem half0107_source_rows : half0107Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0107Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0107_source_check

private theorem half0108_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0108, half0108Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0108_check : half0108.check = true := half0108_accepted.1
theorem half0108_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0108Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0108Rows = true := half0108_accepted.2.1
theorem half0108_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0108Geometry half0108 = true := half0108_accepted.2.2.1
theorem half0108_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0108Geometry = true := half0108_accepted.2.2.2.1
theorem half0108_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0108 = true := half0108_accepted.2.2.2.2
theorem half0108_source_rows : half0108Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0108Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0108_source_check

private theorem half0109_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0109, half0109Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0109_check : half0109.check = true := half0109_accepted.1
theorem half0109_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0109Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0109Rows = true := half0109_accepted.2.1
theorem half0109_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0109Geometry half0109 = true := half0109_accepted.2.2.1
theorem half0109_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0109Geometry = true := half0109_accepted.2.2.2.1
theorem half0109_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0109 = true := half0109_accepted.2.2.2.2
theorem half0109_source_rows : half0109Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0109Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0109_source_check

private theorem half0110_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0110, half0110Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0110_check : half0110.check = true := half0110_accepted.1
theorem half0110_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0110Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0110Rows = true := half0110_accepted.2.1
theorem half0110_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0110Geometry half0110 = true := half0110_accepted.2.2.1
theorem half0110_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0110Geometry = true := half0110_accepted.2.2.2.1
theorem half0110_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0110 = true := half0110_accepted.2.2.2.2
theorem half0110_source_rows : half0110Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0110Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0110_source_check

private theorem half0114_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0114, half0114Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0114_check : half0114.check = true := half0114_accepted.1
theorem half0114_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0114Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0114Rows = true := half0114_accepted.2.1
theorem half0114_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0114Geometry half0114 = true := half0114_accepted.2.2.1
theorem half0114_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0114Geometry = true := half0114_accepted.2.2.2.1
theorem half0114_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0114 = true := half0114_accepted.2.2.2.2
theorem half0114_source_rows : half0114Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0114Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0114_source_check

private theorem half0115_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0115, half0115Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0115_check : half0115.check = true := half0115_accepted.1
theorem half0115_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0115Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0115Rows = true := half0115_accepted.2.1
theorem half0115_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0115Geometry half0115 = true := half0115_accepted.2.2.1
theorem half0115_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0115Geometry = true := half0115_accepted.2.2.2.1
theorem half0115_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0115 = true := half0115_accepted.2.2.2.2
theorem half0115_source_rows : half0115Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0115Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0115_source_check

private theorem half0116_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0116, half0116Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0116_check : half0116.check = true := half0116_accepted.1
theorem half0116_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0116Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0116Rows = true := half0116_accepted.2.1
theorem half0116_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0116Geometry half0116 = true := half0116_accepted.2.2.1
theorem half0116_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0116Geometry = true := half0116_accepted.2.2.2.1
theorem half0116_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0116 = true := half0116_accepted.2.2.2.2
theorem half0116_source_rows : half0116Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0116Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0116_source_check

private theorem half0117_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0117, half0117Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0117_check : half0117.check = true := half0117_accepted.1
theorem half0117_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0117Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0117Rows = true := half0117_accepted.2.1
theorem half0117_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0117Geometry half0117 = true := half0117_accepted.2.2.1
theorem half0117_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0117Geometry = true := half0117_accepted.2.2.2.1
theorem half0117_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0117 = true := half0117_accepted.2.2.2.2
theorem half0117_source_rows : half0117Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0117Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0117_source_check

private theorem half0118_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0118, half0118Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0118_check : half0118.check = true := half0118_accepted.1
theorem half0118_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0118Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0118Rows = true := half0118_accepted.2.1
theorem half0118_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0118Geometry half0118 = true := half0118_accepted.2.2.1
theorem half0118_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0118Geometry = true := half0118_accepted.2.2.2.1
theorem half0118_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0118 = true := half0118_accepted.2.2.2.2
theorem half0118_source_rows : half0118Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0118Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0118_source_check

private theorem half0119_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0119, half0119Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0119_check : half0119.check = true := half0119_accepted.1
theorem half0119_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0119Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0119Rows = true := half0119_accepted.2.1
theorem half0119_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0119Geometry half0119 = true := half0119_accepted.2.2.1
theorem half0119_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0119Geometry = true := half0119_accepted.2.2.2.1
theorem half0119_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0119 = true := half0119_accepted.2.2.2.2
theorem half0119_source_rows : half0119Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0119Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0119_source_check

private theorem half0120_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0120, half0120Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0120_check : half0120.check = true := half0120_accepted.1
theorem half0120_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0120Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0120Rows = true := half0120_accepted.2.1
theorem half0120_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0120Geometry half0120 = true := half0120_accepted.2.2.1
theorem half0120_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0120Geometry = true := half0120_accepted.2.2.2.1
theorem half0120_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0120 = true := half0120_accepted.2.2.2.2
theorem half0120_source_rows : half0120Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0120Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0120_source_check

private theorem half0121_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0121, half0121Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0121_check : half0121.check = true := half0121_accepted.1
theorem half0121_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0121Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0121Rows = true := half0121_accepted.2.1
theorem half0121_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0121Geometry half0121 = true := half0121_accepted.2.2.1
theorem half0121_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0121Geometry = true := half0121_accepted.2.2.2.1
theorem half0121_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0121 = true := half0121_accepted.2.2.2.2
theorem half0121_source_rows : half0121Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0121Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0121_source_check

private theorem half0122_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0122, half0122Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0122_check : half0122.check = true := half0122_accepted.1
theorem half0122_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0122Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0122Rows = true := half0122_accepted.2.1
theorem half0122_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0122Geometry half0122 = true := half0122_accepted.2.2.1
theorem half0122_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0122Geometry = true := half0122_accepted.2.2.2.1
theorem half0122_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0122 = true := half0122_accepted.2.2.2.2
theorem half0122_source_rows : half0122Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0122Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0122_source_check

private theorem half0123_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0123, half0123Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0123_check : half0123.check = true := half0123_accepted.1
theorem half0123_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0123Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0123Rows = true := half0123_accepted.2.1
theorem half0123_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0123Geometry half0123 = true := half0123_accepted.2.2.1
theorem half0123_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0123Geometry = true := half0123_accepted.2.2.2.1
theorem half0123_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0123 = true := half0123_accepted.2.2.2.2
theorem half0123_source_rows : half0123Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0123Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0123_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0105_check, half0106_check, half0107_check, half0108_check, half0109_check, half0110_check, half0114_check, half0115_check, half0116_check,
    half0117_check, half0118_check, half0119_check, half0120_check, half0121_check, half0122_check, half0123_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block006
