module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block203
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]wa&]aVLI71_!hZlHhRt[cL+2qqfDKluqac6^eft0#02,qpZPpMS0+IkVQ!xGbTnnHB02.~a3?f6]fr9M,zy^8Ed-n,iZ^*FCG$Y?x%pkge=By@!m/(hj,FUbziZlRfr~?rW5C8?/[V.!dAPPqkz2G8?wYk1v-_P%]u#ZqMD4)0^G79;D=R?GGpOF$5$N&J,8Af0YVUz?s0l@&&AQ2dtMvQ/L1z,m@7sc:E,BD0fj1Z6j0suBa5Mz*ILj?bn?e]jJF+u1?Q504J5XuEKVxTuDT?B=9#sEM;14aclH$,4S6:M7t0kBAb!4+mIRX^KIgB8FuN)d2~MHt]h*n:ns;HJ$#HE.H3;M4Cs5/Ic9MNue8AU#SFz/;n)hD3St2xVD70Hh!p7!BErRm9,TQ(QO$N)!a35[@VnP!m8(1tb7/gyBF*TbxiC002"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block203

namespace DiskCovering.N24.Lower.B16.Profiles.Block204
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2m%Vn77[8$W+ogOG5^zY-V%F+=b.Ce:jjBJKnYw8QisecWB@5Ue]p0BguVbb!V6Fa05;.^2mr*sU-_zGsxk,9LW0l%Kn9]-3,kn0id&oJ6##0$AT+:l0BYN-^L@GQKnA8?iWE/@1X%zYE:r/mz,^Bnmjg0@2Jt]sKn)RupQ9kZi3.6cdkEvmsYH8%001/BYn%gez%Yy-0$c+KDnJ8O5CE#cz_B$FAOmC/4@O8.Kz0(4MpFT_QGg&3TvZmuQWZr_x&;7qC17E?6##,PKr5tH5DG@K)kRUDv8)LyA#EE58%Dq&f(5i_:Hq=:001n"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block204

namespace DiskCovering.N24.Lower.B16.Profiles.Block205
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk5)KLoVMQDoQvg+W-U54s-w+onW*[2wh#MlV02tf~TBQ%^KePa20f.qMexNo[fDB^Gn8O$jA_9dIpaGXqRxmIfCGY[#fP4UA1=G/G0f;8t4q*Y*UjP=XG6(_/17HIB#lUq6Kn6DJ#V[;914ilq1AvGCSBZTJMO[2Ye879az**~afKs=ZZm=%CP=n=F:M@RvZU*&$0kVJ$qB#llPho5k)hM=cMnQiHZRTQs2IK$$00n!r699F:Fc8cJs]@7Y.P5jLh44TG-4p;.9m1m[yxa*AVpAfs0Du]U-a7mZSvZ@c0kg!wz/UO2gm8_O7RX1yZ02$~i(f-b7uZ@*BiOoKCcT0HdAthoXd(bd1jD/@f.Vak2nHAi27_!0:wq_=Cx^(]m-(^32XR55cRZd;MuI8wdp(^yzahZJW1[:#(e?VQnEM%zKA#RpNA%8p&Ik#f^MT&j3GgZaC,Z.*KDGZ4]%]I]SOJO%1R4Mcgjw.c0my*"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block205

namespace DiskCovering.N24.Lower.B16.Profiles.Block206
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl77@]xVl?BZQUFzE-SXRmdwYk+tx^]gzy?q[]?H07guVbKga/Rt04At85C+7)U-/bxRAdjo3Im[602+yXe;UcDOLKg]pbc0N+F&/XYTK+J=C76Q2Bu-AD4+*GvH&#]r~@CCZ~zf^Gbj!NbOkwZ72yHBh#P1PfDK#.TLLZqPuvsO1$_CiOvQZ_$c%(^.NyF^V8;L/5CAoS=DMB=0ntV%KF83Acn@iAu~)c,6i%o,bqIkKLWrZlh+rTU1AuA66c,XA8)CSz5r;qGV,I15AXt$YU=TaS4FyC26;l*U036x=h$bBu:?cT8TH?#?1mP=TDB&6e7ajxwNC=#7fNVfPPywK+Kmat%Sm7ij00xi,008imsKBL;-TQlc/YSDtHVsh#0cc;y2T*_P01_QHWXiGN000-Oz!n=w0dpB,U-]mZ!hmcgqX0spkOo,*&-XvnjvEJH0+@%W281FjXhH=c08H5c00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block206

namespace DiskCovering.N24.Lower.B16.Profiles.Block207
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2:/Sm77[8$cO)DdQUFzV!XE%6&VjFwK:zWRnSd/u8kvXRNI!i5@%47A0BYcyYLq?7;0?h;,[rUOXh*-Xm@c-@,~(!dAb.[ds]k9Lg$2^dfDJ?xzn~(XrMbRfPzJ0B9WWcuHEq=q*aDIOPz$Ji02+!E0jvaB00@I(lotWG0,U%R;ttEU].TUkiv1Y[5g]L$:;44I0Bi0Em.Hqk3L?$g2*wC-Zr_zGFcKgE97M@phyc#wAlg&_TmZ[ffM(zh7^ehf05d]dCd9CtH(+NjCqN9~3Gfp.GopM:7XSl905lQ+MT_*]AV3x%hX?9m5ozF]8Bi2_U?g8A1OX_l0GtOp4G00.05n2iAwng.h)Vz(KLP=p6o3Yd4KM+vK_-yXD#Qb7Ks0~/0,PuVfCNM_0w6-W8DIn!1Uzz_H$*4@K9~Ri!88B?0iOUv5m10Ml[x.L-FbUaGh@mk)QP^VGypdULK^?@0TD.8$N]Q/2slJ4R0IlP)rnxE1M094MzB$UpppQn00EE$0Z2f8kO80/76A^i5&-N60D"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block207

namespace DiskCovering.N24.Lower.B16.Profiles.Block208
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$Rz=5eG5^wW-XeQ~@;^WLSU[fKq5x&LYLq?Nedqwi02renF*6U]6%Y~t*#H:051lXu1)u]G3[Gu[!hsNgm@c]^=Bu1/$RGqInP38F,!NK&$N.9JT+o10nL%v.AOj15qj~_:w*^rnfDA4P000df38n,CZD5XWn2v_MA~@5B3G5^4TBQ?2ZlfTt2IK$$0E4xIhE/N/1pomm0jPi^5CQ,ZH33pZ7y!9aAOJ9@5hPInD*!1#iYO72zyM%Chys)cF@l0Z6RKbe2L^]J00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block208

namespace DiskCovering.N24.Lower.B16.Profiles.Block209
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm5()@jGDjU6QUFzU-U54r-njP[KZoBRD.E8o&-hCv?]P.$3)_!P9^3Pl40/Ecssil*fDN?V02uKvV*:=#UjQ3b3*ZAnHh*zs286x.IfNHbd-n~y$RGoWp1/m?G!$eH2VlAYpaW4d9+(KHhk9TGU@_4]u#Z1Plt-KHAisrb6ET0I179IN2sa/ASy4LHGNUddVFarR-4Bz]4GBO10A4@#1S]+qV.7e+6a^PM14oH~0^,h019t#b4&W*v=w?FlBHtT?L.yH5Y?s0=2.]XL!Z3?ja1G-lgn(ZaAOw:Efq@jDH!%u4fM5az1@XC80ESxKBmhtp/[T;V)Db[h2i/EJs$dBySOBiT43uE4#7h@-97XaVVHpDk*hUeM)sQGiJt8QF2vPP76%YZu#JERrAB/+v3Wp$J8z8.U96aFweF%Z]48TPV@-:+?XyYHl6^ECS16T$Dt72i83%U#e2C=VIXhQBl*t(4X26"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block209

namespace DiskCovering.N24.Lower.B16.Profiles.Block210
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2m%Vn77@]xWHuceLI6Z&-V%FrvEiZZsR5A(02p$gtx^]e4gdj[!mAh.0EuV,+*t!!CEx/85Nd!h0A8Tx2m;gCU-?qg6l4$o7XhFH02o[Z!eAn-0i$XFfWSlmm7,rl2&+f_H@RJ&F9Bz@sen;kg^_Eiz!VSx7=3FPtB4H%hycV-0A/7J8mI$k*jgUeD8F12G70+C=R?DF$B[Kd.NyF^i7#OWlz.2V7s!ED01OF62.99j7~VU@0AOf92PotafCB+p%09/~1~QMa@A%ukn0ybhLIf=)Kn%.w#ZWQ;GQ6Qx0f8X?01tp]76qCpTN0Q9Pyh*JRwb_01sDPX0BGPSDzGV*e&AK*5CAAZQWyd@-(,x:5dcC9Bp;U;uYejB5Wm182K9wFm-#G%P/[2VA-cY?L.CR(00j"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block210

namespace DiskCovering.N24.Lower.B16.Profiles.Block211
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl777UnGG[qdLI71)!hZlXT=+8Be&SL50!q~/0K*E97#JSV@yF3gUjP~sZ~KcN4GDYza^kY/z5q8+WDo@!p1/mw15])WKT,#v8UQrq0i;i100flqE(d@l3D&n:14P8W2Y]piyor4ZKt&yag&72S[~qeppTzuyToc$/oobXvZa=GAq6MxH03Bd8=vRXkDgX:RY/moKjcZ24r:Fr.Fa&=G0f7[HffWikP3RWE2B9ecU?f9!4c$jjP(T^9rJx7j4cH2RAOO]X2Y3r!02Z(jm-zW7hycS10aAfXecX2d2m#mw0BCD~ppYMcH3=9SDF7=0$V364FaZE+up2SJr^/6gkeVWWPl0U)Y9t2p5~u(T02.h^DO&+iDF9@)4S)uqfh/WEj1]4%L?V(bECA2_FaWh[MP:j15(Lm7w$U@AkRrkWBmh-gi~vh)qcEB#6odxt0+uCEZqP[gKn9cm1jqsMx,fG9-j^C^doZ:d.@%H.09!Z-KvS_T0RgmS"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block211

namespace DiskCovering.N24.Lower.B16.Profiles.Block212
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]xV[dy0LI6c&-U54aUrk,(ls^LN]zQFh0~BNr&GP_Epnwc5:Hxxk+A-@Npi)/:w(AHk0YLy5#LPZ;Yk+6~AOjr40hfS?7#IyOUH~;$0pJ4y2EVwn0ANeNLChdEiFg3j1566#7[I+7U;QymqiO)cz(fE6-$K35Ript*FzdVoBOyOHdkXd9Qj7b7(U3:2Ho^5jgK@[:Scny]C-$Wj0N@vnAO=j8XdnV60#-)+ji7)h041:6&/]#eL-y/MR,ynw1??8LDS/2JKpQ9pEI?1dCDH&2DFsFaPyrAK1_o5nFc5;o5CAYhM1YNLqS[70)]v5o6bX.)-6Mbi7lNn;)j(H3MKA[^II(pb00kLF"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block212

namespace DiskCovering.N24.Lower.B16.Profiles.Block213
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$Wi_idG5^DH=P[02c%jPi]kK:?N*?*P?Z-VD3]j9inTPIxtQi0p05Nbk3=QU+7C?~:=Bz2;GJr58ZBTOv0f~G719W5%GJ^.wVkPt@Kt&V)+_^*70~Q2ArUQ7W12hMq1^o$NV*wOE0E;9XP+%K;3S![9;SS4W!99d;:r^qB7xZKm5^EEGKmZ1jwYDH[5Cpb[P(Ta,L?e;XC/HDO0$UZSZAmHspg-,.3IU/33BHg800"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block213

namespace DiskCovering.N24.Lower.B16.Profiles.Block214
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j5()@jBUK$5QUFzE-U54r-(4FPuz/%L%mHg^wMrj4K6C(T0MJp8Q!xMNL.67$KnAV@]V)d40B9s1hf%;Fia,XUKn6WP!&L!zm%t#_:3^G)s.DBBp)Y@5vIXz~024pBr~?V=R2-$!#J&I~bYu@#hK*nXQ_rOar/SB)05q5gfB@^bi,O/Yf?n@a]2C!I-aa5-7xZKoaueY*!Z/%t2EO2)0B%4400JJ]00KR-1+QaTsPS41fFFPWpa36nvlwo[paRw#Xlr~x8srcFF#rG:5G+9S,NqDp0Sbr!=YoWrcHwhvghaOC5h#ERQ3Bj#2bhopfEvI!6SgUY3f&U[y+!~UNN=&*3lchvW$Zmf2Ekhp0FSVM00]v^p]ayCBZkx=d@*LyL-!4q.Q#*16A3HWUdB9o$H0&QfrLoCF1ZC-xfei-WE,#rj./%lg0/t?kPO!V0M+mc1p&Ee*TFE~hWH3m00qAZ7YJaC-dC#DPUu@.%:hIJKmaU2AaKI&7z:6MPynC/A?.=V06"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block214

namespace DiskCovering.N24.Lower.B16.Profiles.Block215
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl77@]xf.zn^QUF$mgns_f*];4jL+?y0AO_]dJ?(Z#?+C)aJ^o_)Uq(Ry2mkB.&-hD4M81UqBCdc9zF.F~tO%vK8[n;.tRQ@bBmipL!^(6~4uB0zYnY92=DXGH2TTBEUsa3=284V7-:ZWUd-nhl7f/R,a2^j*0kyjECITwxG%lbGnTh]kisUEo:;gpiD8KFrWE1+-001[hUS)%FFM[$0L60qn2[~k*=c~WfHDEZvKvKpBfD;[l0#,mgK*9tdCIFC*7,7W&3_sjjYbx=ugbW_60gnJgfKtW+BP!gi70LlQkTyUAC.hP:=Ld7[0YEoGWxntLphYyO-9U#gU-rov*LVN]U-)byKm!nt-0*u)0N^V87#ElT0Am5o1DpUv7:EGIAOZj#07L+6fHV@;VeA5sVgYDGpO63oVVnQ_!axCRvp=,p01gmN1(E.*6ad3#P%wA?5f)$pFaQC.2(#Ja0RS634=4R00Br%H5CniguSgzv(g&m@P#%~wXaN8lU?/5r06+kqaexh^0AHY"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block215

namespace DiskCovering.N24.Lower.B16.Profiles.Block216
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]xb9EdVK:$=]!hZlY&~oRGMnL/P3JZ__fDDO!tx^]1E^37jy,-%q2NL)I7txSF:Ika.7Uuba0+FBtb%Y0mivWk)n15-lg6IIr11.*j48TPo#gH$6@yE2AhM)[*dQN~VxDh_AIH5%VENKAV]6t]@-GV)f:r^qCi*#fbau=KKxc~qfbw?A/6E1j_AzfieQUnXGizu%?0nruc0H6RZ01pTP1V@Y0*cE^xnxmjAMKnkOF3?c~0H6a0&-^$sH,G~TT=gB]0)zm,EkO#1R6wEt6nOv(z+FLLhysKF5J8YCU.wQX4&VTC1polT1[q_Sf&hv=5Cd!o*uWSi003YDfH%YqFccs#02lyp1Au~H0RRGkD*/nZfC1;;fz]wCAgP0_3Jjte8m$0"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block216

namespace DiskCovering.N24.Lower.B16.Profiles.Block217
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j5)KLpVpSX(LI6Zo-U54r?YPQ/$RAP()BtEGrMbRfD1A=;Yyqm(x,tj:K&G$(w(AHL0Z9NF)XYBonL(%kpaV-R1=r@@lI]gW]017p02+]gn8O$~8YBQ~rT]ST)nfw&p$~u!Sp#qZzy]ykssPZ3YJ,;Tj6:i9aB5&?0M)wjlK~WH4HHlX8Ui2yO%nPPPhl$oYLrWG/*TC9LVjj1(+crk4afih*bE(=(10Wn0AV=+002dp03whP0nZxX0YDvaq5um31A-k#000I6R#;3nanJw&2mq_R3.GzffDOR9pa27BMSWb000_Fg0+.7OM)+rl&j0]$Uj!]%9gctv1XgeW#t@m30Wbly2aNzUlt2S&01XoaxD5luH+6e_8Yb[nphX-153&Gc-C75G060V]2NY^70YD893Q$l"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block217

namespace DiskCovering.N24.Lower.B16.Profiles.Block218
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]xb95XUQ2.tE!hZlXKH:L^L+?/BAOu#a9Y7cr+MwnT9_=Tg8:1kAAb$G*4uA_!F:Y?^fKs]u,C+apQD6~vW*.F3U?)OY0Ly]B127RtabyGFUjQ3@..tR!6bGOR05uZ&e;UcDL-wTR3Mc[.ia-qvT^gOt2:SqwnTYx@A~F~7p2B]9RHDA%003;4L!bua&~=0NM;h~x00IGTtHd1vgg00K1$KlB9dQ5yy8-Eu1pom611.#sQ37(]0YCzSzzh%sm376c&/W3rq99zsv-+VJ2m*ir1uV)Sc!)q4&/CL=L@HBRVtPWrwmO1(5CaSg%:fVr3#KLjZHNF67zGdksDKCn0KyEw*pM/S6:tC+unH3a#(*^5AOjQ:Ac@D;f*/4406+],0^W?GDQpRVf&dH.um*s-oInf-0HD,BSF^8dOaMRw2p^y&)PN)aB~S^hR6-;b+!78jEJ_a?h+7l^7yt+Y0Jj9dC;E*]fLKbPAR_!E8v+1$"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block218

namespace DiskCovering.N24.Lower.B16.Profiles.Block219
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2:/Sm77[8$cO)DdQUFzV!XE%6Gz3;#r4O9W14JiU$RGo#]/f$44N-Ik:j(~jNdOwQF#G%g3!np28e9y=Kt(+Oz?H(K!&nksq#wV4]1,q505xz-16U0babyeN9];MF1/Ind4XO=dPI!,iLW1dmKn9]-U(gXxQrzD#r~@66FL)y7N+;l4un_Yd0xnPn1Vn?/C$NqJs!=Nq/*TDa4SdX30Nj882Dk~?ox!3v2T*H,pxYY&+yDSJKtuor-MfH@X&;YL05$+A2;!w6G62:fN8k!W0_7Y~Z1J[Lo&rPw0Ne^q000^2fX;Jy/n:rz1hfDR(9VDW01LnX+YRBoyf(zRx51R.ehDxIVFD,s2fP3P4+t~hfv5*qKxf7]2yg%%X=CG57(fSr02%;~0bl?w00x9Wig[_:3PUP=2MAEG0e_*$pg?V&Knub/SI!TZ/mjzW0923x4p8L)$?,:4AhL%rkPkQjz~_%0urh!S0dN3K@~8K_z#srNgM0v5k5K6lXP@Yf9QBP5+Z_@b00aOE"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block219

namespace DiskCovering.N24.Lower.B16.Profiles.Block220
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2:/Sm77[8$W+faNQUFzE-ST?L8cwUntx^]gr~?bR/*S/qAO64uKnAGDw:QiOQn~-%u!C=bun0SDAALYlbO35*OM#g]2&.q26%aS*YXU:KLHqC+z-pm/15rb!HGt6^%pf]^=BuYJ06jMmU;2-;[+^E5pRH1hn6INCh/~aK$N&J@m~Oxg78BYC-J)FYW%q!d0:VT95CVXF09SYcKpN8k/:R/^1u&0=!ahN64G6FXNewVyj_RaYpl8r^01EORk])1W7?J[&2nOK.caI@Bf($;nHO2yvj7Q7:ZQuX^LJe?MAUzNR4e0.h759h$s1R2[0pA?C8*)!r0EhuV0X!qHJI7$_PKl8&6Cg*_0M]Vvoao?Mf?,,F5CcFwpa=HV;cxXlzzA:w08-/0ONAeBUm%CzB9H(dkOe^N41gsBLIdys4FJFj$bc+:3dRSJ0D+K=fGE2Q0NUm$02A"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block220

namespace DiskCovering.N24.Lower.B16.Profiles.Block221
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$b^xJfLI71~-V%Fr-nn_gZVQZufGk[SN*@3RdjM*+,5CS[1Mk/X/m6Cjt8TD:z!Z/HH8T(YR6sfaGyrPg@vwH(bO35W)xk8t0ElP+2BG[fcJvoOqyTCt05I;*8mJ4jJ?(h:(*PJ?RbvAMp&tMnvIXz~02=EJ)B&L%Dh?/.F&@XMg6V/,4LMKLFcC(8Bs:6Vr4#&tjDr7KSIorz9y~,yr*KbU8-_42@ys:8?*^-GgTw$35%B-$I]?.+fSuvK1E:J+4uH[b,v9tmc!5rc6a(B01=H)fC/^pX&l&;fWdfTKEyfrMA?/bUHt?s80N(%rA+^dQ07L+7XbmC0(iy[]+5i9s2UGwKArS&7Q=]iXY5*ND0NZ0sRsbgm4aXt@OMpG75COaZP!E7H/l~)B@yoWTgfQX/$4EeuV3LS+r3pJR71$6602h*hv&LY_0FnR!2GAOyg#su*02?Fw04tyoV+_Ey0=uSx5&.Cq1T1S%05T"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block221

namespace DiskCovering.N24.Lower.B16.Profiles.Block222
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$b^)MfLI71_-ST?L?1Q#tgck[PfE/hfN*@3gdjM*+,5CS[1Mk/X/m6Cjt/Ef!0H#0&fqVdK18;pufHWiEdH[q^(J!Gv1W_*]H@R9G)qxbZ0laDe,C+UKDIfz=GY]W=z[6i60j?:,!=xz57%rFq0B),ozy?eTAOIuN]R_(-kdK**gn9UgME$[%kXP2J003#x4yXp;rT_./fE_O%02=qg01aw=Kmb$%Gy_#p1ORXV06-q65P$;+9H6J5PbdN26RtY^Yk(bq1ORJ%dLuw/6aoMPO0+,#HwM4_2JOM3Edh!!Yydz7U;KwdEr1]k07FC+7f1~d0wB/.FbDuF00BS*3)a95hT!G?0kFV%fQvY&=PKquHD)9RS?]MN00jsXeE=*Gs1OE(2nJY:5Mn;LBfNGGQ0xLe0($?YFow.4h_QxEKmhO#01E&C0Kgu$Ku5R-J%9k,A?.P_PT1,J)CL4lqBh33ACLeI00KZFpaL6+,T*[ZL-!8Ey+O7DK$ZX*5DnUZ0K6ax-ovnuz&Cgf0gSy+0T=7T1#JKjfTRKd013Fl$mBo=B%lxoizU(s25b"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block222

namespace DiskCovering.N24.Lower.B16.Profiles.Block223
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]xa)/xnVE^Tl!XE%N@W+NNN*@J[VGaJZEP#9fzy^N[bpT+G:Vud,c#psay%@[m55KSh&-gWWM81UqBCkLOzF.F~mIOt)4eQha)(];-p#T^en122Mfan0p11.*j48TPo0QBF0h:$G+PhlT@RHA/y(U4c[9^=SR00!S7?pI]q5T3aK0_umjVCtO[-n6#Xhyb,t2mlMngeSIpkPU)-09xm45C?J203Wyk5C#AWkOANUfD35tVeJr=K7+t000i400qh;V1pH4aKmz~-umBJMU-rQkBnU8!G6q*5MgRibIj]p..t7NXuR.UMNC.!kOb&18b01U8Cz&ulAOIo(Qh-vtL_CNa%s:h1BQXecd(UC,+yD]O4@kl$Pqg(AQ]-8Xc_e*lA@HL[0w&q,+aduV2!b8AA0ymEGhiEd0Nem.eg^lf0f+$r00-mO2AF?@!Raau[M7#cnFmln4_uS*8wh%cCcvhU1+f62=gxgDG7QI/0]]pB05jB:ZITQ;ADIC0Jiq~/01XVl02M/"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block223

namespace DiskCovering.N24.Lower.B16.Profiles.Block224
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$XD1vQQUFC_!hZlHz4znC51fR405w]rQIJ0R58i+c8UQsj)KH:-C/JK_ga;2P05+&O2ms.fumQR.m.:TP0BLS,-Q*y]cHLnC1YKYe-AT)BD(C:xL.9N)z:=9,eEbF)4FDRDYna0r=ERll155yA8:+;z0ihoN+*ttdN5BT(1$6*ui,70@Kn..eX)qC2J%n%osYLz3(U4cx3-fJSx1WfK8-_420rVcAd@~WwZ$ah)A:sf4gUEM_2#5gQZ&08O=!^jg2:E~:F8_~D6oyCyd.S;CN+1+~U-r2Z01Si!y+=b.0fGPl,~hP.ASRd/1vEfz0?oxH6O]oZOF#u+!Qub_L@Odhz(dpkCwOm-:Hs@7pfpB+ZjBHF-u.4,a1Mw8;f=VF1V9P@fRF,+6aWKvpfkdOJZ22hfZrK^fTH+=2%rK-ZQ-NW0p0)rqeyp,#qiS?z43fDhL[]#9l#QPU-_V~m4hG+2n[a1fB~ZEkTgI!5z&Nw02"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block224

namespace DiskCovering.N24.Lower.B16.Profiles.Block225
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$b^)MfLI71_-ST?L@k/gc$QKbG03[n6N*@2$Km!i7LChe!5%2,E(U3p~KK+0VfDKWQCG-pRiZlRf[GWp]up*Y[H-q6VtROmIBmipLVf*j_7eEH4HE/hqSO~HJ4=uwyuLBqWF=K]V5fTyeC$Nt])hM61fB+3Th~fa-0C.27fSuvK.FEklC-[41,v9u1@A~^1X#_6a#u]Sy00NfSKo8iy!~6h$01+,xfS(b]8sqS501?S%z&hci04V;,=M4eP^A7E&A:aXu!Ttn9yae;QgMa_qdq5gML-zp[j,mbldgE+pfZPB=7,$.7!QvtSfG?,4H%I@zfCE4r2XFu,7$U$VzQ8~Y0jmI5pb!@a0pI_E003C9"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block225

namespace DiskCovering.N24.Lower.B16.Profiles.Block226
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:fC37~0tAKx5)KLpHXIrjFhpi#MF2EHMymUGeem%7WDxn75kiUpQ2w9-02y@v2QYxrhrk8ZMnM2*^Mmbc05L]D+_^)7rDy/cu!CU$un2o=2(ds/z^5dED$oIiq6Yc[U[Y1=KYjxV27nAmF:p/%7!3jdvH]/&fD6C4)B%AH0niA#8brQ=&/FREDnPEUvEn5m]lPtjPu8hL%vaHnKmZ2Z[ygO$VR(/MH-H$bsDJ/KzyN=UzYBbT0DuQDhwy-F0]]SkAOQog00IC2H?cxevJe]rU$Xo!]_M(5fCvT.0099AKm,5]0ulgVzzjGF00-v:i+qS00~ir*pbQ[@AhbYAfDD+VPyx?)!3qWw6#!5G0k]r/9]:TN0:BI)0RV@N=&?Dw2n~TBoB^*U001"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block226

namespace DiskCovering.N24.Lower.B16.Profiles.Block227
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$WL6v+K:$/]ctrp,,Ija%K8%6=r4Q)=]QwzS11QKJ,C+ix3J;L7OvCTspcg-_02vf00AhgIgP1]lL*N5yx;nJj#ksy.0HkODv-.h-Tnx$!5k[Ov6%aSjD*]WnApQ6Zuw4Kd0Ax@.0hkR000*Sh7RP_47xx7AK^flhvoT*rrXoCq8-_42-AMgo0HGi8C.6p62CxW#2EYsefH5!yMgms~VH5yRzzYBuN.az,8V~@MfG_eK2mynO*anydV2?+mH.~?J6o4Iw7zG6a-0:;?Jiq~j=DiMCdI3jp0ANS:kKpYYrH_)#00t0Xz!(5hL5l!=0A4=/C2zq"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block227

namespace DiskCovering.N24.Lower.B16.Profiles.Block228
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77[8$RAw9+G5^zXctrpt]gqOCAb:P!e83c/D?#KV1Mffvr~t(o#kW]N-0g!-1_0(q1w-)%u^NhcgXc?Ez,R!(0_Fy_FrY*r05nQ~FlY)u0l9EZt3XAH8UQg5$1#k6-7JGo0j2-j4b=[.0Kk[k;ks;KCEx:Z5E@6m0NSAD2iS:tuNMKPqJRurfH0T]d!RH573),=nTYgc=QGw4-GV+UkN?RuUV=Yxln^f;04W75pa4J-AAl4LIT#8M0SEvn0tFxtU]U_R4VnS/ATj^EgaFti3IIj^fP4WMY5?7$0~Fu[0CeP"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block228

namespace DiskCovering.N24.Lower.B16.Profiles.Block229
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$b#=#YF#tto=P[02#-GjvL,z[Y5Cc_JT^gKmH%37KK:PLp4FDNNG9~mV%mR[Cm@TX(,~(!dFcCycZf_;k6p8:btRTD~ECMdu!_q8P13(5$47eNCGXWHUiy$5V@yF7c!k[Qi9+N-71@V$5-_j?Mz!-DXBh1D8ynIjOe&C+ME9+FE02*k:LBY8IurbE45_*Qtunj:+k-/dfpcL7FZGm8-QvpK&flLJe3pfHO6af1[0EIv)03yJqrYe9l1R)3y00jsH)WA=62Z#b8NB_k.Kne&HfG99u01-)%3Pc28wg93K2nOl@kOGJy0g"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block229

namespace DiskCovering.N24.Lower.B16.Profiles.Block230
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77[8$Wo8?2G5^zY=P@~+]DoNYpym)+L*@(!U.@8N(U3p~58l8ApaT;SEzR/.1tNe9b%X~9Lck*1n1A&Fg3tkp1]VV^?aN2rZUsaG0^]VB3[joyP5c&s0st]?,~$*9zqqmmU[xOT0T&ejm(ZZP6i=;51$2D=b:R]Ay_:.%FY8pIW+&*#0Mj8Jjt$5FK;eeYXn+h6f&l/48UX+TfS;3m90Gw80Z51hz$g()2f%.qU.w98f-7My5M.y2SOS9q(KrJG6,&Tg38P*DOaNiPmH:rn7-pk.6HJo-05BEc07"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block230

namespace DiskCovering.N24.Lower.B16.Profiles.Block231
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$RAw9+G5^wWxI+Ll]v%NQ%s+A]0cZfk0_(/s)hK,+w15U[l^jrP0uuND0W=R~83XUI!Ds,*0_FF_LIF!48*Z;HpeR=bP+Ejo0K(vAUVw@ohTv2]-4qd10AfM&q0;ZrXb/I2IY1b^3J;H2+!NSHUbRXmn2$z5-]HN8000_OSRlc.fGiYa+fi=.fG8#a0E&QVfG8Po0E&QV-0y(P01QV"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block231

namespace DiskCovering.N24.Lower.B16.Profiles.Block232
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$RAw9+G5^AGxI+Lm]&Y,ykUsG!DnJNPF*6U[6%Y~t/:QnG3^6T@J?.K&Kn5fqE(x~/fe;TU07;MD0B($e0#G+B0~Xz3rUGD~fkFd70gHlZ+5m[9kO7E%7X.Xdfg~UUkTw7=0B!xnpbQCoR2-$#B3_R,pvi%v0f;8,y#W+Z3v+zIpbS@M4R^ObNQx9tMnPOaLOGa?gs0-EqJ6.V02*slD8ab?00F;*"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block232

namespace DiskCovering.N24.Lower.B16.Profiles.Block233
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77[8$R8$,qLI5*WxJ:].w@y%@wMrjK02m@Hs5yiigueh1O&J6LK:zFjG5^3~VQz1jfKoI7+pHi?3KjtdCSmueWd/Y7fDA4M3(yfpklYH0d.GK0fDA_KiXAo#27v$/q^?b7fo1:)I7PA++!NSJKDA0On6E_bfB+3S+!dhQ005N"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block233

namespace DiskCovering.N24.Lower.B16.Profiles.Block234
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$R8.=rA?.~Gctrq34ju2ji;^gKRH5/g;;47C0L2*tiI]%qAo.V%aB2WC0K(v#3=8x=$RGls.$w;9tRN_^BmiRD8WLb86HEpWB!CQDA=yhiybVAG02qoL0gMSD2QY(FAAk;l)WEJng_J@9fKreF)@~Yhg__@9fQpa,y_?fGxF=iTy/s(CF&:P9qTGbD+.*WLz;:AI001"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block234

namespace DiskCovering.N24.Lower.B16.Profiles.Block235
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨964, "0RdA(1?==d77[8$L[54KG5^wF/qUh2@s39rr4ON.d4MTeVvK;F)(^8Bf&ejX%s-pSKu7;=0Ak/&RKOc#Kn5fq7X-G+0TUnt0_%YQ3F!r(q(BBPB:,VSe;~z70!yp@0Dx[)3T44PFoAf-Mt_=HL2YW3Ow3D0K=3A7y5OF^6Mz5#C,-J+00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=321 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block235

namespace DiskCovering.N24.Lower.B16.Profiles.Block236
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$RZ^=rBmhH1=RtBJxtIUpD1S?s-0gNG00Pj1lm,Mi4dMdc5db2P00DTYr~;7m1/!XadjV@!J%ly]?JK,rWoVlVZwV&cZVXaQMXl=-LJ6xbt8#6=eI1CkJ-^t~s$y,yeHlo#(.SDFHsGGbgj&=p?D-h+t-l&2s!/ci006WV0mK0cGyqoCL-*%Y00rWp3%~~u00&sO1bYE&03u~2fB:dqMH0YLhrkQz..JvA4*viZQpk)x0103K"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block236

namespace DiskCovering.N24.Lower.B16.Profiles.Block237
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(3Ihtq8Ws[[MN/IcB:,eJ=P_YDwGEfyN*~S-cmQs,j0@Kyd-o1#6#%plBLDy^;ks:]#b6eX2oB%]0bx*cS?@9giZTcT3qoKDG6(fwG4KJpnFFvsLGS?%O?gVTxfZvu1qddr)~(66lJs?W1otMQ)~SiN67*#v6HJGiq_zgfG7)Q3L(Iu~WWgciD4PrOtrH5:-UwFP6l4/?@Xa5=VGqDr3-%FW7X;5Tzy,p.,~bM;00r0r0w=6x76YJIRqKF-6EPG(TqFcYCYYW8MPWz)0ap=H0F(kg*Z=?6qA:U)072&]0I"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block237

namespace DiskCovering.N24.Lower.B16.Profiles.Block238
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$Rbw0)G5^wG=P[04cR!ltls_N600aGM00rfXpezJX3rARLa1n(,AOHp:7#J)D01@sv3[7KA#gH!mPzA-Pn(z@=A:0$(DIZ#.JkXb-6WE$$TBRY_m!lycendRX1ojf,7v]-A6]/A,cNtnHlUu;@1UrKimm_+YVKWi+hj37W#C:YqG*VuUTs(j,fC~$N!YIfg0_[+ZA@C^D3?Kq8A@6b~4?p=WWCHjAxg;fRA^M3:ETRwxqyS)6B^r/W9%@IvX#*etg+Krw3=8ODfG]wmqyivRQUK4wC=/-J0;?A~zyMd#6c~jCfCLbIhyei.0v4bP00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block238

namespace DiskCovering.N24.Lower.B16.Profiles.Block239
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$Ra6[rBLGB1=Rv^DvTfwyHL6hlm@T)4-0.bnum#^)4O]@$2I$Bj3&C5!G6&UQM(@c-%6@B.2-KlU7mEOjFc&_oimYH=M;!!ifCB:n]?H07$bA7cxL/zlXsuF,i*c2rf,Srxib.l3y=D-lO/Zb7Aets(w.6pW(b$t(xi*SNOhvdSqbVk_WW3OixF=kTCbddM%#WiXavnsy:w.d,EC9G-kQD&Hz(*GVg8(B10[XuYU-=Yh1t;qu7X%b6Fc$zY-0vYz5CYq.MinUvfHFV=1&jbt0SG[11(X-n5D8F30TTckAORPYYx5vG1wv&A5QKUlAoxTi00F3"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block239

namespace DiskCovering.N24.Lower.B16.Profiles.Block240
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$RAw9+BLG80@(cFT;$=gFN*@fRDggSmcYrV-3WJzIBn3bhAb/I%Dgd~neAWQG02iYm#ld7B,~#sRun3=o6aWEuabybtC-=1HFfarZVQ0&LGAz)K;g]KgO^4RpGb8B8VIs(jOM,g^iwpB)5en5PBs+^)WDxD)1_P#G*7gW=iM5v^C@xaJwQfVWkE5^RC%F^AwM-]_z=sTP0Kh%~fB/ygz()Wsg8)Z[0[XuY,~tE$1ZZ3W7X-WW$NGXiH]b&d0Jy.V05BLR0%X@gli,_,gd2ba5u7D/-]ZHB0.ahe2f(=3hlmWa0l5PJZ~$8(0-a"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block240

namespace DiskCovering.N24.Lower.B16.Profiles.Block241
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$WkwttBLG80=Q(mA#-cO$ls/j,/m5QHEC9ejdNK$B=KNvqf%8_bd-ngIzJ&#l4_c5A!oVVe2rkeC0,-cI9k3#p76Y&V(6/^t2B/U4H3jQh2qF@Pt-lx-?mZoJ;nOl:QxNV6/*ms4GCpWe;g]KgO^4RpW:4tI2@GUpToc$!SYMkWh*qgYA:3tXAct/WF,Z[kx3ELF#-mzEU.JnjF8~G?pce_OEC:-=5Jt&:xKaSP0O_V2zyR%wU__IUjVvuI6Bq&DCIL8rj3=x.gP2WhT-&gdmIC,d06bt]hyiF.aR4R/0n$VRs~A6ER3KbIf[RuS0A%)"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block241

namespace DiskCovering.N24.Lower.B16.Profiles.Block242
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Op1k77[8$RYV-cG5_OX=P[01UnxD$L,z3szz0?TWDl7~LGS@8TXlpMkq5vBA[+k;W*:T:#y$W#iWPAOA[gHL7o~up=Et$?n!]BA*pvZu0AiN[5Wr3VT#v2n#LP$5JA#A~BkNY/qLTD:;g]QokF8S:XiL$Q*q1UMr6JrCqahz!L@ExwY;cxpN+scbR*7P==RA+IiZTdxR^Y91EJ%PZ@7my/ATAdKD3ArD03r~ALVzKakP3.m0boc/UXT]cfNlT)(,#4FOb22:bN~U0w1Ff6jQ_R5.&Da5*#IOUunUd:c0dUdL.BT^0?(e-IFJH]kYdKgC;GCI1-dE^L;8(uwl/hYm7)MzLNr(l1Yv+,5F7#[K#2qv5CaGSFn~x/0AQE^d@i_d5up(Zz%USFK/NgZkbnrv8c5Or*boE?0SJ)65DEkb0IC$"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block242
