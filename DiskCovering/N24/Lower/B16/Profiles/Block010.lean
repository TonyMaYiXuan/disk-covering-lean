module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block405
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RYe:cBLGuGaF+lyenU;2.[8@MQ~~m!)hK-Haqt1U0$c%*19W5%1^Y,W83X3HDEI)~w:Qim3O)cf7z//q07*rF2oMPX0eH6S76BkCKdS+:@yF9=D4,u8J?(iq%K*9v(2o!o*otJlr6JrC(U6-3B3=/ku%8JpHbl55R*0~@=RA+I3Ni;GJA)LFlWThfOvKvD+!P:)n@9Oaibv7d.U&F^F%ICKjHKGtL]I_710YtZTmgWnC=un6fRY#ig_]?yB%-7DAO_DI2Y^Q^Fa.zZ0:D6Dgazz;87d$P4+LPQ!~qyU:~T-H04^aMmv]zvGnPu/0J2B]BUmKhI1CyAx7Y!hO(kH+D1qq=0BTx"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block405

namespace DiskCovering.N24.Lower.B16.Profiles.Block406
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RaP4sBLG80=RwjT=,NNdN*@[ed-spX4q*Y1N5BT?MNkWY319]Q4bhN57lMy~WDn_VgWv-nZf_;j3O)cgBY*)Ph5$(b1p1&z2JO1SHbF.gVfB8]Y5*)IyMdWNL/o=,lWsD!DI&Lo@6fHJRhJ?xHsGNI#9Gz4?in:K@aYJzsfo7)?kpK_OqZGw+k$%$5o/VW%*gsOK@%o%iwpB)SPIoB@7KwmY[?ye83fP)$$%~e0KgD0764o%M+*Ru03!v!5kv*EU[K&7-UESA2:h=D0$:-h0?vXgSP3Agd=cltfV:z1N3a&m2LKAD1#&n:5dbVeaS#l@F:C[sNV=^aGma5p0IEm.vY-aX12$^0uTX7Z04l"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block406

namespace DiskCovering.N24.Lower.B16.Profiles.Block407
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RYe?dBLGuG=RtBIjQ.zUQisvbE,ELjf&fZ=d-o5Y)&Uq48:1k6AVePk0B+l;0T:i~GY]$Q0#E?A19t+V3!sDGR0Y7O@o=Qed-o4iI*t#FJ?(iq7J^A6$ov2oCFD!Y1oji*FU?q[D?#K?;lQDQBDaK)2zLf4mnPQs-GqOn+SR!ZQa+BvA[%hwh.60]WhU0Cmzojuf@o86YgD8/3+gfxl:k=:0c,$W1sMb^7Ycw_fC~h[Er/1a37DE7E)=aPKt]*@SR;;rpuLg+-8X;B0c.J)$?f(@fUb~n0=y?kynu4dfTjQdmJ2143IL+ar2q@O%2onAT%[~R4[CMolmM(;000W"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block407

namespace DiskCovering.N24.Lower.B16.Profiles.Block408
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77[8$Wm6m)G5^zH=RwjTHa~UYQ2x+C-0txCYM/~*d-o7)ssVEp00E8&1@J;v1dgi476BLlWCOqh0d]^J00*vA!UF*y0[?oKzcx*PTBQ;k.10kb+jvP97U0Ds$ok&FP/ak[YTS!(evZU@dy]CSRK#0;?kpOKnJ+XW@9lpzsYtg3/*UObB3=/k0cHs/6WBvk1%:_y6l4)Vyi5Uh00uZf5;BS$02q0I3^ItU03Nw-7+3_XB#%pwkO2e$aG^9mV0nmufCA^R0s$dJU_!J@0NDW8Kmp]i5lWXX-7Kt62;haz#DF*-*hD_C0UW3Th/;x$2dfzJ2m/EV04QMwM/2kX3kW0)P/J6i4kaM~1Rjn-0KqT.CI;]wNDvGH5&$s(1RyCGiGWBzNC4g/3uIt/OaTJ[0O"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block408

namespace DiskCovering.N24.Lower.B16.Profiles.Block409
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@TPn77[8$Wm6m)G5^zH=RwjTF(z?0Q2wkzU-_lkAb:R?9];Mps]mfb4bhN3ATket0lri92+UFN00SJb3.d)b2[yEO00TXE$OZyn1_y&Ket?k%q.)UXf@sx@:r_*BBlKk:mzgg#1okF~)~QIhN9f2$4.cS:3,e?z6]/A-ZZfn=MYn]JNi.QAutm5rS#mzN+!P;2xmvd(p28jgyD^FU0edI@DgkpWfUrP_*i6KD1aSZbKmZuw07+mMiI6JB0B4i^$$&/y0hO5m0M^Ud0M1Z2P6VYOl!O9[C.wR$6acXRfCNbCCIDbWF)#!I$@RjP0vL!D!Ei8$4TJz7ED!^=l:op%2H*f9Xb;vs4R;SMKobH!5CJJ,0Dv$,lPp37g%.!(10fI!3JQlH"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block409

namespace DiskCovering.N24.Lower.B16.Profiles.Block410
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77[8$Wi%WbBLGxI=P_YDWU~XuL*^hMfDP8Em@YUn,~(!dxCS7=17HD/2I$Bj3@*v$G6(f/QSbq_,FUbj6np;~F&6.K-3NP5AKY010yh9)b]K#%p5!;J)iE~U]TWGm/0nX0J&0l.s#0yi[Z5yr$cLGc&5*)FsYE.4%Fzr~,V#l;F,Ac)HsHl1$$H+wOvJrqxF^skUbSvbQa;vxkDwUT].tTw1-7]#62ib4zzIVDpkxG)0Ael#U-sn@z:?FB!vK4Q20;H)hy.]_fC3q!D*!Mg6c7P#2uJ]Rij+VT0PYG3Bq7IyLIHTgRJ5]EEFcAPJk/2ZfCG6T0?DH1KI$k?ZV1ANoEC9@n8HB&07E1M00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block410

namespace DiskCovering.N24.Lower.B16.Profiles.Block411
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$Rbw0)G5^zH=P_YDF#r$Yq5V*SfClSSK:%vTJ?(jHR]+I~8:1k7KxH2Q192~*5*VZ4=CF%hP-&;lSx?PpJ?6qV3.e+o8E$Ww1]&ZJe+eOA@a=Ovsff1(/*madnGZB2J&Ca&s!_b%dNL99.U[EK[Lb$9)hL?V8CoWa+rmh.nkdL3BHS3HxgT5DiI^V9w*;3$N7k*#uox)pToc$sKp19!Wxz3I5/DS86aZa@0frDsU-@rM##]%c4_M$..?n@jF[_Fe00~7U1OWjFvXT%9U-qS_83ge@040!s2w-LF05BjPNCd(OR]-tT0Vc!*k[N?fh/4#~QWyciWI!ko2rB:]polHP,Xx%-XAHZb5E+2p"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block411

namespace DiskCovering.N24.Lower.B16.Profiles.Block412
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77[8$RW%$MG5_OW=RtBIUnbelhs:e_Kpd=7WDo2Gqu:K]w(AHC#UB70j:[a$%s#6CAou]:%tp8$iar20W0wM*z+nIYRbvAO&t3vcfS3RPe]p0FmrMfo5X4K&q_zgfG7)Q3OU%gn$YCYqq8/CKXof3P2[1cSqad4aaAJ_eEpK3(n2T9*1qdOD)~(66k=R*V3GPFpty2;jBk0OSvw*/gg!,Th1@i,A69B!01a/TeR0L+I0bxOSE(r+oasv5)3qSx2V*n(u0K~[[fB,YffMmcUNdPd+kN^Hs1BwMCfFua8K9~T^6lRD31w_?yIRY?S(Z~RbvZA60Wk.52hDwiR3t^F53b3Le3M4bd00/%n/&/C/MgTyA4hTGw1i54&:LLL]0SCaw"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block412

namespace DiskCovering.N24.Lower.B16.Profiles.Block413
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RW%$MG5^zH=RtBI,K@%QsYCj6GS;H.m@T=d05HmfxPX;+H5mi_7@z@&WDly~qu:K],FUbR7.:S3mH,FeumPI=zqqmiV~:Ch8fE_y%*gqGVI^~CtAcw7ZWrdsnk!VIBHU$YAd7DaVv/a1Z(xgXHnQaXMYt$IVt%!5[Y9hr@a/!5sff1(/*mylnJ+XW@9lpzsYtg3sK[&&$(sOW0WX-VDS%,B0#%p+pAZ)r1gi-]007S=0h0iZjDavR15Bt16#&V2Dl0CH5KI7zfOrVmbrAre5+cAe$N.Lz0HFW?FbtI!xX/NM2xNi$08D_a0Kx#GQ4nB^q#zI_09K@05:!e-wn+#:NMj=*DIow6Zx8[R6akB1(x69VAp!sd4&Wn&Fo,(;Kr^3%2=a4%"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block413

namespace DiskCovering.N24.Lower.B16.Profiles.Block414
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$R$;3)GXPUX-XeR09Gc$ZFoEk(zy]R?QisykUjQ4eOaL;_Zj6Een4Nq8K:4r%z5q8yzJ&wKFMtii763~V0h~Y;=Fsu(D^39nkm,Q:5RiwWL%1ioQeL%8[JoR+MG?UvknRcWke97e]$=kbN2Gp4B3u*LL^9*&Ne.&H83a3c!HP(Q?_T[_iF(VDC@xaJwQfVWokwC[RH7~cumeIX!oUL_38KIW&.TRbBES.u2195Azz?ccpa38-z]Su6C_[1=2mxyvj9?i$R)z!sPy(+2jJ7aQP]2SDtw2B%V=8Dl0b&Fl07e:!;L,DLgfE0u03Cxy5]Luh3EBWgbihL(0mc9eJ$8yJV6)H&SAvKR5u6A26HvfF08GF=002wU"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block414

namespace DiskCovering.N24.Lower.B16.Profiles.Block415
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RYe:cBLGxH=RtBHjRm]UQits4GA.]r1OaP+d-oPB*a0vc4x/D?AhQpE06N:OfR+qC)xb&%06JzL:j%m]zz19na2P:HKmY:~#gIM%a0UVWU-[i]iFuhH!h9sWvRdGtD3?u#S^y6r!bo/+1_P/m*7gW=iM5v^P/Z*QYTSo#A4g(si3s]BcLet(Cf2Elni2G6#7oSVJA!):6KhnY2n;z+WS0P7Fad,BWCa,nKp6]w62J=v0Q;9O1?^5)7;PkENPsRB0K[CIzyN](fmoOT$WR230AN_G2PE,Q(wK0d0Wkm)5z:TQxfKF6iXaxaP$U402!Ka%AO_h(1W^xueIUu0HpdhP0z[435LQ;f08#=AN[MH603"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block415

namespace DiskCovering.N24.Lower.B16.Profiles.Block416
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$Wi_idG5_OX=P[01]F%Mwm@YF:kOB&WRH6Ht:)-4$EpP=]38Nr=F/H/)$R9PptKb4;OXyHM8GHat%VGqp2iq@JG6G]R?D+R@0h/xdtOx=#/J^o^%isc5q&ft!WF@lV4:Kq9M_&uwOI#D!67at?Bs+^)WDxD)3]p!Jt;Ur)CDvS*$ae(=:[T@I])$iNdy:S2RKz/i?kpUMnGZB4@9cjis0.eb!nH~zFv=?3fR=XE%m9;j3ygr0gv;8bWt0L]0LiTY#z1_.0j5+0U-&m-);ftY1jb^pU.syZSBXGmt[;S%bc6y!0dpV(C/wA,z$zeY97$3GK+up10_/va6hK@Km6nzit&?6OD2xLFvZ4;K77+kZC8P^EpnMbo2r)pA2nd5x0776o)l2~e1QLNX.iG.G0Kip%xUh@*5Ck_^gM#37YDA@0Ap#P:EHo30P]5E72mrwZfgm6R4$=0VFb5$~NdyG4%Zm!iamx#e3.d)OK[anH0^5u^MGzDO04kM"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block416

namespace DiskCovering.N24.Lower.B16.Profiles.Block417
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RW/+NBLGxH=P_YDVXoK5Q2DH1U-_lkAb.=+9];Mp?_sR*x,tj#24V044cm2uC4&!ua1w&x8.~gI0p%Y62I7Sj7(qwCcmn_&P-&;$0H?_t0LWw!7X==KlJNo]7;78un]ZEZQY~tjd7&:x3[9K0O_HnqAr[etJj^D)h7uk[A:n:(h+;%$l5NITib!@wy=GAQEoI2HAciJlw.g:aQP@)G!ao3GGy343K]NnkU.[pqG6)Q?fEWsZED$DT0F)O2Wq;T*09+@BfPlr30f3+ZAp%b=0g#]xE&#wxlotUkfEUaF-;mOM697yRxPmxagg@&(rNxD%53&GF9^3DX(jX$zkbowVmPi3K&:bKF)*%qD07E@iJA@9tDglflQScGIA:0NaH6f1"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block417

namespace DiskCovering.N24.Lower.B16.Profiles.Block418
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$R%9C*A?/oH-XeR0ab-1%%nwk302]YAls-/3@yFB%t?mq7bYu@#h~wY[1Ny)T@yFA*y21l6hrkByNpKR-hwiuu9];Mf12Tc,qu:K~gt!bS2f^nZuL7+u5b?/)3GPD=ty2;jL(!C%eq]b/1ok1s)~QLiA;V0UKO%oK3G5=%FU?qd.10iwJ9tSpHsHl1$$H+wOvJrqxF^skUbSvbDGx@t5cCEL453/3a0U]f1kwbtfMkUkB^sTVCKA95z!K;j5=ZH609[Z#(m,Mn0U-~]f*?Vm0AVHpN[NkuI#~eqFd*Sd0^LcBfCl)ux;U.pU/j:;6ag$kVG$q,C.Ow77Jx#+2q*%l0?6V%-cyH^6hH*x2qFSzfDk^&f&k!!AW^3v0D%A)Vh^Pt0zu-dFaWNS0CF"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block418

namespace DiskCovering.N24.Lower.B16.Profiles.Block419
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$Mr0fsG5_LV-XeR0xzT3gK:egZG5]^^d6.0I1X1t,1;~kzhtWsC02i%N0Kml[s]p:sfD6b!7]Kxm,~#,]U:#V4&-SMbFfcp;fFiY4a?NpA2@OIr@ZC2S$cPIEVqL*K8Ax=iC,XvW*oq@br6t=G(U6B)B7ZX[/E#yi%Fz_V,V#f/Ax1$imvCZ^avg7A37CgjyMlxf5bIXtXr$UZKwuIRJun5?0?pv)0A9!gR-fft0Z-^lz+Yqrg+N^uz!oGO1?NNlm.1pJ0by@vUKlk%00EBh0^o&Qlt5fyiU1SNv-$yAc=P0OxZywt!T;F7s09Q7KnZpj0GxnySRld(gbh,^4h%#(0e~1led-U%5M#yxkAWV]MWTpB4CNO~tO!4XApj?K4FV.r1b[4A0s%g"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block419

namespace DiskCovering.N24.Lower.B16.Profiles.Block420
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$XL1_GG5_On!hZlX;Prf4ht3KD02]4RfG]Rs2QY#6RRCO70Pg[H7aB4MfG,t5(U3oN=,Ki5cI(B!WUJr.1b@fMJ#Y*_+xv;kAu]*;0g+q/3]pdwTi7M-L#(+ECGH9ku=73eIw:EcUf[bOkoBr!ni2Xk#D6k:@XPGKhpkeQ%#YEKBl#2j-GV)gh551;iq$BG@ZeCtm$!tH3.#qj02mEGpa3LG-3J3&(*Q;[GZ5kel)#S:5dZ)frT]Py0VGf)tpH;HlHjlyixf0ai~-~v0B__=0CoxlqlS$JfGxmFV_$~#yew$p4iFlQlmaaP0U]7KT:/C,ppgg#wlr9.E+7Yr2T+xO41jB5MhkNQ3wp:9AR)5=0%$,Q2ZSUf8+SD=0==J1FbB98ez?d.hg3B%r)mIj/!djH3043Xt[r[y5I~4Vp~6MF2be@e5Cp;i0F+.]0E6"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block420

namespace DiskCovering.N24.Lower.B16.Profiles.Block421
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$R%09*G5_LW-XeR0T$-[1VFS]jfDNh+r4QyTz5q8[mjGl/,5CS]5i.Ayf%9Agd-o5YeF@JaUjQ44D_azC;:B%j-7R_iR@6JE$)y44VjaOfGLrSGpUnt*VrY,dl!tInjD):vC,X8M!aXDM*)rgsS^,B$!bo/+D99n(;hH~)m#yp&%uCi:!9ody?]a9nNP0UGO=J?@WJPL_0AN)BR]..nBv/6[0#I22YXD$Z/vV-21Kw8wcz~e*QBh$jAOu,iLn#12AQlJ$lz-=]0S1*2*$=GO0?tBn5p1ra06,ud2oVA*z-J*u1cCrCB@JOd03iS]APoYhNHxN-rU2l85CJ%fD1ew1jR*n)3Cn?Y001)6L:s]lfItulC-[_qWCD2M06?eo0tgrZ00Q2K"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block421

namespace DiskCovering.N24.Lower.B16.Profiles.Block422
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RaP7tA?/oH=S9*XVX*hdQ2v,,zyfuuAb:T(9]:_h?;)!&Ix+].8d2~83EOpqBqEQ1U/h-5Co:P,1IRuA3EU0qQ/*T600uJPAUp(s3/]i]22e)e.[6#+Kn0SZlXF5HVrYrEl#6grjD):v6LT?ivS:,UD4T[(S^*Cs!brCn1_P=n*7gXuCF;FrLJ6W~t8y*DdOH&J@a=Ousff1(D9TILu#a#TjDEN$$RdCXNCAW:0^.b;Q~[9L2;&8Cs04Jdyea_RIRLPrz!wCB0~rB)1Of-E0-pgEl%NSI0g^).(*R*Izzm7vo^a+4OE9nia0V1d0i0RIU4S8wI1mY(fdDw7FbIYLXhMLV4yOnY5LO-O01*L%4iEtXQUPo*0aI"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block422

namespace DiskCovering.N24.Lower.B16.Profiles.Block423
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$R5ctLG5_OX@(cFT#-6VFwMri^0hYL)$RGn-hrkBt:fji$19W5$P.*4]0NhLH305%pU-&oIs5yimjy;c3X@x?q1NoT%nE/g~[PKvhwYk1v:^yW$$cr!:@7mYE&5+jwsYE.4%Fzr~,V#l;F,Ac)HsHl1$ok&FP/Xz0YTTP_UXH^l5)$,MZVB!~kF8S?XiL$Q#6@7F+k$%#BkNS8nUeHmV3A_+428fLt?mb/NfrRXJV0C?0_Li&u!2yC88x5[$PdFHG^GUO05Zw^%mAFsn9P8h0W]433xLYZVPQZFqQa2rrA34h5dc_mjwS%7cpwxwBFe_:jVvJmF6f8_kP7TThJbqL1BMNeoN%nPwg[kRf$(5AAjScbAR,Jz0$G6QqF=Lp!xRI8AqW7:fEWm%mlhF(FaR]q0uSMY1bHY-5BJ1CIA.P0@vE3t0,QntVn75401"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block423

namespace DiskCovering.N24.Lower.B16.Profiles.Block424
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$Rbw0)BLGxH=P_YDTP+FU2msI?fC0KPsYB,BkAMx./*S.@8Hd0IH*MAsmJB[sz)A~%Ze^_.2b6pO8-TTAVFe!m-0y)8LChe10,y@p10j$?Tour[2i?#PmRp.Vs$y-cy%^Wg?C9MhC$SDAwMtF6m!lyTendRX6WB+jzcxc$jI9vxZQ&%@Llk5a6K)JrE/8?EF*6ZsHsGNI#9Gz4?ip1q;n4q1ATzEBQiyDSa0WoF%&,Fi-3a^tBES,Y1_v_%vLFkE05A^3.?V7h0VE(v34k&bC56BkfD(e:e8:qQFo.CR3vqdI023vE3zpI105O?_un6x1rG)=tLlgiV5DwZ]7Q(]vOaw6iSU?7]F@.m=0PV#fkOFQYk?qhvtcU:LQ1[$D0Rfc"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block424

namespace DiskCovering.N24.Lower.B16.Profiles.Block425
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$R%09*G5_OX-XeQ~8UibihwSPFfC-Tqz!@(&jDi5Qj/lgUeAodofC,_=tRS-5z5piMmjNw^]nr60=BuS0GbkQaz5pd~mjQ)_-g$el0.D(/00Y-rWhKBsKbjEqiE$s9QXRoPG7^NwpUlX52/tH0$!mgpqFxu~XqGEf2@f8N7?IhPTi7Aom#n!j2qlS@t-lx-/.G^=ArD0%-GX2MO4TtA0AZj8U-r[~MnMb!Wxz6F7,c]ih!X]X?]fH-0Ku36c2Hs!0f.Ba8DJin2ca+$WWX;D7i9n#0QKcSFCY*AEH5oAbcg@qfC%v!E+@yY3Ikp(.Uj=pP9gx~0W(Me08K0)6+mSK06@$(VF)sUN;[VR4Uz~z#6a)_HxPg+1p=##P%RXq1)x9(5N!xk0HT1,0t?NW0JybaLI5P_3:ORq1URsh06nl(03"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block425

namespace DiskCovering.N24.Lower.B16.Profiles.Block426
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$MPwWrGXO(GaF1X!Tt$j,n0(A2aIgUB*8,vd=KNvq1FKY@2kfKZ@yFoMSOxMZ06Ibazk$d-,~+A+U:!(.Pyhw##gH5XKnqFz32+gK2p.3j1.6oz=Dd47QIJ3ap*4U;i2TU-cLeqzA/ar$%*nK50!QRWAj16FNp~4q6p&lOdjz^KI;IsjAb;E7w.X*Z(b$Jtkefv&xF=*)4z)~6fV[tA-GV)eFAxSIL.=i51-^#ZU-=!lxe77~0]JQcDgyB)0=6X+a)5T20?-ZaU-wmS-EfnB1y_.G2?7Ev$?vizq8%y6fEomNL.69N%f,U?TmiQiSpZWQkQbf+ZvriGv/I0f0F/xC00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block426

namespace DiskCovering.N24.Lower.B16.Profiles.Block427
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RaG1sBmhG+=Q(mAueWOEN*~M.Z~$(#qab_Cq#pnqaWA1kz=y*-0f4Xw9KsF2Dgd_tG8h3Qf&k0@d-o5Y7XZW.H0puuZEkOvcocj90VOX3.Uk-RI_vMElTk@fVk;4s8A!FNBj$wt:[fB$sYtE~?kgE^$d8$m]Mj,~wMr(!.10kM6_%*hl3@+cutjiUthpAqcLfM00b#%]6WC2qF#&U2%ta6uXaFt*0e~QmumOOq5.&yXm-)g^SX/:s0Vpm441kgtFonRB03=QoPh16100L9"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block427

namespace DiskCovering.N24.Lower.B16.Profiles.Block428
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RaP7tBLG80aF.],]7?e@:j)7A3IH~;TBQ%DN.IKL8:1k9KBXT3@yF9=6i=:o9];MQ1%O=!5FP*w1-U[@zzHEx0$:4.19W5%1^Y,WSP.a2Tbt$sh93YM5.mcz@9BRIsY$m4?kgE^$d]Rsp28YK]Mi!V8CoL3Tf#_V+k+I5k!yPdOvGBt+!P:)i(0oPibv7d+!Nf2i&~~8Xh+eM0ev!FN+MhJKo.hFCV&fN0dOeDBml5f0=*/(z7i4S5Eu3UFcbhVAV_r@G86$Mz!(XDg5V]E2@b+I-Q=Te0#q1:34k&XO69-9AAn~t00#n3"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block428

namespace DiskCovering.N24.Lower.B16.Profiles.Block429
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7ObBLGuG=Q(mA,yhG.TBQ%8K:6HHJ?:d,w?%=oF!%u7C=un6n15FRQSbq^a5E=A3O)cg7z/:HK:#IyJ?(jHmw]Fc7(f8?a4H_m2vh[tf~zb8NiQNiiwpB)5en5PBs+^)WDxD)1_P#G*7gW=iM5v^C@xaJwQfVWMWeAcAt4ruhj34FQf+FOe9((Vh=xI(QXRoP840zj8PhT;tN@3eToc$&1^UFZ0R+6D5/DR^3Jh6bF/Rj&76IrWddYy0CINsTE))P=0QHK1dH?0k#457j0B^Jr"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block429

namespace DiskCovering.N24.Lower.B16.Profiles.Block430
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MP;itBLG80aE^~q]6z6@GY],VN.IKj02h#brom(%,~#bOsYB;4kAMr,U7!nsLZIdlfJHC[0^8(W$RGr[N5BQ:&0q@[0eUhA%oaiL04_#T0UruJNdO~&fJlY@xG@l*Hn*=t2qLVxt-lx-w00)eBqGsB;g]QhO^4T9nh^KqD4)!ahj33~LTzf4e9VhRktF??qAV_XB!@X8L.P0H3xP8e[~^Y0mjw0@0c[*-D?#K?aI67v09!5r0Y*U#1@Hn%uma&AI9LRL0T;a.+#oHOct@(AE)oD:V2]fHU;u?8fG!jOa3uHX00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block430

namespace DiskCovering.N24.Lower.B16.Profiles.Block431
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$L]u9ZBLHJWxJh6]4kyt#8*Z;HsYB^gKY%sX(U3l6r9XfT0Nl(!P(DNW0B+!B0[MvPmjGZa,5CS[kYo4&1xQ:376ZgA?cVn/q5:6w,~)F8097GReMAIMOaV=i5&0h;WLE@CXp0N-2@f8N3]pjJt;Ur)6KgI@P/X-dYTSo#i$[K=C%F^AwM-]_MWZP-Ntq?S!99qCwW;AbGA$Vi.a~)U)hLN;l:l4]Acg/fPzAuF;2rP%kPBr60emDPV.0c/uma/2JYocl69B*v7YYC]P.Z7)FcJaiKuO4eTqXd(0qPR~Wx(@c0em1ZpCG,b00V(]"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block431

namespace DiskCovering.N24.Lower.B16.Profiles.Block432
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7ObBLGuGaE^~qd?*4Jn]a(1WB@j9)hK,?QSbq_0#pHT19W5%2*9J=83X39Aou];cHLnDz=y*-e=^!#fC~wjxD?l*g&zPL5kLT5goEmEObI]:fDPOepgMvNSx@AUp5#~:)iDm:7L26YyvX?Xf@o7_YgD8/WLh#4lJX.wa8F=Au)j7%9mZCOBv$Z_!4BZXvgF#]+!P:+n@9OaMIzDIqAUSz0dOl+DgdxdK=5Qxpcer~!7v5F2+W[YpiIQo0dS_e!U8rx0:K~!Sq]9AfV:2RWB;Zk09+t1aKOEifVM-dAy8O]2TZUmvY.JLB/y7v01R"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block432

namespace DiskCovering.N24.Lower.B16.Profiles.Block433
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$R$;6*G5_On-XeR1Fzo%qAo^RpwO9aO02jmm,h$&@02jp$ls-r%=Bw]l00Qz/pe@TbE]j,d-5!O]KmZI%U^@fm0Ff%J7]DU]]%A$GA-f,UkoN=kkejVi]$=qdA*6mph.IO]Bt6Df6p,!V@6U1_:n/?!dxC=zP1dc*MIz^z.S[)?Vjke0GLv.xWIz=g:;P.0Kw2&d(F6foQixyz01L:iF9-4[,~!U%VH9K#0f^=#kpXl71]q)k#sL=r2Ako40Kaem02:7W1@adsFc(2uH4Pdl5CKF0plZMkfdQH8Xi/j/hyh$UzyoLs0FeM_0]iHuj3X$kd?HdPrU3ARWe?I46j6i~8mI$I1f&oTBA5c)Nme*eUSUH_FlD3wg]%jm8Z2nh0Tvf"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block433

namespace DiskCovering.N24.Lower.B16.Profiles.Block434
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77[8$b^oAdG5_Ro-U91[&dbY:AG;$m08X@?WCxje026.40A3^u@y8~~RR/JEAXNZd5C!i6fG#v,:i_LV6Qdw_f#hER1o/.Yc*$45hzS4yV157;6B;]wWy!Pv-GqP)b*pk7Bl.fNC%G;0YM6((]*0vE%#Y0o;g]KmH(I43GC!jsBl08jn.dd.r4smGR*7+1-UqoAD99o0xG@mC?:1K=@7VO9iyzkn7z)4(pbQG&,~cenz$6F/3gAc$0=DB?5i/8F7;i,+5EnoID&@!5SdbWy0P7kkV1NkBaNrf8+6KHd46HB!0I_#Ghz/^%eAOU30wO4a/nyBYTEK#Vhyh?*L53g$HGu#a0bc;P2m&37g&+yM0I,29X@x?.zzdB4zyKp?17M+r0SGD_30MK+0!knihm_jAip[:cOVI-:EI/lK8,*[LuT,%BfFd%8+g1QLfcF;O01"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block434

namespace DiskCovering.N24.Lower.B16.Profiles.Block435
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$b^)MfG5_On-U54r(t6X6L*@MqU.+2M00w4iAUp)H7:oOhKn#uGLChe26=VBO06aiT1@q3Ra12FYbYu@RJgeXX,MaB[fhza@0fAfuYLu6l])~h=$dAm)Bgh1gA+8DRh.IO]q8P1GNiT7gG6]Ql1_Pzmt;Ux@L)Kh_gb:8ct-u@W/.Gw*avc.(F)wgW8Ay87ADR:W3G73ecmQN:mRSJEK$QRi#Bc(]1Bh1u0RR_70fAf&&;4aI;f;M_0Lm,[YaBQTlnF!t2T%^O0E?Hdm.HN]+XHK/1~:pF2p~dH4iE-Y%o;n~k(7Wo5COykH4p/^1h9fk%0LHX#8Cs-QX,foQw*sAm-h=806QQLkXOZm2opj8g&+#NfC+H00_%lXA!V+%7Wjpp2__Xzz/^LhAOk;50sv=Ahy.Z5KrS$oSqpW*UZ5BQ2,"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block435

namespace DiskCovering.N24.Lower.B16.Profiles.Block436
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$Rbm@(GXO+I=P_YDGmMboQ2v_i,~)B4#gGl6d-o3ztO0[.!~vEFR2-$swpam%APvL:0AZ,eR]+J98:1k7KxH2Q192~*5*VZ4=CF%h002GuMp8Tk$a$eJa8F[veQK18GG2?;k=*nwUz-Y7tx_1&ah0NIZM,Cli*RC+.b7]oCSpFa+!P;1A6mB_6qlp1a8Gh/)oPfF@7LC&:5tb0G6.joC-,C:23SDFkPMp85C9VSfD)Jn8IUDe1]rWAfD9V2*:E126T(nEWM_]c6hIcZK_7)rSpZUj94H6@aUcM,P/Fdx03OH#NDq~U1i;uR02RW+#fkzF1Lgo~r~nN!8i1g,2m-W6z#s=vNPsE[000)"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block436

namespace DiskCovering.N24.Lower.B16.Profiles.Block437
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$Rbw0)Bmh%HaED+tEultpf&j,5TmWv2)hK?BVekRE,5CS/4/DHmHn%s,kP1EkfEWva002ov:j*FjDgk)5v/#v%%s#6DAou]:%tp8m3O)cg7#D%!jHFyZkn/)ba8F[sEozjTnJ,2]Nc=O,6WB+QUz-Xe.10ki+jvPfNrf2%f?ETyWyrO;OeSJ2lWqzS:@x3xO+@W:6K)Ca0fVhmN+w@UfEWU[nxG4X09+6xAVDP51c0y%00fj+0z;3~3-=0t7d3#Wasguy0J(@;VjwS[z*+zR08u6ffCCxAu&A)KNWco]0uM@Ifaw=SBT~]*2dPg"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block437

namespace DiskCovering.N24.Lower.B16.Profiles.Block438
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$XHpy*G5_On!ar~^eCk7o1[E^d0MDw%D16Mm,~#&900w01AY25n7:oOhKn#uGLChe&6=VBO06aiT1@q3Ra12FY?kfg6xmUmi[*q?rM9bg-*$prfltaS&tq]d(!bp3J1_P!it;Ur=A/X=*koN=$*qg0e]S/SU@aTW0QxNwA(UhC5k?In)-GV/eb*fSxk=@+d7a~8IJ%qUlyvOyy83Z?0lmK8w0htgnApsl!23ceS5du?I0_-RrU/AT%0eApnh;$A812TYp!$%Gr01co?f~o+K%HR+L0aP$h3eX~$p+SIZY9JeEv;!sV11KO2E1*h1gaqEAL9QSIe+:]UB!v(HWC[*F6o3kW1VRdN3y%t*zzTt87eho8Km^a!f1FUzAOkosK:s*U1H=PsBp^~O07._rq6L$KP#@100KFgy,T*r5AW2v@LIw&Li9j,e093"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block438

namespace DiskCovering.N24.Lower.B16.Profiles.Block439
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77@~vV.a3JGXP]&-U54s;g1WtAF(JM0GhQ*0Ay&SabyqiSOI~5p/1VO2tUvP21QVFFcXDvqac7UF.b$W1NUG9=Bw[p/um!T=Bw?FzzJey9f$)W83/L?d;sW)?f;kl*97(xyf4j;ELN#Rm$/H&l3lzc!7p%PWypHoEKI~bm$)cF#64/.6jC0Jxh@IJn3uRGjHEqkJ[+M7C$TLuYLu6@3!n?*1~VWTD99ziLcj=v27[D50149238Dii&/X;FBES.u2195A00E51q6Go28o-BWpnwZ#YBB)5QPGG3u8tZs0?qLz=S[$@APKlpXcP#lfD.4NhN1v;S@D9!wV*,(3edn]0IC2+p+b&=0-8b.#tXUyb)ygs$7rLVLIXHJ6nZG&L-*I5Aj!BP2Hl]FQJ4Z?1~~u^KoN;fVgOBs!wQHm1rmu+1o)H+NC2K7IKV;8#GJMQc!1u*0EX~6D.ByO1OW5[Y#1U~JKzWetzoGE9^9VPBq:+[;9eD25-RC4/a9ng2&dry63WP/2$V[i"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block439

namespace DiskCovering.N24.Lower.B16.Profiles.Block440
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$RWuwLG5_OX=P[02jVv3@ht6UJ086b:05r%S83X[qIQRhF]a?z&0B($d.[0-B02?DI0G7rd%YZV:C4d1jw?%=6vcMR%akAhgW*:UslzaegxEt0F#UB703910XDItn7@6fHJ:n/yu2x4X.a&5svI_!D(OVLSsC%FtrwM.R8FGf-69LRa0n]ZEJgneq1?D.tH$g(LAt@kcXcwd@#7@Cx:n]kz*4K/(Z01UE#X21r6fMnPJ(,0-L11m5D00hS@1iJw8E(7Z=Ffs*uhyv?&0^EmOkw~Ig6iP)BL10lR0BC:+f+7N8f*/Aw0:J/)p,:G7$Por51-C5^A?;E?AcRPY2@S*?FbxnSGGqaZ085ns3[]sI09Ih/5R5i1iGgt.K!?~,48j4!sDS@iN/1c-WLR7*2=*)*01h"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block440

namespace DiskCovering.N24.Lower.B16.Profiles.Block441
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77@~vV.sFLGXPXn-XeR1@V.S@D1P654VC)UK)v7$7Z:*y0AdwDe1I7iDub9omMZ[,1Oa$_zzhu-I?Y.J3+TunL2^Ev1=SMTeaV,/@zS/QauOtoYl3;TUKi%cmMc[EL):L(NiN.JV28LdS#lk3+!P:_4z+GWibJEZCCE;05cdT4%0sPF=R^@lJ&9;PRHQw=Ix,OJ1@UN#fD8qo5a0s&1d$YEv-mP?xnu(&0fYbqQD6k2fWBl2q9$S(10tXj$Oc1b4CDvwqF69Uv^tLzv@O$a6hH;?1%w1K0=.oy!o.9ylti:(1qv[k0IGs6hydu8Xi*Xh4m2o]Jm(T6fbJTgjM5:fu:d9=U.ITlA$%1cP9j.y1Rl(y:/P?if-%8PL-!S&0.bU*U=#5X09Zgn;qC@j7VxQt0GKLZPB09]6yquY3&3"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block441

namespace DiskCovering.N24.Lower.B16.Profiles.Block442
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$RWuwLG5_OX=P[02jVamBhs/Tn02r,O01Y(7MnM1=jy;c4e?:y[02[wq[Ge*kzy]Xl041=9a?MWJ319$BZPpMNY@J9[9BjA/nTOuE.sSeW-)N6gu_8oL0^MYM!99p]?]P?B$$Byo$fQHeC$OI)er$%gwMrr3##V=8w(yc^A&N2y3AY9*E/Sh(VrC/jZNWka5%sHb(MftcxeQ24Oij2aMp8bt$a$eJGRgx)02&MclVAaxK$tE8V5kEO-4,j+AOK8q086kBvfw@m0^Ove2!Jla0K*@Lg-AL]xBv*^vH&7L12&KW9^Eg]nMkBUDS(+GL145j6u:m0=G[j-O#lKJ6+tjipin9l2;Ci/(IzN:0xJMwm;1zjf(7A(P/O!@5&;ulp,8AgZUDCeY~$c%kw_OP-RERc5I%wh01!YL&/Nxl3~m4p006Fh"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block442

namespace DiskCovering.N24.Lower.B16.Profiles.Block443
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$MO7ObBmhH1=Q+Y5=,MsQr4OYs)BrbH2QY(F&ENxdEU*Ru1h=kr2I$Bj3@+W~G6&UgR[3D3w:QihhHn5H5[X_e!yqOAfgNBa0lRLn4j?Xm%s(f*HBbe@H*hm32;#I%TY[I$l514N/7btDp2Sll)hQO:28=K7yomXkHbf/lQi!m:%Fz(5,V#N)+!&-alUvv#gb[L-R?(fP8aonez+C90a8F=202ekt08x,d1_2~b1i%:r62jmNzzIQcb7TaNOvI4?kf0Kv0KiNEg9NFr10g?RSOI]jTrLE@fW]aCHh?Lbbr&EP002s"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block443

namespace DiskCovering.N24.Lower.B16.Profiles.Block444
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RW/+NBLHJX=P[028U5#.Q2tWCKm&EEumb?W/*S/pL6?V/2hDI2=Bz9qy21/qm%s+;e((_OTuj67sDYIL@yFC&ECUECz7@$1kbdg[.X,;A?B7^X0.VA#1@j[=!a[k84&a]TNcz.//7hZ&p2X83)hQ0(y%[AlQX%GKu%C#eHcYrDQi,s;%F!?b,V#H&+!&-qA6wWV2qvt#t-lx-/.G+.0fR*)3cw4C04@ib0HYv/0^8(RQ~@^H1.3+Q0%jw[3.ZFC5E4ot7YTqcC=~bkz!m^7z+Vdhil8qEU=T,EfVmM4Fd!YvgJ=j.u(2QoWI!m$0$4%,6iGxNGE@@=5LQH:84v)qL-y&DL@jc+w3wy.093#T"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block444
