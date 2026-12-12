module

public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B16.K11.PhasePatch
meta import DiskCovering.N29.Lower.B16.K11.PhasePatch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block000
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨64, "00C1&1q1*.5D*X$03-9)1ONa4([kV)5OuWDZH%.r;Ka7swI?F-*4o:x-@Gdp+(dP=8g3=Gk1e+xZOO))4*umU/I@1$-@tpb-@tpbF8hnV=3@0_kH0;R[1^wk1CPHx"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R2L_fS05c*7AOHXW2MHtq0a*T"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨0+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block000

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block001
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨224, "00C1&1pooy5D*6jQZNt=00004rUwuO+G%@_J+TMt+uIp=d@A&fC);XETYbH;wujr:+i[upy~Ib[![w_Le7(m9$HUxtrF?_~U.1G0o9Nfx/K2,)LcWE4(66Ci@uJ=KefIm!,+jLG?#_m(eM0)xUr=fS*VV79we=T2p;ymFs9#dPJNMMDy;u%RuU_=q:(^(;[t^kezP)]VudZKU:+Dz8fDZljueD!p:+M(Es]2*-YQEKd+b?^W@N(m^eX9F),yj3O@sj0ree(OYUv^Fj*WItXrT2?O?;lm/y.c]^FMSQ~,$i=q(BAqB7ruh[=1VW(/r4T*1K&b:@t0MY?cTK]1Gq"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R2nYxV0yGo^000002tEe=f&+LCf&qgAg8@np"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨8+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block001

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block002
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨524, "2mw.//=0~rwvYp~1Gbq1uLHKGw$cN(1Gd[(=dLK#xWogt1Gvot[2)D]xts&I1G%LG00Xq(5D*Xt5D*X$FaQ7odjJ3fE,(iixgead.b,j,k]QVgNQWFd-+$bFjB$myImsI1V;@~-8Lbs&24_Q/NGYDuts%yHXSALf8J?OLMTTQhwOQG%p4Dw.@G;*Xo7wGU)?%pJYh5j#S&elTXJ)n7FngZYZ1&R/fOFeSoZ4^[E?BGY+hR.:&25RZY/xc)t+FO,lrsUjwo/b+c6diM&Ka$.&kE+Yt2MT$-hfgmX13VbJDS?M*4tA&b6ag_+j(b*Yi-S8h^JM0ZX:gsRhTKx#b$ePGex.L/FM(7V8/PQneE6H8t1nlHMu-?oYv&~w._qL^J.%,OpPD]Z8SDpv7[airv[&*G/RD,Fwt#@kS9U58V#^/2I#iPMYdGZ9Y)!6Hq4qqqT4oT+OtS28*5D#UTFq&ZHb[UjUeuexHMaBq#=L8hJ$U.#JVlF)=~#/r$M,wEyV@q/r.J@xaijw2IIp-9~wg)+..7e16*sal#LeUX%2K7v7+3l(dLVCH%HnHpxq#7CWCZ?NZJk3,6U(bi*%Ku+AY#%C_@7ybfv7@4brBAXg5mQwV:TB(&mG7w=cd1qTMiPCW~~%Oxi8e-U4R?2YIy6EvClcj5ol%xCz~DZtHAuTV:7gGHwKSd=H)!oz~jZw%42C-NK4J@/k12yRElIZYDPbLAoj5!EW.$ciWE*+.b0~BXDcHqn*~_Znr8MeY)Kq(gy2vw=6#.xZNUeM&opiNn4H5,6n1~?K@lOTdmTDDsDGQbgjPKt.uK(ZnsNYy_I2l(+2Z&H%wd2xZN?t;&EaLn=tWeY-%Bkj0;uvo.[WiHpd+xT-m4vI7gATylt~5ZLK)MdBz#!Fz+L6c?hsH+jMb/V~9(_!k#wb=i!D4xbWu^#~8.r#/K3(.8D$pa,qgK&C%y0akod=g~r@/(kB~qw=BRW#N8xwXA?XlN!(4+,6(N4J9MSY+,/gQEOEC/bhXCa&C/&HaW@lc#l+n((.c*jw=lnk0p"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R3JC_YBr[$?00003SPUEhDAuFmTN$KHAjh%L0nU"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨16+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block002

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block003
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨388, "00C1&2LJ.v5D*Xu6Ce,_00000w7=@F;$b+)xw~QwOy2E[*;Wt&yJ_7D,tDcoi+i=vh:h-s;k2c9d$]1,jxOWNQn$O4$N/l?]JTvKX^dUdJ2C%9U+C;O9kIt^T.p*Nnt#i,?mfdh+S9XNc5VKS^IyoCyKWB6(b:oRx&KFP/.X&x#Rq3!@V4]&f1^kYcOM-^BirBgeg2N+)!e9d@eXSjNF5!~,63:$M^6qN9v#v*C3Sa6beYxNUD9@~d3Q/3snOjj(zi!+cS][^(cLX]@m@0JOdVa),7$4]S9HnM9v#y+Xnl5/rj!fXcAFm?[P&eEP-YEu9Da7jY;._jy^U,m[P(l*C)aGr)_NiV+gp8h*KK+EA6:SGaea2&ZPEGL9mGf10QVCg2iI]m93LIU+.1I.*Ky@bK)uJuk=;)5%2(HN@bMM.*K~OTA6;P+A$=m9(j)[j,6KFf$8;eLpB:UyCwzBF(u51$,6/r5J.@BD@1!B#*VlBhOP?iRbiD%icT5m3=!c@eH?+3zm:(U_X]8;a@QVmduWV%?9[;zRk*]pMZ5sB_+7Yj9ZN(b)@Yo1Vk8w2^8uuI#5$^#3l?XXazz1J)uW6wsVoAgDkL2Fdy^IMbiFYr^f0KJ,@RErPCEY(N]!Q(f+geMymv-P][8T$@ZNVn*UE_g?.lft&#Ke/&H;PV)l6#5;9uiM~,#-ezRqj3]q)Wd3e*Bx.SGiD/lY67d2]*bvLX&%:q)A7*x.,@Hd!&gcC%Q@Kl6$1d30JyKQk8q9rAbG+x:l5Xd!:mtH=aGrm3yVh30JyaVv:8Nrb#Edx=MAl0Rm"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R2;+=Z12QrR00RI3Y6/7Z@[6Y-a3TOa7)P_j"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨24+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block003

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block004
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨128, "00C1&2mk;q5D*X$0uT=o00000X=M]U+e^GRO4;~;8Ya[5BGI.Qv6hv#ZIQIC8*G[SXxn7%%SziX)S6b/wx,dxZMC+QrERjbEgNm2acJ9Z+uKIlHxU^EiMWc.w2j2p!J_:~jx8&3+.9o5Hsl*d(zhoXR+YIrSF~,)xB&I-yY?3ge[M#]@Dy_OYRB5Mt9[2fr[ap?eUg7:*(3I83IAq;pZDkf^9XGk@ow~odVk)Zr~T:wf8ZbY]rUfV,k.m.0DY["⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R2L_fS03$L7FarPpC=5S21i%H5AaF(s"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨32+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block004

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block005
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨448, "2mw.//;VkDwvYp~1Gbq1uLHKGw$cN(1Gd[(=dLK#xWogt5C]MR5D*X$00IyY1qCnwD[^m1fp_mZH,,u0cwrtWh8f^7VjdWGn&Js~#^H@xZalbc8**]Qcl(sCkG=a.=05M/.sW:bN8c#:@sTx[=]hhzqwk)5[]ti~[KR9~ba~1;8:8++kli41oQCNOM&vh0(nmGAZj!kzOLUpZa$BVCOPJj#N_Pu2x:n:j4bsOU$ZnRo;qhVhFmhX?:5G!xw=jRtHM(ZxdQGMWqy?~!K-Doi73l.e,jHXc/;Hp3-%lxYw-UZNNx1Urx~.8@dD3oDqwa%r,5@)u2I&i+/r:56M?(B-lDaL=beYj?TcqxbsNE/Zod)SkR@HfM(#Ju%ZkD.Yqjb5=bX%qFi/y2yOq~^#x=PFN%=jvf-b=^_&ih4G?mp1SkE@Dbw1Hk0g[?Dcye%N7ZQ*GJLyr4M(s*~-@LIxP=3f*@XN9E]BfHH+QC-3=+KUeZ!qsPYUKXoszVEe[X7[1xYdX8@[&_*Jcbe)hJHFRpm:w3pw8HN-Ev6=V-cYRzrx%0+Z8.y*[)SSJh[YdEY)Rp5+hT7Eh2aGEWKR2R+aq@^;(jFlD0o^B*,OIPctSn)!=k/$&RzD^!WHkf9v0f0s@(Yd5YK(K=3z;9SADj~hkPxzg^?c0yY058L*H$+;YEbN,)+4+Ui)qBZX&zl192JOcpHfCtGwJz6[mI2xUTOv;Z*ds,)/a&Zu=b[d3YO+.O]sqw-,MtdASDgyY0!xdEahMlkWR++=*Kh@T@85=V6@SAK$rN#sTtxV4pY@5%Pn4pBPuh=rQh2AeY7/,T0orepWBWl[HY9yiL*Pf#q(Gq%SLU,6D9~Ht8G2=-6ByXOX%_le^sRbfMyI+odlP#=#A,9#,jFTJpC[(&ve~ZkN1G6Li7ic?jrLo5.ZV1h@k"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R2;+/XG%[X700RI3L/+qV&1?GJ5CLV!Ca#w8"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨40+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block005

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block006
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨200, "00C1&2mk=d5D*Xv6Ce,_1ONa4w7=@BU8a^N-@Zk#&ev:ZFL%3S+LN]0cGlglYqrqsJ6*RIHQeqZjt.9h+.A7puH=sr;]@I(P#2.vk?uBme@!s8q!9mf,61#o]?:hEkM~LiJpp/%vLFvpRl)x1y2]V=3)W(Pf4a;xL-coxR6riO:&Oe&*J?*ddrQa*@i2Fve:+VNXam_5Y/65/*mM2b+YmrrUf9F?1KSxuf4gI7hzr]snE[ubWzY9)Y[p.];U.ks@iV_jf4gcA)BW30TR:jg+Uxz:@Sc]8;%Of~^909RP#3n~/Kprww=3T7;jb+joy0=^]@Z9_pf7PXLHzC~jnC(C+-D%pyN;J1]oHwfKwjh9)A[(dCm,(Q.stz0cPU=)7r9RVb=wU^G=y(Du::9Mwlaae@Q]Yp,r0Hv8]1Mq1AA*^,=xC$73/UfzXW-wM@.8R]0+.S09GW"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R2nYxV0z=(hFarPpJP1qxJirE!kwDZ=01"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨48+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block006

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block007
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨404, "00C1&2:/6:5D*X$0uT=o00000X=M]UHkw#@YivP.g*L[m*lTQ/Nrg7c*4S%pZJ~y;w%k~2Q*jZ7g^[z_SW^JqafP/YDOgi,RR4vyKjKIH@/*1!B7ekBpYap?]6znV5.lW6kNBDY]w9CKh=bHj*qd~Dfr+.ANLY(:bcu+!H%QovlXQ[Zh&M=C*n=PLp=/t0N;3z*bg789w=TQHn]/?/iMLBw*n=Pr!H73YOjv@,bjgS_H%!/*!)bwuj.%XuSi=]VnT=u@%h.zgZAp![w$^9&+ijtZjkeraSj%w]!HhQ(9$3q9a&e3^@bFJ*EPwzyhsYaDEvGg.iy%kjrSbOI[)rMmPRJAZ:U=2+KHE8Csj:Bb[rjXIkG9!ZZ7h9%KF7z~.L$S$-wvF%k2UfZ[2%rXxZ/m#WDb0Ven8xVZcefH*#qAn^BtsT.d6K3EB@-Z^H&Wu=-ClQk?hmuf8/lc[5XTuM*qm)zw$T!]Eh#SBY)&;U,/vV]!0JJl0Wh%ul$Yw^0I9p$lv)RNB&0tEs;+SQ[u[pN9~uiw13%aYe+;xm$Zdh*/tGtHI_rX6j?goRf(20wOpBNds$JImbIA~nQK^88J4x4)tP%-U2&H+wc8ncYiW6wmo_N1*:h/~wU#!To0)rQY&n*-HpQ8HYiwPYm$t?)nQLryk(Rc]%Nc8IY@*p*w#,:-Yi!MzmbT3q8GCI(WtO(q*I8;AZGD%vw%8eKYi*g9mbTlO*/udR)t9#1,I-4[aS4]Tw,T9SdvPt7mbVkxnR9VPxt2E+9hqZsaov[-w-tJhb8+:Smp31onR]^+jh444DcNgsa-28HH!7KH1&"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R2;+/XGa=qy00000!~[h,h1ngHGaLkC4CWc&06d"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨56+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block007

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block008
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨652, "2mw./,YW%+wCe,31GbI:qyx5@wy?[Y1Gdlu.?#6fqQV2V1ES3X]R5,&q/*Bf1EiA!fdi!WsKf)M1E^jf/L59hwCMx11GMb_mjkwtwwVLA1Gb$5tpm2Ewyy)W1GcjR*#oxHw%Y=;1Ge7,;*q2zw($eD1Ge)6!UMMTxWogv1Gvir5D*Cf5D*X$0009JFaQ7[sHS2ijAkO)/3+IPW+U0CXhoQi5-/h-gBLMuu/wUJHX:Zj7Q~a8V%VQ?B,x+@RhSfJnWz;Ewbte(w!2)(c47&cW/0vQVhx&?AsLaTahRKCS*g_!n4V=KsrF(Sp/L,KCSo0$W+EAqWRaMoDVeHPp@r#-nSz#TxSHlFHxt~&2I7mFV%%YK%v+3ZIjeEGcQ9=??5!ka9?A#a.LjC;+;sO+Ta%7ri*k+4F:X=1._J#1EXlc2&4n]=:^-3/$1[!PgE/0~Gjc5CHvr9vf]f&w0;mrEOx&^O&dalK*vmgK%[/c_+cyZ!v(t:?ISS2/aLnBEK+eyz;ClFT&CxS(.r@B-(zA4oJ2y.uvt.n3IaJM*/IzAST.N%-bDK95aC5ffj@z#Saple1ZaulX4ae6v.+(KHn:QyMb9Ut$;rz+rrOn%vB3bKlEuo5NS]TNHp?j)H2;l~a5=.wPHiQA7XayPxh6SJ%AesqgVWF33+8LILqMB$R3ATa_ooJ?T/7JTWXd#*jih,e=A/(,iA)/ya8VWXop[~c43U,2,DQIdMu7atcJ.wZ-D7q7I#?*q8xZvn*w-kO97URpHgxq?]&:N4gIty_XH$!etO6V/hDcuFR.x8Nq(nPdYEL%tvMzqn5drchDw6YB:NF:rovTY-,D$.HH%[?*0(m?zmM8i!k!L),dBS^#UG@!3aNIKKblg%tEKGH)pEhPg=(nGY/BtuC/QZ%$_Gfhg-G;eWnNK(/i6J0G+-(MgG+)-GKTaC@-Lvg]/Np3s3/[F]XT@w2o)1=~boOHJ2lx~pRa+T6sZd1BT;aG%)DXEER8mP9Usf_u*sP;Kkk!qwGj,*Mc#noE[K02FVh;iAtu@WqkwkO;HHl@ioYK0o9ss*VPb,I~muGds-se)/vp=ynmgK9/vMy6=1YNpzlq--wsXPT&1eW[^OTABu[sfTK)n1,f@q,v.zW~!B[YH8Y.q=_4SCc3Jo#P;HfxT5Nfw,]YXHsc$qs=!gM)SHeDx^;y[w?MFB[s![RCY=2Z.m0Nh+=p0S+mx/Rn]u7hRBlwduq^W*2Gzketz08l)x$M#Ttin5ck1tb[qN)nvZvP9q4jkB21"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R3JC_YBSJ$8000035n@1&E^1I6T?9)4n-cK@0BFYt"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨64+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block008

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block009
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨836, "2mw./,X-dbwCe,31GbI:qyx5@wy?[Y1Gdlu.?#6fw(^qF1GvHi;gO~bxcdXR1G$.5o&&k3x_O8O1G/CCq6502x_yWS1G/OGrUSaAx~BuW1G/aKssp-Ix~l[a1G/mOt?:NQx~~Je1G/ySvIDxYy0Zhi5D5SS5D*X$00IyY001BW9/rnp:%hAhyc4j4A,f1(Bd~^-y9l1buM6wq=ZP:N59]N)9/t/Z:;FGhzEiK01,kiOW3U(Oy78X8ubb._3EsYQAM7W)9/wCE:&UwDz:_~efI9kK3$%gkJ2*bbvxV$^IDXC:iR^J#zRD_J;4vs%$~&;RggYSqOS6&eJ1IWSvX$(mF=DTj8SI8TzQ_8[;58??&U:;+h&v(vi;Si;J2F1VvZd@FU:;*11MNV&Uept^;SZ:s*dw+FV!L3TGqnrtyHMWNwGZuMaURq^lkLR2Ue-5!;d7]!)MK_oM!Qj,bG4i8yK&yuwIA)rQXbTUqwPq$Ufz;pZU8%4mgd=Ef$lA)2H*;28E&nym@Fj$CT--cvi9cNxrOd6wI/2p+goleJD7gr+h_fLEw:ipE4hj8O~gjx-M[4aBRhb--=og.;rq1G-ybtvZY]~i]?s1J;gTr4/1aMeB^C]eTey^(JCT0mxEbySiN4=#o$e.)]?onR;g%=9-ET8+Njs801GuH[;WP9u@S$J~pu4yp;%NP/=9nXc=)Ns*Ztb#WUiRBBZsEJQw(i;fhwkmQhVCP~ac/FlxSsCYL~jDS#MbQGy9=74#^G]*+.9+pyU5.^+;-OX;aEg6L%fgfySX0nyOZwZ!CvrF7w*Nop6p_0;.Tvk;sL2w/exPygS;-ayRshgyCd$%!d~o;!L(5u91BHR8NsxDf_9ITNO8fmw4NLb3rZ/#z%:z?+!Ik=wZOGmmRt)_S$)8=wVT[.3t82[!8Ov]TpL^Qoxru&m:e5jX?Fr#wwT,,3u&dm!8V*+9205DNx[.n#M_#PY,PZ.HppBX3v7wO!M4eqTnlWWy_,80&D-xYY~jH+w$z*p3vE%sz@!&~+#79ek,)at+8hgQZK/Vww%Xha3vI/~z@#9891Csf8Njy=5!=4TaW%j.w,sCi8*y2^z@%P6+!Jxh.,s/[AY21+atXk.w.jDM3vzkD!8a$^TpMzgxxlw8IvfjfW9h-+HboqBD[c6%!Zu2r94ln-J-%0UfIK5+4BB9DaP6i;mlE1$0r2gnLut9f!#128+$(DFNy0X-wp/S~2n)hCaZRxYXA-]K8F7uVAU@n@#x_:CJWFhW+a@:.;Xss765A^r=a;kqY^+96w#_SlBW&r!!nV?KwI:K0+g5Q+jkSjo6x&-I*c:2#ZHdM.aDqHb#_wOWZgB0kw,*xI!U?#09Aj.Ssl:M4]~RN4Z~;+Lw*-Icb8yMW$2SgK#777#+(:Zk4aBDm4BSm^6r6CsaZ$v#aDzNMM,JR=c5uzd$CnV;#^[k!97_QeJHxji;a9Xo65OD0agE9+]_kM%w.;=)J94qa!#6=4oHKMKEyFiLLmWeNbTz~[w;mveOLRTM#J5BooHKMqO~W=tMI1YHbXCMRH$^L7Gjv@U!#748oHKM~ZNoQ4M-uFZbalkH=Webj5KF=m.vc+=Tf:#[JV_2J!x[_/Ill~R9q^V^]^tM;=W;zd5]ttj/]!n5K/v5"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&2L/ET3JM7bGBYCz000006D+^1Bbb.TglZPY67MaF0RZGr"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨72+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block009

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block010
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨740, "2mw./:kkFwwvGd^1Gbw3u:,cGw$KB%1Ge1*?8:c#xWWUr1Gvuv[vbV]xtasG1G%RI5D*Cf5D*X$0006I0009poU:FZiOV%cT%5C2SozB_HItn4%UMy&%QcxCoXc6MY0EX9%AC7gT?Y+YHPxKEyIpb1%Qf2?oV#7gsmnFsJ].#NWLe8LHc1=2yJWG-%QjA&T(f2/dCWFrm:kn,X@;NpHkw;s&UgdNeC3,:ST0$$wW#IW+gk2f2Qmfa7IY1.v6n2]odol3d1l!2Y;-i1Hp;9A+ibndXy,yaXO3C6wv?=Db0J.;hc;;%TXM~]kk2-TmTj-(+8oGtZMn@1w%lB?&SXQ)*yWpUe=.DqxCG?!n_QBuWw:bN/39pD#78zI+)8r^EyUL]lbRIsi+N@?!*RjQ%(oq!Jj,$AxcugZTak[gWw^2eoO5Gd$^pA5+=*6ZIg!sYLzZq-gt;~Z/u;;)ZiTtlw&,J[m~Mu,xrXR,gP3lIh[EO7/#!dmZi%@3w&.gnqHc/0xz?~j!.lZ2jJc,h/+l~RZjHI7hUnv%m~M[@xt8ej1DS4*kh#^B/=Xl7ZjrgRhUp[im~N7_xu)qeLz,=rl)0wq/~J6,Zk4&Vmg!=inQoT3xu)rJgPLxan7O9u:64glZkf4-riP/Kq,bxty9SA46QpRHrn;4-j?m@gX!E*8c8[-!q,g%Sx?^F5v!rPWK)QC5lw+r9X,m3xR,tpJq,q;xx:lki?Q3AgFgm8v(/(=SZ8W,uotOut3)D878)6Q;p^&jP/?JA%vFA.+tp=cCI(FGJd#G)egnCBVLu_F0r0K%FYYvgNwzldUbm5+n;=,%dZL~UYhTC(eq-0sm,JLjxtV[53/?KcSuA#V-DeYT]jm0NagR2(xJ32./.IAXS)eL%ey;b%@xj5-=8.b9wow,Wts&%8D(dS-/,5+(W;a~KMR?1@Vb#2loM@An:C3MZw(q~NF,6wR,P11)]R?2Ieb#2n8$4/cVEp+YD(&t*-,7j=b&C:=^Ox,bbbj]Nzr&!%HOLq+v6!&n?(NK3S4Iig+cG3HHcP$@H2X=i[5qAwCAy-.N(iV3uZ71h)a;*cycP%J4$9B;$O;M4MMHg@;)KYgXZB]38cGYrscP(W]r*PI_dUq]mbZ2(f*H(8eEp?9maMx?icWtHTcW~NfXm.?!kPmR$xotK(JC=UH7rSjYHpQLD!)#sL,L_RZV~*q#wmR,x8)MGx$8rtsEq4vFvgdHyxd[[dyO!CLqq%LFg;qNy!)--Q,L_;UJ.Dxrw!H2[+iULS-kLl-Zg(Nxw)b$[+i,VnJCP4?tGR8uyE~TK(3iVy+@w?)9m]boQ]1,[8-TC#-kcsi;i,3u$7gaa+-;]?Eyss).GUF5KD&nF.MX&~+:LvN,OF,[k/(Z?M;K4O;YU6y;i,aZ2miTL+F*Dfji#4+7sUYgHpCt1?K50[4evoct+Ho&eA@Q~g;rGC?KD7q,!^6Wq2BZ_dfRAs@szE#0GGWG,Zv2*J;n8bhAr=gca6sfk9ypB,i:;@UGs8rbKbWpTcghO?_0Uq;?~n_PYt;4M([V;q:k~rx/QaG8:G(h3A#=2=LQ!1PXW48R[A/UrH/Kwx;1mBTcytR3A$eJ;-EBMPVu?8X73xO0!~8"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&2L/ET3JM7bLPJ6dFa!VqLReG)Xu/]9KnKm[j(B?,0D"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨80+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block010

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block011
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨804, "2mw./g(n82hXjNK1GL_,:jSjuwvGd^1GbO=n*+9)wxk2L1Gc6Eu:,cRw$KB%1Gdrw,2/AUw&nx21GeY[?8:c/xWWUr1GvNk&jYy4xb6eE1Gw,5[vbW7xtasG1G$@7rvtgAx_F2M1G/9Bp#!;0x_pQR3JCxM5D*X$05uR01@mGi/F--(jq;G#p&n~#i]_M,gFP10H@]IC2zjlsFPtUm6!cqUUr1ZdG3K@)zHrx;bJ1-?eIf5S2b$Ye[NUq4Pc?p2?ohLU9&2r@/M]OSJl5OG%[Wqcd5y$(sAc9D?c#w/G~3QJ/(il,q1Tvk&2B)x)9*O*qTHW+h+dKhHMv?)5xm4tE6@-ueALfDkDA:hmGfJqlRk=d(s$8rx/]Izw=P0z2I*7gpxrBd?Bbj)K4WyX@snjWVEK*GOkYL1:67TU,7^dF8XAw9!$W/d+,R0Q[wbI!UvZ*=.Loq3/Y58bK2NaGNA:mEX#@sQ4IwwzU8L-$:$IR:eRh-%&#uy!.=Q:IB0jTFMEBWhw7mNbJ#cSv+6wjpfbVcK67~c/Z*WuB@69w1TyxhN2t9%Clh,2lJ#uec*DCf3V()0PGWU!.Z)nro@0BzmT/UyH&?;3ihucE+68p]2LZ5lM/v(Wz,3)!Eo1w3;vvfK3)?3Ns[pwY;pIN#ho9(wm6n&/XqOY]wbXoSBZi~LV&C!S6ZMri1:o,Q9eP,y_udLl1MD;4ak6jzy@L9AH(l?:nx/8y;H%VVvX6ZBQw%sRv@S:ZoKGSrix7u!%So,bKOJ7~O:2vQl,7kH%o2C!8vvkGv)?3;T[%Tj~uZ6U]@(MKWgj3,XM;Mj+li;!xJ[%5l-xhOP6R(WZ!uU=.[M;9em;P-18~aheKJf3Ir91hA7Wvb?znEj[om/[.$Ud:_zny#f/@dKt*_tr#=0pwV[OH3I+rO#1.K]N][Q5*qWACNg[_xp5zI0EW/_7s_WY4WD%,th;[J1GVKQnZdcj#[DQ2kBPN;)D2/~MGJ,79]!+og_vJ9M=A/Wdrj]Y_#MU!l5Slk+!BGk#^28jsA~Lw)/jXqG:,4HI^x,J*p5@@R_Be_.0ZPw:&@@5E5t1V6(?Avg7Dr0o7Jw4h(rR+MA.-;kFY]2GPNKci6P@wZ?Wy#CEZP-bGs-=V./fnTsk$+YDEgTHXklWa,.iGCs.CfO7E7X8IPEwYF8HTaBvn[aN^d,WXrHq]=*7ve$rZL&Y9Z[70W+iHIjUx[QJw)Fm[zY=:MaT)y!e&!#8-.NY_]7pZm$0znS[ka1EkWb)s=jU!nC!fUo:Vf$-S3kNJ(1,DEx)S~kw;d!Yrs!Mx-=u2;]hOh$zoT;H2lQ=,BK]50M4!RB/$rUA,4uUjo1(Act8[iZ@il?7]teNGpTW8?+xRy^9DfGrqp#=Q@eA^0RFBmgO#D*6&C)mV(Yi;f[Zq~me+KC=58&M/rTiPEl^PGg(zo$$x:)^Lw=Y8u2I+JA-N35O]2QhZKcjTTH_r0q0?R,70viOp0xA+B9fIC6!LK0!mz02#Oh8LuPC!jUP(V*WQb18aR6tWe).9K2Agi!LR#+MAme3ZE@fQuQ/nKpeC/3WoJ^+o#A@E%(G6O0DozgZFg6=(q%olW(Ct$mz/^ctGr7i_3,6~,@4(VF~z-]a+fuFis27c*tV7sO6iv[?.Oqed^x=N(500J"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R3JC_YBr[(@FaQ7p-_Dtv(+mbP4Yja;tBb()Bx&?"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨88+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block011

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block012
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨892, "2mw./k1PiKl;0Onodl=@s05b-p9Hl8mISv1nFNvqs^1@[ngp~2tpuI~p#+fxjs&9wssxk,kOZ~@1GL_,kOQ:owwVLA1Gc6E(gU[yw%Y=;1GeY[!~;eRxXlB&1Gw,5oCCP^xupZS00f%=5D*XwAP?7[5C8xIBLDyZik1UK4Ihm*uo?&E3_7?a(tN-a0i@LqrqfX;rcGv^8%(/RU?bbsZ[N%$wBe=O18h;PYzEk@W7rL[Hpleaz,?FVSAg3pY@kEjHrb]F*bTE;)vz08ZL8omfZJHWhXJ.1+ZF;D4Yte%up4c,yI;lk+jqci0k,jgPMdKf#I0uH8-V,ZZ8sF~bk/Svxa)x2vvJ!?]08IpkQfceHz+onz-00BRi=mca.2io2IXc0xos3oRdAXpXsckfgwgcD7YU:5kTwfQO(3i$=R~t*4q&u~(s-pX1*G$YRtrieL~JIM+KBmWYqb?fXTfSLs=sIs3t49g]3f#g&bTdRwbJmK%WJ6M&w^%s%QgwF#g?J(X?#oC.AiV%Y0F),7So-!Y)35UCfJq_-4QH]7TFFFcrCIlv*4R#7)[Q#%5a,y@(%Y=&M-eMZJgk;)bNmjZK[250?3!/ZL#4Zg4.,lMhUjdgxhJtuLZW%gpdnu:jk#++ujRp7X:I5-x,F$;Zka]--vd?ZN+RR-=gV(Eyo,b=LP?pY74g.u$z!MLE$$ba8!$KPhhtv+=Ha2R?@S!+?)fH3AtZ]jw=i3hs-*N+Yveq-.hBZEX8b3vUQ5tX2mwGw9k~.ZOS+)wB3r=Q)?Q(y$064UA/9tZ3CnmV)-$6,2/lLW7&.d%v0kVWw_kVJp/.AW^*zBHqSE~t8JxdHr6x]3~j9DHrMnKjBT)HHrugL3~jgOw%v3R%x$_3A(Y$#aMLNcR?h%YaVse(R?nbOaYq#_rs9=Uc&)_9q~TkP@?romRRLR$*,gjX1tOb^c&*AURY6-nS&hn?m$I9cxQ4@wne.ysd8Y/pn],/EZ8zdJ2,?.GZHnq05Zf2kZH;+4klP)?lU24qh.qb#w?g/RsDMLk&k;p[*]&mOjkOGh+P.O;4Yi$C+U_wu4YmA6wOedCh]876?-:PYi3B#/aT])WyW%$8+(O80B.7@e+)K!AC*mdu+):DGMYyM$oQrY0A,L.Bpd)eLA,MO5]%djf$*mUS4x*5a$~/bUJ^duv%A7]!Ta^eY-x^XNAjEEux.iQFi*$/cOxEchq[9rqw=I?G$ZnJ7Q-?*#bgM.WM(JLQxQ)[xOR*cJZkOaYn%ywS%Qd/V:7HwJZKdqiW#Z+qw9ky%YsNS?wA,ZG/V[wU2HOteZHnm~&D$5ovAko*Y.G,Z/Ggul=NKe8X4zhm0nM[9CfSZMxNWmN)H9oA[ba?x)?nR[x/4Yx*YMkGZLs0C2HR%NZMNwn2HS7WZMo;rhTC.+3puv$jFdBRFAcbphM2/~=ng83Q?sy6xZRB0b-eFfxbKGCd&5u,xci3OGjabpNhajh8*+ykP&VZr8*,lwyyoRjqu9-Lw=2]X*lv(vMX/o/bdMRjX6Ys~*v,-hN%NbeZj=&;jNK]2uVK1X:1M,pZPMH_=Y^):m_fUj,7(H;8M.YR@A@+Pri?yd+f8[wWVV^#7^Csiwl^L3OKfu[:~[5EW-pG#w#:3y$!(_)yN/shZF;oQcH1?Pc.r^g,7-HlZXsi~p4;2&LmjxE.95q&Eys,ZG24%MO/Gto+=#5F9l1_E@B(Q-(foGkTcjB+XSYalBhPM-x/Ehh%XF7LeU^Aqr5Nqfw=Pu@&u*1xS(4o/bhjnCcIkFI812&hOm.tQZkcSi9?Es~"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&2L/ET3JMAd0x~iR00000u9r*z9wjjM)X3Ji.FmvX0#J*"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨96+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block012

namespace DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block013
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal (exactCase unpack)
def raw : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨932, "2mw./:p%yj:IB-a]RI33+62V_/LEzA,vq_5yadJs+yue^]],v//:*-cy#&7m$pq#E;*zyM/mhQrw($eD1GvNk=B@HbxcLLP1G$@7)C0Mt/mggU,~]jlwCMx11GbO=rUSN@wyy)W1Gdrwo&&bqx_O8O1G/CCq6502x_yWS1G/OGrUSaA1ik~hr~^sEx~T)Y1G/gMtOL5Mx~&7c1G/sQ5D*Fg5D*X$0006oFaQ7$#OVdh3]p)%V8vwB%=bNpFyS*~-^~,%LNNhDMdcS16Jkw)pvGev+YD+kQOkD;gx!pEd]OB)OVuBgZkRi@nB6gV%[v)U((+;-WXCYJ&YId_M?0I?vQye;a7Ar4wj7$-88Ofmi:9]4l@=#xB^WjUlb+b;B5Q1c$52+-n%gR5R#~/MQ[.2~MQxd~pqkq=Nmv!OvYOjgR-1?)qPEvknK^vRvnICK5/]kdx2Cq+(oL3ax_vt++jvE7CAfr^+(.@@ZY8pV6VXnWZYZU.n%q/JJSDi;tlV=*J]7p[mfU+q0a:]E.kD+$fh7Qz.r/ecofQaH.w[4Zt-)q@Qrn:kg(9~;,3wQ4CAt[]ayxW2(DZib+oA~VCAUOT6H9K1x+sp@yL440b#~~oqX=0hw;.OiOKy!NIF8*LbafrNuL[(3OA@n;1G5sy*gH@^Zbi5j66]N%-IB)(UY7hTbipmUcIk:+XzkM?B*ELJlqHusiBdHvsMaG?HjL6W:Q!zd/~cXlrB;zYHkX);;8xEcQS+NjpthRS4o+/0f~S.*UpclePi$/kIkq~;9#d;Q/GkfsvlJG5n[US&.u/q4ZLFZVT^sxww!W0xQ*D@!w%&qhb3ryaw(5f03vmfKxR#/D(vGGFD5EzM+,?:8JE)!l(vOO6KBG4t+;q~qQJ^m#&[?qQRHZj5,3U%=DY@Dj%nx)aF$KC7/xPgeEzso@5u2gvh=&;^,4aG@MY.,8sta?c(PS3r/(]jI&C!IWk(-9?jiWb4,5f=4MY/kS0+)(hWCe&87KB,W25cFr&_Si:UIBImDe$MD,7iLd8M.JMk~4J0(/[@98wCn2DK,mIg,C2bu[Hz6lVWWlw8*NMa8gbowaCcYBWuxBwkWEhAW~8xDym4?m56PX5-o108*0i+wk0K?Vv(T=NZ5wka6=h3Rk)Cl+*DOMA,J=pctdfik+^rP+.-X+P$VD@6-PyZY9u!+(BDF6XQEijfYCQ+XJ;]:xPZ_3N1c@Uo]y6&14s3pHHMHvPRI/*G=wu#KxsxGT!7M,P~]1zCZZzC%&kQ9oWPq)dug4XwARX-dug/+o*vk8+ZRAkji4zW$64X+;UE.9)CEb+0.rC~GzQs.Y6.PLlm&(x0=3ZY?=iH&Y]~7l?aDm40kQ42R0i9ch)M0YwUdAwP0]Vd3Amoma;5c/l.)=Qe0y/,3ApyK&aZLxKmoZl9?9iq;o*&4@bOS.o1qNq//VZUbbFyphz,!TLr=![q0Hp:H$&E2LT,p5B!t_&bWI7mx+u.119VjZogV12&X06mWeK[4/+YB(P0@R@P=AKOyNtI,FfhG210W1QEfbT:1lSW(piV(JJOJziZ]rU=m!UsS,7rFK3A$p0n#**@A)KD+ijpHm4IhLyklH]:3;ejx(tJZ]L8T0!q9ai$rbITP8%(H-C?ngqZ$oW2wBUx;BWzI(Wd@))W5]i:w#U%hP-HPQR*2gwY@SoxHrb+s$ZfM!)s!1%ZL6X,hTB+Bg$/gA+Y*Cqjkd%@ksEEOyC?o:+jm245w[H4N*i$=#H2Rj8-VG6A~zJ#bVP0]xax,78*$kU?hV;IkO+-(Hz*MsLvB#0REFH5a-*[$M&)8700"⟩
def refs : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨16, "00C1&1@b~R3JM7aG9p9=00000Qz;f4k_o87H!33!QiG[e2S#A]"⟩
def values := raw.decode.getD #[]
def offsets := refs.decode.getD #[]
attribute [irreducible] values offsets
def picks (j : Nat) := unpack values (offsets.getD (2*j) 0).toNat (offsets.getD (2*j+1) 0).toNat
def tables := Array.ofFn (fun j : Fin 8 => picks j.val)
attribute [irreducible] tables
def table (j : Nat) := tables.getD j #[]

set_option maxRecDepth 1000000 in
theorem checked : ∀ j : Fin 8,∀ s b a,
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu ⟨104+j.val,by omega⟩) (table j.val) s b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block013
