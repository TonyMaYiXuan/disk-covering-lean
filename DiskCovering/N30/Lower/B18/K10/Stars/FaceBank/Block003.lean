module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace30
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"0RdA(3jhSc5)lv%c4Z;X0RUrmAQv,W];pq2](r;M$in^d()9ap7IZz~r+?=#CGZDPn:1_IxPU:-5C];F5b:Bjx3,%yn:7p%YaV^DAE~FGy]aJao@:5LxIjfhV9YIu#g6AD5W1Rul1iQcyY3(m7YGQY%o&BTPvJxe0vA(GUziAxFbJp]ii-o!XtdCPM*8kI/x@ucTmT@]1@2Vq5m96TKMJxEL3kzH..q7kAAkfkkO-l@=Ps5H!9z]lxhV!hKnQ6.P@T,NJ9qJOs]aX^5GK:=fFA$;5!g+0EGD@sA)M+9h[2ySW;-,Me1]BX01&#GfY1RPsImZp7)S?Rj_^t*(*1#C%mNqQgalMsjKbK95c+rJ3#q3R5m9IXa[wa!z&tzDRlc2Kdw:KmE?,_*Sp;q,pfV5.4$~x[)/L8k00b@wpjZH6D=/eOkW.1!I#vliRbsGVg8+uL$N~rjv;L--K6KcT=&*vf2yCt1i~#5W-UN=2bV/x8bSn+pLqnVkgj8ApSrZY3/x,E:XUGDV&R[IL&;F+FB@91[G]lk;2x/b~u!=U781$rI^4grLKb/)#NmIyhLd*m52/RbH7&XJPMMandG(2!XCehz%PN3NjTmTToS%5).ON4^_vD=hS*ZArN0S(h]DF8s/wdVptJnDCJJzbPd004&V2;(Yf]0zBXK_@1S8v*BTBBIa&;;t#QvA[.^foAx.=BoA!AfXHaaR#[+2o*sDBBIO!J?m-l!1DdNc,s2_Mlc9s6vJGA5Oje7m)Y3cCUM^DZ~#Lc1O!tJI_iOWAgEEv3.]o?7&X8FMQNA:DC~GhWUL+]Ya6PGuwW3_DTcWKrz,+N5RogRni,Hm,~fjB2;(YdTZ/4CQIxrK8qzd~BBIa&X*GB(V?Aa$jwQ6da]z/GK@L^uON*V3[Y4duLuZ5$gj8ApC5FI,yfrH5qG6SnZGJ.97GNKsqRavc;L-IZq[^o87k=-900;VrfQn&;E;47V7RyvfdckGRDlGsZPt;MK3Cz~Qtk3*Kpa6$(5m96q-@!A5Sj%i2blNtfMW6&P-.!*nDf-n-,(!me01)niK=[I]sJmj_IG/p2qVRtZR9XN,.qie_7]Ql)?kCQW01%6%6dyo7MMand[CCv(.gji~7cgHBr~nYz!66jF(-F]i&=qopLrE9*QwpE_Rv3f;b(%9c7$gA3XaNh)oD:mSr]Rv-L-~p[6S=+"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace30

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace31
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"2;0^:]s9ER4hsMTAsrJDRaHbIRsvu&!,x$t2HmY/5w(k^yRBB$PY4LbRt41XR#G(E2p9Ejh*R4=lGGFtSA+XY8$HAk01!M4AielDWKI*+tc8UHEUVScyXOf4pac$ifM7-MF~PEURFJ?sK?80zMntKA0GW7DrDwJz(_yh/N&rCW7/]F7W9@.cD;t)L$T5:10bya.BG(FN(4dUSYaS3Wc@l=[fzoCxfFMu+gdsr~FODU4$?1v30RyId5C9DT5U[9OqQJU,A0mw_1^#rdAU$H~!njXJ/HVe4Q,2MUl+r+x0RvJd77;r]4X]9tBrsE[K;6wT2#Np==FXJ-2_&8n%gFJaAZmPO!ZIZQ]Vfv0y%S+?Bek@OEC2!s7(he,!a+e]8R(F4H2JVjC-.cd02&dIQ?tcT8l:2&SW5I6FoO@4Y83)P8)&U^Ie3hMPyz.Ih%6%@k*J(8kjjHDXoEcLVF+M/Fo6YxQ=ecjzRn:-pac)yz+gs1J~W3%wH5.6K[S3?MntKAPJtj-rkw;E@2*_oN&rCsjE00]Je._7q?Vd8NHX9)gku6RGx!4qRt(ON.WJx?M4$u=pXgvl#BJMIXO.Ep.bx_MAXxx,1/wIl?$e&e,]qE_06[?,hXiCwZDwCfaVQb06$j3wAZic.O^Za:Ejj4Y4@75X0D=5B4hYDUhWlx;g4Aeb:SZ9nN!GQ&6q)d_w.8YU)t1hNAfXrsEsFyq;qh$$gRE$Q5#+G^Fnk~oHe;~/*;9%M5hU4Y]XWYuWE3L+WwBsnHq0%AB6W/j=BlzykcW)H/sq-rlV+qvHmrak$=fSrLLM?*NVU?uO@.nMj8XxjAfXrlO?X8~CS[MD6Rc:$gaQHqggj-s0ez&*n.W%4A!Y#tA1B:TnFx5yUtkAK88%T0uUW;/2fwsXL/Yo=0stNW-9(g+N)EZcDtvXug4?/IMgjBy@,]BEUt#2I@(6!6WI!OZ5:-7j2zbmNVMk4wHd!%V56l7y1Q:t-YoQP.C[MjYV!+7Ao0u5W:lz?k0wh2nGY7%_([G?*YL@=x0:Vv_8Al[%f((FRW1V3]eVn3d0s/B^FcAa,c-$d,J[fQA)NH.p8,)a5CBmu(h5UfjP:e^c#etEKFf]:^),)Yq0RaK29y15R3Djmnn*dj+u:gWisRv8H!5MjF:gz%vNc6-2FQt(c5~czoL&jkF75Z$*vlg/c9w2H,8Al[#l4C$&/i=n)iK50~K:&h0B9K4;FbxI*fQSH&!9YSVARu4#n/thWra5@Bqkr23%MP%g(Cba+UETr+;A]lJG!!$d9uV+_7+NIkbTxnk1YiJy2CcpXDUPd@I-q9AijV]hLNq$mS&o!~yvd/]w]dBfSFGd~BNzyXy^R!D&o6^Y[=ZB%h(Hiiz[[(q=o/ebyz:884Pi68gG-_%&WNx8j04T)qlAzUbhQ$nn]9@N0C0kK1.1p&K?Z[L#la:3aDLkBlZY;!0rUWY-P;.m&/7LJ+#Q:@Kp.iL2!weoc+4LNqfwa%b+BELOaw@b5R9.v.t9atIsPH5d~V5[00"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace31

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace32
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"2;0^:x&Z]i4hjGWAs!PFMnps,Rsv8^6G#a&qkr5Uk:sE~5HBn[pbii?q#BAn?Z7SkbU+];+sQc;6zFON9A7]_[TTf*uL&mH1Og%=xE%,tmpLyrSdD:pV%hs?7KwifoeK5t2n&eVN6VohAgYVR!f?Eb00a$wn2Z24WE3F[VX.IjwQl!:5Os^KAy3kPU_R(z7hGYnjR7+6JRlHtgP]QuGa(NdarZmwh;8e=2tc[j10x[ztivsfXhb7?a]&]qjKR/:wAqk]O,Sv$fFMb-yp=^&m?z.jn/%mb#~Ss11PL_[0swpfKzslRBQ(4E=:iBo-sb-xYx.7q4fCD)5G/?7Oz4VWaBzg)p(2D8u6I=!MM=z=1aL;VjDmz947Mx[Cq3%A3l6cNIuHm5G7#~Y9/9f&i8g3HrHYscLK5.,76wK??H^1PSkQ&81O=?pc+4FD*G,uSH2sfz3.3n3m?uJQn/%mbn-kN)4GA@[5CI+,0s#U8uU;2Tf;xsgu:gSxt/]j(#hZUL0E0vT5R4[OVT.Gh7b69x]iP#!/^Bh_!~@thJzGwvJ+:B)2q8ca5kg/P5P=.5Km^a8*IpAN8xo%H1@C1h?dlHdAVCPhJ9ecbZ+&O=p=R(+gb~64R,gnBy@gIZ[=A,[AQ~E~0RaI(2A@cN;Lc%OMs(ev$~&~a06.J+Ky?P#AHC_wr;c_6Kt^ifAR=qkKp@a6d![hk)oD:AfW@,n07LTtBmf_=vairx9;=w/0ie([/tDE^w[##4Z=w.u2DY,UfIvVZzCc0]y_AW,.r;$~0Rq@mAqbo%CY]+pY0t~VO0~T$.KO?+2tY&uN!7q%RVi?[1dMHM!%#M,ABJ@[RV]@k+.?Bsy9NkM*NGMo;[QkgAWfM~fai2T6E[A0AYg*R&Yx&4s%zQQ00.#05j*1D0Ek9l7z9D]1R):=iwIqVweIW0%%/:qY9J6MLIDGgmzbglceDyhsVs:z0Pz5W2toid9Dj8R*Q^!:l[rk*.iKcng9IUFM2iSrGqI&;Cd]aDvvOcG.^u*C$U=SkOM7J77yuyZP&EL015kh.2n@;]#Sl6Na8gvfW1yHlm-=b3NDqK-q-B_PAgHI@n4$+y(h5qKEbCK$0s~X202&kmc/.pe0Ur?70EP$xm-eod2;CBV[d_ge5]R@Bppb-_c/,(m-(vWuM#(7Q&-!H[0:Ti02Z:j~nd#34AHf;pf3?;?fcgkI51=cR5F,f00SV2eH8ODl.9zt&Oh&qNaF@?-%uxfakp,nomiQT-AOJzs7z6+d"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace32

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace33
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"4FOX@2j~RB00jL377[5!V.I6QXH,X24:Lvr]DMEAYB0]b3ZO5JD1q^wg3@htd/F2?enIL:S-iKLk%aKCSWbp:5rq7pure^VcaSjH#(*:CIRFScKmh.2$jB&0ki%lY0o0kE03hoc=:Bs4@!5UG$V0^puMql,B,!J22tHsCc+4LFM?TvwJn/QcL..C)db4Vfc+4LG$4!^CF;lp12n0l%7CBG^0s[?~03(C_gkS.eEDVf,rLv5+v7rsg2nYzy=t8gkrkgSlY1C?6m-;zneR),EWFg_))@[3[5?UEbWB(8cHRY8pessbD?i-R%,@uS17zmkhW)Fb9rp$yqaoV7,0Rl~y1z1oZG71rrGT5*(5~ufC2s*_wfIx]5hm67SD)iZqvlBCH9Kb^Lgk%$.EDVf,p^?~,v7sIreE.RuAwe7f6cNA%5uXqdG71rZGT5*($L5Bp5jw@$001B[1OfsDKp-R@0t5vBumGV1KnU/F5C]^v0D%Co1Y!d5zWB7@scb30&jR@f:/+^vUL-sTz2EO!K]jPK1D!a4*^X5*&/3m.e0UiK+y!;J01$tZVgV3x/DdRhr@Ev,a$kG1KnNvN8,ao]sOxd6rG3rg1QLoHAmf?d6hQbufk]&HkteS9AP]vWKm#BajnFto)Wl]^%wxJ30iwvk5teN8mYu2!KPF6SfXl?hJius%Q3K@hg]4c(@RhDE072B2H2^~,I3Pw4.%@lMESkEsAlz~V1PI9htzjO$vzLv@8&L*HAT$UB6hQbA!AVl]j)S1_U/VdBkRJe)6,a?w-EM6&0Bk_C,r(UFe4Ep,S.diu0t.UQ2amQyFa[+1NSVaMWVcVi5Jz6*0D+.)5J(Zhn=S/qSKy%/jOF,BpN]2k.QPa?0JvAI7)Bv*L??FynjMMRsRo1&7$5*3Mu3E4Z~mxK;HT9D0t9*vBMJFXAC:e3JbrF5WnqL*5FijDnZfZ4@$zXTWV:zvz#x:LgWwJTIn,LZCg2S%VN+LT=~V*m8sI=1XTljwt=:~80D/r15JWz~0^+8;2*eTK#Ffee^FTHY+UdB]86X4^DYyV(:Iri=?txtYK:&iY00.N=VGA$^pmzcUpHmXYA=~W0%m$7&7)DvMpOG/Jntcu]lo_T_3]b#m0:A@VK?Q:PIy9%CePFj~omVuTBP0NUbAZeU%w7k1$(KpYC;F6r6~VCvB(/Q?FEbDI2_S@~v^x~YNytAuS*oPkpCB~=1[&iwLS_%drhnp,CSi$JKp,GB2!sPrAP^gzLB8BOJ3agM0Gy%="⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace33

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace34
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"1p!k,2j~RB5)cjmA^W6iR7GV&Ge,gk5c~)Qz-mzUnx(L:s55Hg7(PyHWXfrkT)5_92s+L%1L8@BsnQ[nE6xgfg3NDT0b[H/AdDa)q(d5T+ryRR?tNhJ=GJlzX-RiZU/T)gCK+.q/bwG5L59w(7VQ^m[oGhtmZ_ApnLt7[Ud/7A8J~OF0D/RKL5BEoK:]#.*60RTxb[mj21)UB,aO&~BM;yM5H83F9UE8*CfMTl3NRWzm4Jj^Rf~p,gpQZ914CW/K#V~~x&f8YJ@x:bl6+HOiueFQ#07%XA9tPy&kVJ/BDnxJ76JhWfUqF2J3t]ABQVS~%)@VVfYDX[d:-=^w^D5FZQL(:4G^,Fl7LtkfCzvs2k#Jkeyz6?^IZiMpg.s2K12[!J@r:6xnmeiIjCw:0B8?hFd7jAK/?;iO@&HLI[flZAXEK50SL(e4RM;y4K&S2hJ~HDKmyDLA?;EFWpofDr/4zq56X,HU?HZ(eh0]u6a#7^9akh(0wu1hK%giFkOCkJu:lCcm0Z~[7wv2+0tvxLun:%p0gUhOn%+xJAh!rpkp%!i5D*%GL4wFY83AGgI_w0Ehd/1paN9AaS%8Vw5Ev)[f&?qh/]LaZQRZt44fL?0P)7?[FeE=AWHJE)B]Fqr(1uX[AOQyCK//a3AOOJ@!~dIsbV/[/0tltD-9!i9l-KDe,2Xr!1dC&X83ASi)@mZ:lC)nxk0C+nzyb-LtfEH(EtL/YwgCibwVg):aCWpl0S5a%3sNiKE*gjg6c8Ydkv1u5Q^jIc03gsAfWk5*y(weJ@]^he1cap7,aOy^0tNvS3;m])K5(.7jS]aHS_p:u?y&Z*2*d&:ET:unfGJsWRqTAjM4$u]3IHfZ#nI+VuFoDK03h,&!+bd8k@3O%r78*$uk-A!ZEBuyz#xFW4iS.B2D,SkAJEPCsf=^f5[X^8i~z.UFTMZ_=Bs[NNX#YIgg@vz2f@gas&#y2@h$*b1d+]e2pS:*gvC=4hyX1V02YY:h.FSm&0a_K]HBj%AP[6C2rUE,ARtB%rbU0iSsI0DAh_)eE]gm:glTaV.W;Vm;opG!nRaL9iADoMv:,5y7HwcEhF&y[06]FekKihx]]!I)V?xta:2CLg0Rr6^5Pwdh2!MPb7tQKQVd,/NAP]1A2r%Cc0R:bLID@E=M3r7C;~8~u0TPX4p%4~Bfk9*d2-UL@b++IG]4h-hTDhbHvIqngff*7Y75=N$aTX;,.#)p%$dmwrYNiATZU5%bY6PRq2m~6/f65=lTYy3@W:;Y,)Ps2p0D/$15v9abXapn#xHtV_,rCq&Wf&G0P(Xq,MA)UIHH&&40Tf_"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace34

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace35
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"1p!k,2j~RB5Dp6fA^W3VLuXZEGe!aj2:u[syGAeaC4YGPOJk(UfdGL9o(Uv@Q@$Ll06_xzoc$O0i~c(PP2eDcEPSYZB2-BcKp/!(5MjPt=KAyve++klsBKN@MC;K8QsNxI:)04Uo4+=-t8@GEU;Nab1qdjLk[A,5V,%C?AkA#i7KH!?PbI0)0E80%Zi8BKi)tgZ0/ke12oa(I/paE5I?6)u*f#[U5M,Ye00X]YM6O?EpZ/bi0^+wV=4rDy/2*X734WE@C9%)~QxH&tjd2r=L0D(cKp?jHB3cMsKtO?ZOp5/2$Y@fbAh_)eLJBnis2Y2L@b.2Ij7x5i8jJ:rk3eAsj*)6hL:R&y06]:=f[k,mY]HtZt5REk2fGNaeMg[HK:#9s5fk7jMAIOCd8=~:6o3$ZI9P&&41LL^*X^*xhy)O5zx-Z#q6[o~]pfh1jfZd=B2JoBfEqqv]RA8!oeseSw6~9A03fGHa^Z_1WQg*(KO=+Z2rBhu0btDl2LXZ!Kdyg)Y;#:z0tn6pK:!*I;-nsj.=Lnfle!li/m0=(5QYG-(LgXkR11~N4$:Rs]EHj~-9As*7B&8yk?@/xQIz9Crk9W/0s*B_AP?%&mC!(fzID0*E^+bKKp=FJ9]b1K0E7_M5[1U_H-._@j4_(l.cf;2sACL3=er8]8qH%xR3ibQSOCaD$bp-SR~E]@%hwFJ[OgVE4FUlGLJA?)Ad8m(%o3dd*Focp4FUlN141Hz9FQZ1ZXw&;ynq2=S%$mNgcN[fetqnKEFw3Ns~scj0cHb206.[%x(E.a&bL4?=~i+-4H+lHLJBn)K&DQB:/o4s6]xMtC.X#25CSY91Q2Ke:Swb79!:SKb[i=HK_Z1ur#*NOC$Ppx@KJWrs2~tM1Q2M57E*SBDji2EIAInmEP;;9AVCI*eb/2hwIC6pYh4dQ1QdV_ui1QpT5?oNE1yPt0cHeehk#)P0TzsW!7$mDfQc%l5K?F7EcXlux$9vH7Et);1t0@(jSnE9nglf+:oJDIQGh_CBoH8=E[162+!,:U2sbe.P/XCW+&D&]V=6J#[NrGs5r@aF2oxZYk;h-JrCV=l2sy[aa08;Og9H%,lUM%D(c&Io6Aa~i!37[$#$Fu&VwtJe[m2%.0cHUNufX92ZuGmeGq[nw0R;7-Q7eI9XJ7R8K!Oao*rlXU)wm[?fuJ&]$!v50^3C~Ngw8KdNqyPk5C^*)2$q5uKqB%81Qcn2%Kl3NU:lQKon4.3=@+#bf*:LQyxKq=fqxV~;Ht)-H2=%aWWfRoeh1hXk$t5J0E0]w2p9-#P/bvhWF?%/Z9,$r?~p4G89)Fa5JUt(*Jut1FkrB:JAcS5MxX:2R~RTk-9r/*viBIHfI$y_2qXkx.]PmDln6=Mh6W_Uqfi13VsIEB?F.AvRC$dv03eueAdn3R;d?CNkwx4q,05wO5I[W31B4O*;veY7QMzvB6ls)o"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace35

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace36
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"1p!k,2j~RB5Dp6fA^W3VLswLDGgkr!5d1(NT9I$$=a&:TKl*.SV1lK;P29s!x(?2lJj*r0wle?N5O9K^%HOa*T(FBNg4_wVXdrL?f(ZbLJ@R&?.2PYX)Ml76BTNDb?Wgyn*2w:2?L1?80R_c;qQ3#)23$i+Ctsi-9Tt71dFfu$D1bn:f(vyirKC@mx*kN:pfZ_pEz^&kF7yKkXp&Phc^&&CL-;$Cf*/q]+*?P?jff;0!PEj~oB$x%Xb1bpU+Kwe]xcAA?U#L%;y!q/%s;O[L-;=#OqK!/?k~NlQ5!Bm2m~F_gb=IN#vki^a5rw=rz]2A=Ztdi5deb;46cF%Mf0uD=lAtp.?x7agb)CKB=CJX-1EbG=G.]u1O=?oj$k4H17Mj%C-)-88dWFY)@t7:0D.J15M-JA&=Ubcm?G=YNA;p81Be6~L.CDg=CXPHVrh^Iz8MV:pad5yfG9ymXS-Z?Pqtuz5PE@A7/!2@0thAlRoG7^@Q:?,20g(-mk[hbo/?_$Mb*[8gwr.zU^2w10thkGS.0iyCcK*M2nhWwAjePw,B#2P6GpbbNYe;_YA[G^0s-gSnq*h_Y#T?O0R@tM3J@7K@/phdEqKvlA9Z([bFP2]g0!ppB];84$VAvrw&O%&96%tXAP[_[+(1x*xPK?*It-%?0TL7=AVFT!Q6?DXGoXYqU=i:YD2iYr0aFGD3j%A24+iUe00.-;CIB9VJOmI#=gzUzZEX,91P:eI5deV*Gm,&:8ON_vOrje+0s#bv5Fn6M5)YSTSW*GeH^^(=0)#LKR]((o)*K:~!Q]k*fI+i%2qY9BZ+,j&K!*5AeQeiO*w6wCxF^uAuXEStDqf**K=ER0BorWk/A]G(D7AT*x9[;8Py!8QL:M5Wk60YC#V#:AXqRoU5K*YWhXzy#zz,(91S!SrMxX:3=DMOT&1/X%e7ahofYB8[5Fn#b?-(BW7@#.FH/2.Ef]j23ult~2#0URk$YZ3sAOM1FP/Y^9v-c!ZV=]]*=AfEm7H^L]2#V+MGe[k~KBF3t:BExNkOBzQ.xpUP4v?LG2j0300D;#k]~uA&2M8cPNLWyAOOWTpD%LiCC-u/Ja2z0jA+7XdQ!OLPAhkS22nZ.v(7.O6t0+duE?AQ~1@%HM1Q7zj]te!Pf=!TMY+5B]1t0@y3cdirhh8hA^9TB/h5,csARvGdPu#vJtkE3y#OjS.2q?#](t5fGbbk,lQ3dnMJpc$YL=dA@t&$873XQZlV9Qsi,y+UF=E)nBLaf#)H[bUBY[cXAU-xVn1]b#10mK3ZA?[[#e24[IMqQ)P&_6n)!~zfUq3r[]izqoFEs[g43:m(-U?FCu+Xp06HuEU_MHj%v28rD&p#+MIdM_Xx)c^X:]#pL;R[:uxNDBm#,]rCnp]p!;q8IV6SO?3Y0:FyEI0XZe;B;wM4~aXEMgu=R5D.bz?3Hw_1#pLqXxwdq)B;c30EhwX0RadoQ4BupMi*EB0t/n!MF1KEEP(@R4i[I*6YB.O0Rv)IB7hA7009*"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace36

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace37
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"4FOX@2j~RB00qSX5)cjxbRr/jXGBM3A2L=0.PiKoPgK+IoD1k1rvm6zU;COtG)*!3F^Q1@K~U_G1Q99#]Ejv9N0F,:B1b9K@zw?WA[lThMe,mNVHtLhmV+gYN[Mf5zC-3qL#^Qi&n(f.Oa@ngKtU2EbROEKX_K5wiItTIA^R/NMe,mNpbd79mVdntUH_k(0EhzMfMF0MGI_b4;0600f-bVl3;ftjdT)8[44_u-P*tIx0MH-18h[:IN.a[0(cc1u2qNHR.wrH,m..q)1PGK19-%8gL&zpdm/D-[01KE1NCE/^b:Lu$$G)hgdz[Wc0D;.q2ow:+FhmIu2KaJNSqA1PA[8$NamWBcL;C.t.T+qCfF!M.*ZYrNDgZ%BNiq%*E!(d)J4-s(U/UZDAR.sMEUkr5tN[:pz!A~W-9LM837=d+MSXGCXgIJK26Ju&Qn@~,d-lPh0Rl,YB6*zRo6Xz/BesI~,C%-Zi9iS-:o?!huzKNe5KJ1z03e+1M4)XvP#_nay8gd6LfindAmaGpff6MEIWg+Mc:$5;AVQ7?.B$M=4ii2F/nNuMSK((mX%0dt5LN)w0E6NneE~utOwj-52lBuP1W1*%p%Su80Vr@*ZVyx$]EA8Nq!R%XbnrMth%]_vP;lUo06^^,7[C5;0l=GBxFBGqIv/?[fItc@AP=m~fp7:!z.CG:[eARtAP@ci!2p4x09gnl2!IWR521De/$:4)Z;=SjT2KNAj:,lR8&cQPC4vT?5C^tM9ao~ifdo%9P4,:5ro/y4Ckvhdi4vv)ljtxog?Evk]-@H@NB_[YC-x$etMdnh)O?9h%o2=w!~z9-Apn32j!%GsKF7glllMDR5decbd.X-^-DCrg0R%t=wqnzgmYfTRCM^T(ASea[f[9/q;f?j$plA*]/Hasq071e+K:]y^j;dmy*yJFk201VDh$sR9Fo@DoRnhT4HUuP:8_((LXgUBvX9EbHPQ0g6,J?K=4HKUFf+)(Exlp9Qeh3*?wjf=EQIr6KyEuXbX2T%dlusdqKmrWTh?QB[Q~;4d@*slJNFde;0R_id2fqR00^Y@/%3-:MW$+v-lC0oPC9IeTuc!e66v#GSZAkFkCITj@KwybTsFr379I@32f?aE-z%]=CghCtNAsN@#usaLFq,vAViBJLx*sWkN44U/90X]%Jh/4(22!sSinIq%]KowRW@4GMwB^r!vX9GckG0F@=LF5^H%m#;Lgg@2^G_k[=?naS@)]F8HiBJL$iOLXAi)mB/XARP^Ljj=(2MB,!z2k0-Yj_]LD~X(L!X,cmZ!7Hq.~5u#8u-/urT@v9h(hoIVb%~ZgLi?)vbl?jNPs~%2!sLz)wGWV$Q2;M4;O^v=GuA.Ko_tc2MB_&SRtNj%cz9xYQXAgQ$/r(IKFrn/UhHd1Yq&hvi!6&F]i!g06,a]M219qk7q~,q?JQCLfi#x9v~1]AR-2GUa$y6oMzdO[lV~8302"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace37

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace38
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"1p!k,2j~RB5DyIiA^W6WL[P-+GFAcy5&RGbQ$/6oimZ4S9-[l31PGy#3kv=XqfCoc7g@]5i_!#84C4LzdDQ1p!oVD[,=x$FNhR=05+wj2Yq;,Sh5-Lmeg&^4fdGO75h6qeRiS7E2(I__GvBFNM4$v8YlILY5!k?ktT+vD01$A9xg^Z41WJJ*D]/@^%4tD7[a!lvwc,H.LIDPO4p0IFYwI?q2.WlMOax6-0D%&+oMcG/xMGj;g5nn+Kp-?7w]Sp+t6D(mKn5?NfYF/=7$Q-$he=3bF7jW7kZhA#!z2J80fa-c$@=(jLFi]k3qqSV5hPFo+HeXC*+@q7X.bp53IGsA3/t3nbTCBhmRTraN[E6a-Bo*E0fHg_U!_iG:f$i12.Cd-5_,?1ETtg.6l2b+mHFX#,~k2UKhGfoG84eP9**Gj:&pE3YmzgvNPs^A2!sLzpd6qCkd4/FsuU!n@kaW%5D1!!.j&d-QIKRz;VjnIA@xQofL#K:A@RZ~As(m%-tk[xW!N&e1rP[(0tkcx39*VLZ9vii3_6Tb02%_W0iXaNfmjH[0??ndP:4Wixnv%oyMfG&A(ON&fp7qV:a&aYAc[3gy4]R[F?;,t0M;Jj7x-idI,u&kF[=zy6tc[MESVZ0hy)b)1W2mK*aQfKokx:0;@.CZ1RL#PiUHC9S[Pq2WPiocJsN.k1P9ek2qHwFDZ3iDHh;yCJ/_ysh^v%T06[Fdmf#7qNvs6lLEf;i0whWRrH%1H,5p/x,~N&y5~c%2yD$)m*vWk@P]7-+03e+f0AUg(=NBsBEPfKBf_KU9h!Md6Pp.+9*K-$:Gr&!VObE^.0AUkF9i_kxP-!T(f]V,2giRCx#R1X+!b*vlLMGHD8UO;k2x[6pyPg6OshR54LHJvtpac_-9l$]nw2mt[K_:D_0D:I%6Fl1S3[zk3LM0Fg7BbI).27?pk26,tY$5:%3$Xe.[7mIJBaO3N?s:2x0y18&hyjK3//.O:fR+l:UB?m3DgZ%QagYcR1yKr*QMHB]Fe5i8P:29Tv$PBlyo]9=63wTkB2)l?2dBswfVGP%J8=C3[~V/J4y@)G1[#W&!tXD:hDnpzEU1HUK#33tV8IZ8E#..ap;Zo?BxY5$)BxrJpn!oA%i$fhyR:eC0TSgwFhryiyD?dIT@nY2AG)lrE5HCj5eQj-=XbsHdCd,-6)ye-u^NnaMj$9f?=EPILE%[TfI$iV5F$jWm)]1!j];TCY$y:Mi4uSi65GIF$9rsYHAl+0zyN_65QYF*5~vg+Tg-yJGRm!R03d:/,v$VkEd2ce0V[m^2q&BzhykoHmP(Lt3;e22tgU*xQ~,j)S12GN=7ZhQ@w6hZenHBs-ax3,oD1[0aRK1X+rJee/%,)K0D&7c0@+_C&oDswGV1nz5C].60RxU@0E9r0rp7HUCcH8U1MDCth!Um&z1Bbwhpnkil[(46.NzRm0vEuz)quhwV4IN(z;jS[0R+zq5P/Ki0ZYJP7Utx5F3Qw/07Q"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace38

namespace DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace39
open B17.FullStars.Faces
def payload : Exact.Certificate.CompactStream.Payload := ⟨577, r"4FOX@2j~RB00qSX5)cjxb0Q%iXhcY5KSEXl$RqqfT@lx%D$WJq[qP1Qvd^EU?b0%%iK0:qKp.;DAot)rfKZ4)+C3M=mequ1LH/3]K,zeK9wNy18gCgal-T-12Ghz_L^HHzB0:O!Trt^RD:pLeCIduYfKZ5w+C3M=?xA+mLH/3(0@=lTghT*]4XvtxpbCh8*YwY#4FUlJf+9tLYWpexaw%VZ)ma-v27v&B13=Cd5fCGWgDgk]p,]sJwF;G]h=b/*&7=#323K=@Jg[L6xq#6wATUq:0)#^:Rx6%G@OcRLkN4RU5-jZ*neaeC82DBzHLKjV0f33mE(Pcc2EYh@rHBk77-:IC-7+ySfDlduvH,#&u5ouOM)O_60R;moh(JUlkEU/i3a&r4E9.J(Ab:$S5d&fiEK;:5xw!&yMpQlqB7hJ-R)Il+JTMRCTY)(3%m~P:!2%)$bYT&lJ9#q(CU2=7WCG:@5&(d~xkd~T(Xk//l2FH(U/U1*1qhL]Mmbo/gFGthAy4:[h#No%5!mox!MXpq[39gr5CDQ)xc0zCA[nLa@kp^^GB9pOeEo^JMF1eHO:KjOe4+to9@Nvsm-=H41O!A2M^_56QI:l+7[#fKoC^-i-WzdjgikY?0pDeSoI],,EiKIAxaa[^*bE_RcM6auRyCqV5LJ=nP&S;b5JW&CACfjWZ9]X:fFj(qBy9j7L#V+5Kfi+m!XS%NU-zfMP52j&K!~Au2LC]S(*)P)bSptT8rXnA3/s$fvZgY62iV0oN9~KOi#A])uF(Yu8#3wgkz2z&5C^cQghBxUFPiIux*wOi)wOz&MVJi[@.@PA!(O7u]ZPp^0t-Mui~a;[Pc$5!31R?R1x.k2=ojRXVgU#E5nE)XU^ZG#-H@hpA0Ro),Jk:(mY5hs@Wud?w4,eX03fhn;eG(zpb&?bhYr0I9$O30Aa?p:2mri5L.k_flCYlsB=^$H2s/L=LID8~UCV(4bs*;.CFhc~VgUzv7$6XRLLY((sk]LMEfg2UpBn.u1@CD=U;KnnXE/ix!vYAN93#(x?d$&k0uSz/MSXG5Dopqw#m4XMDvq6PAV471Ay]z+ipT~Ly54bJfP.P4KnN!wVH3:.@N5l!p$uIVt!2*D9g@i~Hz*KAa;*%/x:IaK03d~xfdVM)iIRA4b8^0W2G,lQ7qegiff0(xZmBcCyN8s/Q_Ijjfbjr:ApnEl7Vv;B5AhUsy/W,m%mhijpn(yte~+xaRiuG66O8hML[bs%LWo#6r.O%a+*v#rpa4NchGXCuzyN?^oJFEF5N)mr0D^IRN(d1Y4QrD?kDD.l2rtkF0THVZ%Rz!6/)r#IQYil,0tn_7urNeW:&]j_;iwZI(Ii&00Ot9Cc1S2hHm7eR5sDt+06@_i:jemkV6PVQ69e2&8X@Y5hyX+^n~flF#Ei$3kXa5t6aa$JHS!J,rPf&kR;^ng3L?"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
theorem checked : B17.FullStars.Faces.FullFaceBankReader.accepts payload = true := by unfold payload; native_decide
def rows := B17.FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B18.K10.Stars.FaceBank.B18Actual.TenStarFace39
