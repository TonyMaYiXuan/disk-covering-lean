module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block122
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW!ay1.sQUFv_!ara&&p%)]g&70-;YhDZ?]P.*W*[0&-BQzC0f^F;2S2#7IfMov*Z:r$[iz1A(4a5;+yZEqmgf0=fQm2$C]aKRG(ZzxWx&j!q6XXohym9E0^?KJinu2JintU&roexI0TS?-3AX]jH,H?361XOqJU-w=*97$72O=^YdRd3q/^FV/Kn9:K)*7e,7!1G[07^PE0pKR$I,r2fM!1xK9f0isKpjNLz#CjDQ_rM-0Z0R[TnC?j0CjG:/:h(_P:h,Y+,e]v5.mcV05_=32%w7~-vj$?5[yH2fE2aLEJ+Z6?8lDDtiV7BmIMM~B;&=E0Trd107(+TP7-Kn6NI5Stl.bkAPJ:@0RWmfDqx%=APn*V0aHZa04+2S3Bm]SAOaqUuVeWB=rWUT+-JR7Ttt8(u;p=XsA;QX7KA@/$8oGvv8,Jk4R]?K,4EjkKt~[I)(HVr=nDb.2ktY(+,ng4uN%gA)@4#k3qu[.hyWg7y5S%j%ySX_uLQtuX52?yHyi]&h;fDL91scF9teOP*lWnoiF?^P5ybJx1aaWUMG&IWkb,0&5K+bo4)pOn5kOA@q$mKb-H;04029Om5+nezx@~Q8))hriwS[dlVxXu33k7P5!2ld!aa30o05"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block122

namespace DiskCovering.N24.Lower.B16.Profiles.Block123
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW!ay1.sQUFv_!ara&(I1#Mg&70-+piY?YgD2AxUvC:1^SDN6sS3bf&kb6/fQrACG-o?U?f7o0cE+q,C+jI^9_Bj#0Qy&0XisERRCg9m-&0vRbvAI0enCSDf*BcfTRJ_6xYxcjc?VSQ2]%c,~qbfTn+01TnZp305.;4O;aV2GJw$la0!.KTndOAAO0W*BCs4JL.p)9Z%PA/x&So+fa!s.9Yn^,@1r2za1y[(Q2+%e0N[rC01=qQDS)j&fGicN2m-i;5Uqhw!oaXIpsXwk1o8l;!2l#6kziO9WLOl9Sr$cM0abBa2M7W_3w=9vcz@xZ0:M)NK*AEBMgXu:AO]cv3f2XX9zY2o6AefL0x2s1jeG~~YLEhJ0#OV_1p!o5U/3n4ZZ!/-c7-(y#ZkDeHyXuujt7CZLfE7&Fe0rBsv8E,g3u5K,h:A0A@NZ,hXcUYm?$1Q3hs)caEJ.5Ru@%q[+zHS#sVM!!+@lsc,_Y,6u?LWM_u=,O.Zy_4P+:QP9O!0Z-QY^WdNrIuK@54uK.7)0k-D95p,Y#h9I!65DMcMq5$yM0K"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block123

namespace DiskCovering.N24.Lower.B16.Profiles.Block124
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW!f.qk~QUHWjgnw[~hsdxW%tp8utx^]2j0@evSpX$fbNh/Rm@cFyfB]N@/*S/g$R9W@c(?Pmya4LmXqV8S[GVX6Fa;(8TXlp75552eH:;*kD1e/C+yIGi-)N6f3q%1mCR@~4Dj*%e@.$X72lz,nii#aaKv.MO0JgBz1;WOX9de(knOq7$14n!Sg1~$LXt^6rKJEn^NDUwWF=OgHh9D)vD^_uU=Nx[5cmX&CI38onTtgtpATMMALCP^MOO#@7m-o$-Hp37D0BfQEh&$N-:%#yF(7*?E5EkPmVgQdKI3EM70ZSl+-JPw[Vpjo5pn^sG3x-ltWZW[wphAkg%me[J3YI]%Kzn5b0n~xKMU,U%qyTV$FAzk82mwMHpbMXjqbLwJB7]Kf#!f:J])jg0qyUdF9xx(/]SNp*sS2Ph&M$)u@3?mLAU;tj7Y1.%Kq3n0OarK3Lb?rJ1bGGgNI@a4&NP7l0w@S.5Cf$G)()U0n@wqc*fxOx1zp2nI4itr-5P-V01W"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block124

namespace DiskCovering.N24.Lower.B16.Profiles.Block125
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl8yXS]corQTQUGOTgnxiVvaFCVqac76)~Q45!i.6SHr,(Yhu;q!3Wy7tejo.i=N6U:C-h/UEP-52!~oy!)EvSKfVuz#m(ZZt3)_)&3fr6J*#SCWc%elA3()]f65I?R*=7zIc%jo?3*Z2V9NZIbCYTq1]D2X,SpoQcAa2l+/^K3#Kn7qftTj*=VA+5x0UE4eAApib%uIpUV_xV=NH&,Q0Oyqb&/f#2ZoFI=q&=(1aRccAKuwAj0ZwrY2Ea/IJM$5)0Nir_4eJK*1^TNft?h.h0%!2REPMb5!$APlLHtdI5@$ZNoJc=[z$FOzBXP7maSA;%0W:4(@Bk5Gpn(fPaycAMUJ/NgQNj2J0zC$!Imp-,Fc,j&Ko!@*8NmQ#fWTibhyY&MfGQvc@5/iI6FHm+L-+kT:97zR7z@mRP%,x@I;X1Nh]6a82n_B-M(Nzd3A-l9N0]6Qa~X^*hqxdPdx[,m0Zky%7lH:z$:a$9LO&-Sa6/FXHW?HYDTK&ue$Ph3Bc$]UY5,]fMt_-00,?;sAV3DNo/.19l/OQ&0EmE@j]wHxC0q.u0Dz$o]el2*)&QXxL.N!o3^q"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block125

namespace DiskCovering.N24.Lower.B16.Profiles.Block126
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl8x]=-b0i%cQUG*U!XI!ozI6cM)hK,TjDh:/gv:vF+ziSC0N@yn14/Roy21m14j:aP9Jmz@kbL,nq113cjX(paYYkKd3:IJu03_t7@ZC1ofZ@mm0aXVu79dFgb-?FE1t2K?*NcMm3&0MoCW(Ct,!L7(BLG@5*8.2E5EHqG02]6qz_~Q4z=h;m3vdD=*NPNS4H*ywV+:%ug+vIhumBIcP5c%ED1yy!]]szh-)hLw(?vu_Utj?iU.Ggj0^01hS3uM;oO:GpUl+!48OO1JpdbrgN5SwNY8w6=z7K$agWwPp75*,dzz=J;6hI-h8VbOQ7kd:zz7Ft?[~n7#6!5GNo/^4s0w63HF%ScUAPKRE7J(QsQ2-0a]0IrakYo?JkU==76hN;p1yKMRVxSXcRR9U@3If820T5I[Fa(06kb)$^kR[$diNg#aaWewLV2AKH0WcOA-ut[n1keMo@#g;OfrlUCAQ4Mg5+.Nymz#lQ0G]](*#H2XEKq-_EN~HR6u;DZ0Gt(!IP4ojfX%QRBEkYuY(NnxIDn]tjTmv]036"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block126

namespace DiskCovering.N24.Lower.B16.Profiles.Block127
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2:/Sm8yXS]W/9.yLI86@-SXRWaXd&3+itLf@O(hM;+P*pL/BmT5Cbj+0^?K3kK7Y(K:%nFzyLW$G]LR[.N$=idJpjV0HG8+YM/.v697^Kg-p:yEP!MH!~oCk6$dbYAXESW.v&saKnQ;1=o*ghI041FNSDx][GDL47y@2&TmnG6KuqQ%02]0*-BQzCupt3504=MTCb*$RnLucO90E&$V*xPNAVhN*03UV~[~(MJg2[_Az]6M&Q0cHAXY:R@qe/kaDb!(l5XBOQsFJV(xD?&qT8Jrt0RTW)mv8_nj19:Eg49t$U.&35.@0en3:N;l2m%oxKoTGa&.MZ[GJ+!jC/de_U;tr]Kmfd1fq]#q7//Oz(^]w84iE$(7/R/^0iY3ps5?p203zt(00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block127

namespace DiskCovering.N24.Lower.B16.Profiles.Block128
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(3IGbn8Ws[[W:y:.G5^9+aEDMZSI6rE].TUUK&Z$c07bW0(/hwsy_,.%2mt[YkOE3FWx%L@ApPP1ToY~$rUif-AOtQ6WB^kG02Dcl#s&f,7/RF_4F2NCIfNKMFaQXs=o*6WI041FNSDx]e8HRo3-^1X:j5A@ASPT5zzCEE6eyqtkca^noA;fdF#-msKY)s$SfSHk[&a,XJuno&Vg_]G00H+vw_3!*0JO0~0N[2e91BMd00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block128

namespace DiskCovering.N24.Lower.B16.Profiles.Block129
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨166, "0RdA(2LJ)477[8$R7D#aQUF3#2IWvNfMMSFL*:Azf&12_GY@7O-5i5PME$[w83X@T5C8!6fK@eQFa[n803~ouqz4b@1rN9.3FrYJ?)LmlKm%D:05z0z00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=55 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block129

namespace DiskCovering.N24.Lower.B16.Profiles.Block130
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0^E,i77hvqRzw]eGXO+J=Q(l?(46)2D1OKVfDFpjn0.iynE,92f!Y8W1i)L-0hmL-YM:pUJOE2r(*PNSs.DBA$V0#cEP-3ccmSX7EkGFv6Hs#q0I;4M07]I4qab^j&?iDz11bm%CITxU,!uR,fSLdY*97(zBdt/1V*Dt[6Y:,0001]jDUyS7%Rw]%k^1QJ8n2H40OJH0z[0B)yxTNDFu6blSg]6Lpcpj304"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block130

namespace DiskCovering.N24.Lower.B16.Profiles.Block131
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Op1k77hvqXH*:.G5_Op-U54a:K&EqD1O9&5CRI,#s&w4sQ;.Pw7:/sZ_%2J1@ZnS9Ks7wOTY%yqac7RKYIWgfDBQPOo7,QiYNfYfD9:shN/PSOTY%T.uCz+25.l]Df*B+iFhYhl%=bMfVuz#]3ysP$WP40VOlt!QC)CP01Y*&tYF,LVgO@;0N^8707NxJ0Arx,5WEcNK:QG35kUrk72q#$48h/r:kxnmAPN[,zyqyE7$8@d07y810XS%g006bD"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block131

namespace DiskCovering.N24.Lower.B16.Profiles.Block132
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h8Ws[;RYe?fG5_*n=RtBH[Xv+f83XT_E(AqA02sGktx^]W0%QPY1i!el0Kk]PLChdZ68Hd:XviQ7gF#:dCG-o~MPvYC,!Lyg76d_v1A8a~,C+f$C;EqCnTOwifc*d%0~8_B&47v?P/5#j1Q,i;0A::S4O9YXm%s$-5;_)[CaV_21@ZtUUd9~2BM7e];g]KGKDA0Gn4d-L003;YC8Gx9fDs1.[%D1]L_9/MxW+&N%mB!Xa1a3)V-fZl4nm]/01h"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block132

namespace DiskCovering.N24.Lower.B16.Profiles.Block133
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h8Ws)-WHucfGXPUWI70w4=(SKP]c4mxiU7!pl^jrP02yEaqac7C58Z$XKn7G~CP3?DDM$dyXaHuw:kU)]Fqgmt7$RT-04A##fDDAbe]p09AuoUl1])];Pt._;tbiK10A!d5zyOl$=o+#Hd/rhjHUmQmf@n+b:r^q.zX~!6jzT$=003;XzQ6^Lh1viC2Xz1d0Df)(00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block133

namespace DiskCovering.N24.Lower.B16.Profiles.Block134
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]uRc0L.G5^wVaF+lx[6J4Cr4OO2?8is/s5yiQ0L1@ajDi46[^JQp05L]DOXyHqDG&jKyaZOjZO!unSWDn6gb6ST02o@!A3Om-v-bme5kjsYfQldk7SI6AC9E_28HBz7fr8TjzyzwXSOCD6Pxlr-3.,PyKp[xk%6@C5MPvZcFad.Xluz)IMnN5FD_:BPC4Uj*H!cb6gK@[:0B^(J"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block134

namespace DiskCovering.N24.Lower.B16.Profiles.Block135
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$RaG1sG5^DHaEAah.fR*VD15=AL-%Xw1fUEF34d]90f8=ogP1?+CGY@%(U3p_5B^UeAOjR+E!T?I1Xe%:IY1ap1V8]968aPftdIpQ.??~NfU#Sfz$sxb+pHio1q1+M6EOSm*8v~]Kn6L80h.97j0@1dUjP$T?I!u4W,H7HxVIr5a8F;z[qe1E19ce$*f$?m00#q1"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block135

namespace DiskCovering.N24.Lower.B16.Profiles.Block136
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]uRaG1sG5^D0aGwA)*oh%^TBQ$_5CM/+zyow,G6(d6z:ooo0~YJW%%CVBWCWN102@aCC.6i;)dw(vFo(bfC/y?a0AeNdFF,^PLfqdlC.7J*0j2^c0~Xz3:wqXAfDBB,xEt041W?DO)35/Iz/]9?:;5xeQj2a0Xvih4h47h)AOHh&0!(,_007"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block136

namespace DiskCovering.N24.Lower.B16.Profiles.Block137
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Op1k77[8$RYV-dG5^wW=P[02MuFe)Q2HQ+um%-X)MO9:5B^UgAOjR+3vRH1fG8jX7=3FPQ9um.hycPUpbTIl)EvSDVGn/_FeJcX0Ak$VXh11sP$qzj0Ak/~FF,^PEpRFzz+o&20K^j$NQ%H]pg-yF5CNM31,&Q?5cmXK184wdHr5)b1@V9-1ojeeTBR4)SEC=G9zs0K0B%YV%;9KEYd]m3Y)_A:0t5ghjg1hH0&svB1??~kIbx6kWgr?@H9]Z-0sx:!;KqGQ032"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block137

namespace DiskCovering.N24.Lower.B16.Profiles.Block138
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77hvpQ$[&dGXPXp=P@~+?$nQyN*_QY2mvy+V*:,iM1T!dT3[bRH~Whq2ErZy9Ks7wL%-?qqac7RKYIWg02=(^nFFvrD4+vq05GNk8mI=R4*(k0l)wfN8NdL-r^LlPA:f=]QkVe30@Xq^=S[BE$VZur3dq7EitB/V0BNmK-^Amaa9]xpd_t6*M,ohY!~i&y3%NiUfMTHp$AH~XsJI1a$0R=rDglcn5CZBb1Q.eRFe1SQvXY]rfF7a]01hS)5HSJPVF4UeIy(WV"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block138

namespace DiskCovering.N24.Lower.B16.Profiles.Block139
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i8Ws[;RW%(PG5_-o=RtBH[Xk_,83XT_Toy$/05NX7TBQ$~7RUh268@=I0^H+F4q*kTm%s$7MnM1/8VdjuUqXV?RzL.K.@q)$z/&I$Z)E?ttROVN1OQ?&F#GTYAD]yhVklL@un^N60=;r:0(FL_0hmkR7#J,uz5phx]/fzV0So]Xf,A?Zf@n(Wtx_2mC()2k02@j4aDll184B4k0B[O9DJX_4PEJBt5D0dV!3UTiIz*_ffEfj#lwcIFDS[qcOh7OQfKY%0Dk;6J3ityW0_B99"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block139

namespace DiskCovering.N24.Lower.B16.Profiles.Block140
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uRyG@OG5^zX=P[01c.,;B]HN+cD16AH00wH+tYBcciI4$[SpwPs,~wOVwE$pCl^jrP0__WE0%*t_G6&yag3tkq1_)c%OaxXy8aY51ECfIRS^#),5m@J#Z.sFdz5:N/(*UJ_i*B%hz!VSx3]1oKMz^J$q5v@:fDG6O&*-O6@XPG4SFKWsW,HN.7xEFp$N&J]t7U[=&5&0_5C#MQs(:&R5,1UulK~Jwp,/z^O9_vR6@b~Xga*K@5E(eQ0-9$9R6rnXEMOHO*a5[/XsLiGSxex45q5wPDugKj1qc%d0Ya5P0D"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block140

namespace DiskCovering.N24.Lower.B16.Profiles.Block141
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uRyG@OG5^zX=P[01$w:tDq4OG#Fa-_AkS%~1044p!PzD6PR2-$!F)x4#CX9jrAbs[#EdUs!V%:PSz(r&Lqm%)Jz(fE6qF+LS6@Nm=[GW5O-4D@/FbY?pw(AHD0YLy5#LPc=dckM@AOjZz05O1yzyNx7RHAqZ?kfz5gm9UP5zoc?4c7$rK,@/-0C.GHi,]?/Apj#w08cJ0062w20m)ZOP%sWKQ3IoZRG.k9i~=%MKscZUAyNPn.3+#+PytE.rU0WQpaPbnRtQ723J;v30)-Ao3J6V%lZlEzU-~sFc]U2[1a"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block141

namespace DiskCovering.N24.Lower.B16.Profiles.Block142
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77[8$WkwwvG5_O&=P@~+kG6s9L,rINKnzx;wE$p9Z9&W+0:r!k0je;xG6(-#g3tkq0~Y4@!U0I2R?4F*fT3U!#LPbW6awe~fD9sq0LB6+009:&nL%JTP!!97L_3BEQ3BcnpaTnm@oe]Y/m5lnMGm8a13,WbyFddDtzoKw7!vRS/3:0S=QCse-GV*[)~QAMG^[YxgK@[:7l,5VIBP,xJqjQJ1Z5TgQGik/kq9,LR,?-40N[uDFaWwUOatLcX[lgyz&IN49j*aDF.3w@0G9127Cs*jAO-8l035"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block142

namespace DiskCovering.N24.Lower.B16.Profiles.Block143
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77hvqR5lzMLjW~aaEAaR.x#@XYLq@r0AfJ:RxmJSNHhR#WDS4_fDM0flmUo[s)Lw84,oJH2GNi_WDnlJ20#Wh81kQ~U;Qymmhb@J0L_meZP$x~HX,1h1t0(#68aPvin]_IzF?w[pbeF^u%0CmlvlVXjDo#t9%e7X00Flli,-SL!pVcni,:]9Bmg%H1%fam6@9~^fW!yQBM8C:0DuQFV~JovrV0%OA:v:ga0P7v3gW-*PFy515Jbj7NPbctQ?7&[7_0;OXaXhR1#SR!pi*!/KmZYT004"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block143

namespace DiskCovering.N24.Lower.B16.Profiles.Block144
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uaaSA~LjYE0!hZlXhRt[ceex*%0~*yRkU$TheSi(o7_1bFtRQ?/C-,OWhtI$ix&Sem9%41XKy07[yFddCx~yPeVkPhaEP-Fg,~(?&:Hx$[)dw(w7;-2X!F0f[1~%)(m.Xdl(KP?K-35D3-$K37QKSJ#%on=@0=k,T3?:HT6WCAGYLr*peHjFO3-0aL4LSTt0Nj88FaSN-$O@DnN[i?vh!6_4#E_w2A^DUK2#iGll:)I04VNv78#pc)$rHyAGGw=Q2QG_04GqGssz3%r5nKwaz#uYkfL8Ea71+s.C.=qs.w/z-:QvdXyf$p]G.fq4w/Yeb14VEZ&-u0$+*CjiAqw~k02FC_00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block144

namespace DiskCovering.N24.Lower.B16.Profiles.Block145
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$WkwttG5^zX=P@~,@.LCPdca~s5CRtis!-xgY/8@kZ^*FBFeTsv.[5cycmUd.WDo^4,(UlD0g5sQUqXP-Q9uSF.?%Kuz/&I$ZxsMytRU3D1OQ?&F#Yfa0iXjD3[Ghk#sVmS0T(I&KwvijDT]%b!UK4qE1(95W,sW,]7WGoa8F=un$-+uZa=GA*+#lhhf9Sjy@KK]fNUT;1Hk_b5HJP?0n#Wy6bKBWKoFn;yajG3ZZHG@5FCI3XdrlH6ac]ht-Gle0DxD3Yyd6B1OmJa00AB@"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block145

namespace DiskCovering.N24.Lower.B16.Profiles.Block146
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j5)KLnVkR6KLjYA~-V%F*-w+oT%s/@(ARLN(0Ap^_YLq?7[OpE41^dd3[heL$02s(VF=[W*L]I?bpaF)URxmJK68He!K)wJm0k[)S0AeNZgP1]eOW*=)MnM1?pf&(Eyj&MhGyr361_T7w01XpRC=umZ6pkhIz(pEBb9_*jOW,YQI$#ux#=nnQz!WF^V7iQP0~:+8y#Q:W93mn=k8n;6zY5hTn4hB]fB+3SSG=q,11[V,5CR*E=K^tIuK.7*5gUz(*j!)[82_jy3xt3vi,,%03kwJfAYT(,=P$CGkrK%8BP=zFiAJPQ@wgF^!iuZ@Edwhm48)]T2vL+kI~x!$-E*69=Q^;J1WF^u4W0.s1uB6kDVD?liAtqY:Se(yVo)P2LYZ@0DirD?I;$q2048,Z0NCoJtAUNC2#?aEwgAL]S&#r:0B"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block146

namespace DiskCovering.N24.Lower.B16.Profiles.Block147
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vVmBNbLI6c(-SX:%y_iTZ)~Q4105nA([,:nRCGY]e5E@6q0lJ](fDR;@05@u[MnL/aP#OR/0Mtw9]Q(tdmgf0=KpL.jI$$=gYTK+J=C76Q2Bu-A6i=:^SpXV_)B&sn+yDe#24w+&)@^ujXs!;&R6sjG?Z-t$VIF;pQ9p1[WEJ(Q-WHKVHsUf719AWW8gVF;W)4yS!zh#$GY$,*!JJAg6R3a.*xYP44I*K&=NzsGmZ4$bYZZ%$!C0(xwgD^,P%@dGAiUyXVz4D(sRRI3Kxz.P+!_.SfGHRaUXKT2-MyhuEuyhl280wL01?El"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block147

namespace DiskCovering.N24.Lower.B16.Profiles.Block148
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$W+faNLI6Zn-U54r?Pp;xK:NlaIe-xjH8T&~NI&[j]2G7@05xz-TBQ%FHIM-?ZT,cN4G4SyIfNRZJ?(hTG6(=g+OPq,?e8n!GyrNP!M/cs5leG;#,I&Y2o*3J02-RIKI]QWg%kr+7C-7~H2[Y;Hvj.@ftf*^=t[ToluvX9jDo#tC+1=Q31gxp4LgE+0Nj88VWebj5dbQn5CW;V3.GviTbN8LBnIUHKxzog5(.RCFn^/M3It+7APRyuv4lVx5IaHyYH;7cgb?YDK?Bk((_DnKFql]kkOHoOBS0@)MUnt$VGh?-V1$Sc0BW&V281hONq_x3#4qasT%Z6j003"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block148

namespace DiskCovering.N24.Lower.B16.Profiles.Block149
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RW%$MG5^wWaGL,%yiXeY)(~K*D1aGlTBQ%+A9;?WKn5tt3]1oK1w-&hu^NhcgXc?Ez,R!(0_(=_FrY*r.[5nL=B#Xu$RG;QWq/Rpe86f7paTnYaKZsdWdXDWfDA4MgXjpN+y=9A05G?F001-fCYUe[HVFT;i0FY9iAY.S1ojq^tx_2iG^[Y(19AWW00/v2l$AwED?U-]YbgL/*gy-gN&.!e0AUK)027Ts"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block149

namespace DiskCovering.N24.Lower.B16.Profiles.Block150
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77hvrVmBQcLI6f*-ST?b!:ae6U&H6WBC,LIeE/GvF11P=P#wSnD7XuH02yfjhN/MCFMtcRX=Cr^)mXs5(3ijkEP!^bzy-6lY5:re%7d6d@;N&1y%@[m1NYbfXaLn2qGS%h2&+H@FaegBKmcLw-TVV!@XPG6Us^OVFX2W(ZbCk0Hy]85X$M.CEESYB6M;D#P=GOG3WZ]8G]92zr~t5mAOX76fW$yyjJ?dhK&Fr^0$2nf-qbyC1h0qVASsHn0vJGw@.kZ%#]+=*R0ix1K@ILR5d]Id4v0u30+7=^h)5y/kX9i-4X6SEU[s#]M?p+0LIxs-15?N554D+RpdG77djkl]PG!IqAQa35Dgl9ja5xbF15u#VCoByIfZL5kIwS*ftiUNi5do,$3ZPITp$q7M0C5"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block150

namespace DiskCovering.N24.Lower.B16.Profiles.Block151
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm8Ws[;Rwf,BG5_-&-V%F*.HJMOQUfA~02.]#TBQ%&2LJ%WHC2oZKoJT6[,:nO68Hey2n^3Q0BulnAPb3nzy^2ZsK@6FE(1UY02-SmX)qB*0BDr_pfC]tDHxZ~z(o]*xxQdKCGZxtE^:)(8n)]Qd-v)S0MyJr6:$gXSpXV_fCd_]VXA-OJ%w/nsYLz3/*T1172z[x8e[EC0l5GGQAjG#w26eGI4a5l098S&P$H0[+5:iF0Ii=DU^.Sf09DYa6/Dnpge0IT5RbO1P/F0EXq:79UjW-%ph@hJz.;D%0)!VS6#yC@tpo+NG!,BO1OzvLVL&FWn[m;ZBL=HoVGYS=5a=?j!.0j^5CK(+0Bs("⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block151

namespace DiskCovering.N24.Lower.B16.Profiles.Block152
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77hvrV.#OOLI71)-U54rE]Z45KXEAj0VQgb0AYnlj0@KGd-o1#FMtgRH~qzs286x.IfNHbUjQ4ZG6(^V&tL--0je;wpQ![TjQ^:Q0McM000K&Q7X!d&1nXO[0it4G1He)M,bB8IpdyaI!i.7Eg#653g;ao$M0LSE0BP2#kp^/dg0hJgLPbCYQlbD/04lMpFgz&^=DL)l-5EST!NHN;H3)z-07Y-_.;(=m41%eEG6V:&#.7rcs6+s&//jk10Z],8v=[-_-z2+Z),efJ2!It:K!?d,43L0L5Qm7Oh_8fV.2ckaD#%1!F-@y;3cDBuLaz8QQ2-vtU;:qpL;IVo0M[J8#5fcJ)IcsOLaG6.04jl;8FV7yfZbrxU:mb48(]#74UK]ZeTV@BfLv7&Tp6LLq9An.ga=H5;xCOtz$(_S9*&Dg6XT"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block152

namespace DiskCovering.N24.Lower.B16.Profiles.Block153
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77@]vb0!/bLI6f~!ao2szM8woQ2Xbe=+tMIHAX/H,!K]gNC48=pbaPrMnM2R6xIMQb%YP7q.]=u%s+krfM=]J16-&wmw.~P7!5E10A8yYfDH+J]?H07guVbS!UIqS02fpo0/Z&e*NcGDt3U:/fHas0003y((4a6808+S=;*SEQpUw.Ap9qMMf4C:G74=o7GZpk;000^d6^@OQP&16-4Wb^mAO;c8q(B5+GL1sj#p@VYz&7Pt057q;a8x[5Q~/BHg1Za?-J?;Yz~JD(xj:4*j0?..7#IOw2m=RhpebZzVW=yyV2xA*Q3Mz(77EHFKuIisjI0onhS-!+gJWQU2I2r~6uLSHR6s5en!*e-G$79q)H8@y1(ARYeGmgebbvG.h#ATQjX(fp002"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block153

namespace DiskCovering.N24.Lower.B16.Profiles.Block154
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vVn!SqLI6Zn-XeR1aYL2u[)-s.ls_]q/m6Df8lxb7GY@2ruo;h00M);WWvC6vWCKh9055,WPzHoPR2-$sL@Pp7[Z5RugMDBEOXyG.6/(p^[GEZaup*Y[H;2S#fb;2mp+x]TMUVlg;LZp94Zr^J-AT)5y/V$=3uoH@MSFsK$RpON-WH8FZN#z]2IK$$4I?V]2m#iCKtLL(2mzuE(NL?bA??2wSgcwCyeokfKmoPzx;Y!sV_%eK6uMf)q5)5U!C.s:HUj^KOArQ#B]F~y00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block154

namespace DiskCovering.N24.Lower.B16.Profiles.Block155
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j5)KLnVm2KbQUFwD-V%F*=jTDtSU@V@.?Z*~TBQ$_51Ifq05lY2)XYEnsDNky/m6Eg=1@9S/m6A%MGm8YffRrZ=PG[uwT7wyaW8-H0n,2(8&zWi143T@abyGFz5q6V2T%rtY?XVe0f~G719W5%I)-s4PE++D2&.q2z5q0sGk?gl*NcGQFM=Tgi2NEM3,GN]nTh%[BN33VxF=iTkN?R.A;/@WLspOg5CXwjLUAalDiw*XGXWLUFpR1Npn#@EPzb0*E8&!Q6$SukieM;E4,6ncgkWG0kB7qu#BebfD9a$g1P0*(6#)3a6d#Cyk%&kn3c:)rkU%670ZM=oPy@/ZmVh7^s1ypoJVg*:1OTvv6(9kpQ2-8SE9hF!qEL@pb~20%2!I]n$Z9f)LUAaN5nLI:D:1-hI2n!vK;/kuX~cjlpw0*YjRJuXHV??6Q2:_i3d^[65tc$O3]j;"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block155

namespace DiskCovering.N24.Lower.B16.Profiles.Block156
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vVm2HaQUFC_-V%F*yEWzGht3rbKn^=?cmU9pYJ,;S982H:H%37KK:zjt8UQs$)Jy140xIYL&GP~JHDE.8fZn/*Zm=vq6p#U]nTOxNa18(&0Be^yW$+PX1@Mk002[]t,~&Qmzqqmip)Y@94TaPJUM:TmT:v(:0i;i1:-]F=uL+o+j~=^[zqlu[3HsG202@KTN&&e5qERrENC0WXKnkcKGKoM[G1$r[3B-mfmGEZ~6Iug+IG9c*qyhTT5JjW[P/YOJ2JHd]TL5T4w0HwU(f^Zas6!TND,KZ%c0dJI-AIR02^)l2ped^14h2Aphz-8uLn2kc4cr[!0,z~CFC30X2IAZ=SwR#*xDW!tg~D,g$~XwB6ajnK-P7P;cmdaeJ7OUN&.C*qH%8%b0?Q0"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block156

namespace DiskCovering.N24.Lower.B16.Profiles.Block157
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77@]vV=4brG5^zo-V%F)?c/bCqac6tg#(dKfDA-wR-few1Ec?m1gZ]U09cp6024+*fz%O81]UV^gaVd8ZMwn:fT3Uz#LPbWdcf!aAOjZz05O1y[,:nx348!c70jRv03Mw]pbi934eb-t2oY;Mg.%]/Mg74&kWbdBgv;LT05;ciaRYJyr7B44ke1SvU.?)DL]^XfX2&T;aa/^Nq5vhOkAv9EL-xvnC;!Y)LjY,jhya8D=jx?(palT]MMPz!VnU(,17)h9HSh-2I~ahd2_SS%Mh)PC6#=X./x_tCT:x=n5^9%U0mcAP$N-9oHq8K107a:Q00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block157

namespace DiskCovering.N24.Lower.B16.Profiles.Block158
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$XBQkAQvgL~!hZlX&&N,XAAE]GfDCBJw:QiNK6C(L0gY-uWDo)DlVAgMSU[0GPyvm%58r;&Gyr2W6~N4(2&.q26%Y?Tn*vL;gXiEdfY1Sq40(((d.KGmfYSgO2I]ea0f;8t+*ttdm%s+!fYbqq2Gs]JqPUm9#lUHSKn6DJ#V[;914ilq0f2_Aq]P03PhlN?s!:01?kfzFLjN,n4ZQsl0Nj881Z?0%x&W3ytsnt4iOEWaz?5o$Sw-c7NgxFwU.%p+*$To?.HNv!TnEXmk]6ePFc7&I=G&wn0Tw@KEr/1[-2Btf2#$cYL_=7mHz@zknHd5ADRmVX%b9;]b3,!@CIOd1N(Vr$42/wo1c(700s,Vg8JZcH&:#Xj"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block158

namespace DiskCovering.N24.Lower.B16.Profiles.Block159
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vVn!SqGXO.Z-XeQ~kGOs7hu$S003xkYr~=FWst#cVc$dHgCX9jrAb$1$S?zSmlHA[g0Hu%t,C+aaqOb=yW*.6$!Ds,/23G=mmI5k3Spx6=,~wOV$?ghqL39CJ4N)(l?aNHw5C9KO6i?ERQUOYepbW4Pk6-mO%txaj5y)SJC$OJCYLr*FAOHh(5nTW[pv,798IJ%XpwMD83-=P~LO:d?06y0Mc4IDJ8zxkML-=yofUXBf)M?5:hND4]z^6Xe9Un)KpvVPm01ks8fK,)88jQr%zzFCwI*kT?U@~GT01cW"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block159

namespace DiskCovering.N24.Lower.B16.Profiles.Block160
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$W+faNLI6c(-ST?ajR6(or4QWa4G~XTAb:8Q]eTIh4N-Ik:j*A=NdOwQn0=:KfY1S]2A2ae/m=JoxD?mD3?jovH6Z/;H_Dz&NC4HrfDK;Y]?H07LSFz9VF9QEzyzuez?7Q3m(ZXzD$oI@?8xw,U@~v:7g~TdMF2a&kOe5AKpMbB2/oZK6~PFJ7xx7AK^flhb1[2/xc~qg1y1Y%%xX0N07p=nGUha*20;(PAF3LSRuM:GHvw8eE5ML$9Ek)W$mCck09ONn-BF4214Jvh-BFSO0Hi?B6BT+K0DxRTbU7Rf:VRRig46&bRH6XVqo5&=0h#"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block160

namespace DiskCovering.N24.Lower.B16.Profiles.Block161
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$W+ogOLI6cp-V%F)jVD#()~Q4HKpG-4MnM2wK6;NYfDKWQw:QiNDOvzDSV4F^tO5.UhyPF%4FDRMX:c.rfQqyLfl&hf!&nj.QV+j;n*pE$fDJ@s0M,LUgP1?SCGY@%zyLiqVO~57D35SYG7I^EubGMZ0k(*cKpT(%Yz$rpVimLnG8P5?k!ZAX%wC5h8R!TL3IVhL(AaP[8&Lo/U[1]:1t=[pzzj&c2GW3RrHBYhfayR55nKT-GN2nM7E4zGsz8^t91H.TKpS#6u7FpN0UvZc4Y(WNwL#i2z[@6s22%iO0u"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block161
