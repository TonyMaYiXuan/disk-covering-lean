module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block081
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uV.sFLLI6c(-V%F+.G#bk=_H:zL+2ug0A.#x#s&j[EdUy,AR9mt0lWK)fHWoWpym)7CGY]dqac6^^Mmbk05wKHy76!t6/(p_PzI9$AOH--[V.BNAPQF!9pECZy4:F^RweKj5FIcI05xsa[_hKqpaWAda_llq0xW.H.iG_A5##h:7xx7AK^flh6EQzVZX+RHHy]85V9TR[fWQi^03~26BF2d+1QCE0KoWwYVIzR17zunx2gVK.=Bkca&:)9sz=agC1EK/~R)Ote2n$LC.%qy?L@h_c03+E9(Gvn@D,wtR3p*eNiXoo:0vYr~:%oV6F%bs%C!jtgnganK1OTD_"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block081

namespace DiskCovering.N24.Lower.B16.Profiles.Block082
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$Wi_idG5^zX=P[01$w:tDq4OG#Fa-_AkS%~1044p!PzD6PR2-$!F)x4#CX9jrAbs[#EdUs!V%:PSz(r&Lqm%)Jz(fE6qF+LS6@Nm=[GW5O-4D@/FbY?pw(AHD0YLy5#LPc=dckM@AOjZz05O1yzyNx7RHAqZ?kfz5kdHGL*hfDS05=C]i34%~BuFbF1O%c01@U)Qa0Da(Jb(jzA^&#O90yVW.,pJg0ulg[00F+Z1SY60@-BSQ!X0EmF#rKG00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block082

namespace DiskCovering.N24.Lower.B16.Profiles.Block083
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$RYM&cLI6Wm=P[02N83R5q5Kg7AO.T[WdLA8ZlLB60^.No18On^G6(,)!H=xp0gH2dLIFt7Yi@WEfT3U!VrCzDMF7+QAOi=YfH8oIfB/h]W:8/oGzBu;L~wxKsDYXT&-f.O[/$Wc)Bs]Z5ksipfY2ZVHJ^~9+gNI#7!ddX?D$h&grZpp?_#)bC)TM&05s?xB7.=O/:RUX7!k54BmlsGN+E$ppv15&(vq?WuE:B05CQ_N06@wq0TPTv"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block083

namespace DiskCovering.N24.Lower.B16.Profiles.Block084
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77hvqVkaCLLjXo+-ST?bl_8QZsYCC,7;EGr7#IyebO2tf4*(dEUH!$77:RrUa^jJUd-ncgkU$TKeSizm7_1bF]YVV_XaL8Q3]wFW03?47xC]nx6Q138291e)0^7@;xru!WfJI$@xxQdMMIa583G64twMr_Q!i.8xgnZ0jKmZ2ZSg0UwP)1n^0K2nLV!=X]K~w,EaD96bDS#oGG!O$3B1VZ8iXj3cMOLcCOJyR870@0Q032/.Wo1/lOxbAB3abeLdPo4D1Mg*?Ru+u]EUPK5B-72mNCo5oQvexy002P"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block084

namespace DiskCovering.N24.Lower.B16.Profiles.Block085
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uVn!SqLI6co-XeR0VY6NBhu%RS02,_QMnM2Qe)a%202,qpZPpMy0+IkVshE8D*8=,iKnA&p0_ViKFfeOC@yFBjHvk$CZT,cN4G4SyIfNRZJ?(hTrUh[sTdx,e5k[OwH2[TaA?,r.FQGx8(g37!2HpZFwXMzb4lxgadkOUesYQE&/*T117vVDz8guay0l5GG008!Miwg:iL-$LaWK;7fK!6;KND68WsKAo:fTqB_0stETu+SL1.*:lO0x09L)CTQ=0R@N1Vifj9pyQwkT[ZQOjkYAVun_V*0f&N04=U+=7zG~(9vU7Uq[(.]J+@K~$jInm!bL!u001/4"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block085

namespace DiskCovering.N24.Lower.B16.Profiles.Block086
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$Wi_idG5^DH=P[02@.LCKdclOFkOCJ2RH5;.nE)7TZ^*FCU[yZw.[887@yF3V$RGm_zQ6^P0~BNrUqXW*Q9uSF?9J+-U@:p/H-RBU)(]$Cf&ejXn11*I0gwTS0_(/sF=TC707c4xC=:Ac1u.^l7(j0n1#^$:%*Fi~&%~r7@XPG4X]_O-2IK$$uZU~%1@S]BW2Mqy105j%z.;cyU/a/g17m.vm-l0.01g@"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block086

namespace DiskCovering.N24.Lower.B16.Profiles.Block087
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j5)KLnWF]OMLI6Z&-V%F*=fJ.(W*@^Xh#EmYfDK#.R-fe!1NwjsfDHv1KKg*%27nDnHOyg*Y6MaMfZ6~V1;sVZ0MLiP;ks;KL*N4MAT.DJ0d+ylKpG+NfD6%(z,kl~16J$BOaxV+G-Kf]7zls:TubOsinM;!e86]r-4JHNU/*xFZPpNK0+IkV0jS4V4O^WDdH~#jXhcMXTX0WdUxjLv%umsfKmZ2ZE1!UFLPvlAeUC:61uKvrW3j,nK!*c:Xa:Fq19)s~h5+0?4GjX17)StbCGdd9#^J;G14soImICl,fdNP[SWD573V.m:eh:kui,Ca&H~/M:fT0uwCHVNr9^Q/r4HzQdh)eJw-v&Rc27~_#00,zmAae8+NDo]hkATap0*D2nMF1KgAh1F?"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block087

namespace DiskCovering.N24.Lower.B16.Profiles.Block088
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vV:TQbLI6c&-V)n@y_iTZ)~Q4H02m?N]l$.E1ik.z!UIqSfC*F@1Oag[:-O#_VvK;J(4aH[&-f],0r~.eL=mwpT7WTNL3F=x0L8ah?WX]yKn5mZiWE/,1W?DOUep1MfZPBCE(T/*8[glPKxnQI-8Z_nZ_b3S6WCXeYLrjh9*lxLAzl+P00V9%(6BckP)h;s0/*&tfFU3Xhyy~ZDF6Y52_lCLH-NYdAOu9w2mlA9AOsKtP6x(]7WsU,0+Iw$.bVti#=#4eIUoTxfZ6g80^Ee[1WTgGH@POh01(8]01.$"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block088

namespace DiskCovering.N24.Lower.B16.Profiles.Block089
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$W+faNLI6Zn-U54r?Pp;xK:NlaIe-xjH8T&~NI&[j]2G7@05xz-TBQ%FHIM-?ZT,cN4G4SyIfNRZJ?(hTG6(=g+OPq,?e8n!GyrNP!M/cs5leG;#,I&Y2o*3J02-RIKI]QWg%kr+7C-7~H2[Y;Hvj.@ftf*^=t[ToluvX9jDo#tC+1=Q31gxp4LgE+0Nj88A%tXO5da!6fJg&Euz)lXMj!$JLJ%MkgbZkeH2[1+0jL3humGk^(E!j@0szyY03ZgSf+7g@02&ZFAt*%$2#iDsg8*sKZJ+~A5wi]fffNyNUnBt*001"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block089

namespace DiskCovering.N24.Lower.B16.Profiles.Block090
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RaG1sG5^AGaEAaiyiXeW)(]_5D1aGlTBQ%6ANl^:Kn5tt3]1oC1w-gZu^NhcgZE4UV8]T(0f;c~7*HY*IfNSkz5phu83X[;rdR,,o8_ClMF1FED~1pX8I&2IiU2UUdJmu;O_I25lmKCH7ytlha7]2E7B&dynTqIvS_n*&+!NSJKDA0O0MkZ6whhPt00V)s"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block090

namespace DiskCovering.N24.Lower.B16.Profiles.Block091
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77hvrRCXO2G5^$a=P@~+=anziMEpK;go;,(KJ),$0_X1FdQe=!fD],Dwtxl]tzoKwVG]5G1[A9802,:s=Bx7=pWImjU[xOT%pkP==ByVkkU$R,,oOUY0~BNrkUIsSMF1Fy0fjIT05Ih+/!?)U1oji:tx_5j@)(Bo$VZurasU7]jOsCi5[c72i~uYnxu8vMNC2S#Kwu)bqySKW3.W+lgMkp:2m*)#Fn^gL-uw.v2:/lg3UWXLlLTD/xl9hhfJk5:MWg?wa0Ub/%8U##5@k)d"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block091

namespace DiskCovering.N24.Lower.B16.Profiles.Block092
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm8Ws[;Rz)2gG5_-n-U54b=!@HE:Of:cpaUGIHL6hlz-FNz0~J[nv-h#Hzqqmiz;Xmxm@TX(,~(!dkU$zGeSi(o1_MlMUM:SbMF1GL0AVl=003x_(4a68fGHT4JHSO0wYk1vkrMD0!VOFUKn5+k58nV#[T#LAB86N*0Te(64WI#sA6ROj+!NSZUbRXmn6E_bC6J#900E]tQ4^_H1u_%CNC2Re7z%u/2Ld6$5CsqgVE@~g#9t,/18.fh6#y@mm*6xFjd(0v2zP+Ja6r%ii~)iJl:nqn6#%4GfKU(,fU?Yfga^TWgs@(:"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block092

namespace DiskCovering.N24.Lower.B16.Profiles.Block093
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm8Ws)-W-PuhG5_-%-V%FrT=+8hAGnZw07A7&fCf-atYBa?67T[KkPiSD0B!xnPzD6NR2-$saW4QH,5CS]f%Dh?Gyr0Zj#Kp=0ToaIEx,m70h^B]w@Yv,(Jut+6o3F^m(ZXv6:JU2WD(?7?D#aY$D%S7;g]KG+gha&4afihPze+wtsnw^fG[yJ3JwHA6d(#90Kxz$5X3%A#xV;I0K;+/7:PtQl7KK31t3M)sMNsTt?mM,a$kWY02JXL05og[2v7.=Km.fF-L,pvfRdsO0P"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block093

namespace DiskCovering.N24.Lower.B16.Profiles.Block094
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77@]vWJMerG5^$o-U54bUrk,(r4PL4^HzM80Ah=RxxQdD6c7Q0JwO-xH%37Ks1%j_ExN)708l?%F*6U_8sHiLhycei05ISpV*:%Emw*k[fOr7F18;pufG]QCpym)7iFg3o0j33T3^p=km.XbPG)jOl7zls:j7#WHB8os1-KPmJu[GoA3G63;wMsAUuSP*$0BH%B.p$&cWl/Q;F]J.xfE0*.8$@XNplE-z6c7dijj%L8U[Rj&[F:LX0wMqyi~~TU7!U-lfdEi^!y9Y;0,U%2.Zz1sQ3udK!1_@ztpH#s1waN61@Fc#z[&xwLWl/!0+aw4KxE(sB:,S3KFkKg0AMJ9907o:1Z=x!"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block094

namespace DiskCovering.N24.Lower.B16.Profiles.Block095
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$WkwttG5^AGaEAaiEKucnKW)^!sYB;B,hd2N0g5sQ6EOYI?=AV,Kn5,b0fj(p-:Z~/z5q7.22chB4XO=d03k1c05;WKgD5wa1^nZV?aN2rEzR//fH7c13Sc*iKr/vk0AeUn1~3ss00@BIWd-GbfTk[6KG+T7;g]KAuUe%On7?YSQ5/MMxc~qfSH~E?Km;3ptN@52O-8O200Q"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block095

namespace DiskCovering.N24.Lower.B16.Profiles.Block096
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$W-GoeLI6c(-ST?K-(4FfVFkv6m-#pFs!-vI^DXdE0L2*t6EOSeL.?t-Kn5,a,k1YxpaT*QiXBG*0wDkxaDWW8TEkTUmL/d37!5E10BWlkzy.[oe]p03fiD0WFo4tnzy@5EK:%D!O8??2)PU49fDAcLVK5O?0VTWuz+f^gomT6[gFq$V)~QARSJ9A9jD&p5J%xDa00!N[qY!RDP:2AB2#G*6*dqW7fFx)S(XRnofEF+fpBDh;5pV@qh+,H9f&ew~Km,T=jun6~VHm@QOaQ;EGGJk$08oK+Fb&uw0P27i1~4RtP(W,D0YISui(m#2$h6QBC:Usj3;e[UhX7zf0CS"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block096

namespace DiskCovering.N24.Lower.B16.Profiles.Block097
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vWL6v+K:$T&-V%F*yEWzQhwc#%AO=]cZU8Vs+MwnT7ZCUW4bhN5kU#x?4L_A@42gXT&/E#_Zf_=30A+y=:44rf%WklO=C66_114ej5v~THia,W)Fad]vs~8wH2z&r-WDURu02@aC)B%DY2G9n-4O@1lm.XdlGz~x)OvL^S-yi@T1ojo.TBR5Fr$#^P8-_42CHVgwj]#vU5CKCUMG&w95CI_A]Xwt:-3AB[=HM##J@7bJ8wd-v!e9&@3NQrhMGylxqX_Xx0)#LXKs.n-f&eJW2m/HH6lEY0f);QbkZB+R46sHr5ikU=3T6NpVnEOU08s,F1QCQ3FlaafKrkT)L-z8g5zqz*0:/Ot"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block097

namespace DiskCovering.N24.Lower.B16.Profiles.Block098
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]vQ)V0*G5^zX=P[01[VL(2/*S-;p+RI.paT&v)v8eWL1@RC0V-!,Kn5l7zy#5dV6@BN0fo7~-Q*zO8*Z;GpeR=b7=3FeZ&)n/L-zyozy:f8e]p0BfiHjw0/bj]00Yyg6av7C0llJyp#m+E:;6NKr4#N6qad$ZBZSOX000_Lb&P;zzEBh,08$bPAOe9;$cn%W2_A%$6h%M[3.w*M0kF!TKpT[&3Rp[KkpV#vF)D_*0Fi7000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block098

namespace DiskCovering.N24.Lower.B16.Profiles.Block099
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RyG@OLI5-X-XeQ~?YPQ-f%lO^WB@7_!rb35ls-$xb?yg]O&J6LP$;@[ExN)308l?%F*6U_Gbl0uv-bjnfPR3A2=Sxg/fGhs$N.EHj$-g9z,SNw4444R397~h0f8=o;ks@=CGY@+2r@?$03_d!28zVK*NcNDt3U/VfH0T]003y(/ulu0Yy~7seZf7173),=nTYgceG,trAOHhycd;K+sIZU$3;wChV5Lj^lmR0?MG.fc8AMT(0_vD;fH46W83eHv7XTO$1$,8bg([pwAO(y9uapG/7$6D)!v&zgzy/f:Du6H*5~5L"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block099

namespace DiskCovering.N24.Lower.B16.Profiles.Block100
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vV=4brLI6co-XeQ*kGOs9L+/tFKnPZ-YJe~l+MwnT2Z;w92I$BjWDnlJ2A~5J3=y#[5DG;sZPpMz3KjtuCSmia)(t/g02sI%0gMDu+*t!~OTY%,Tr~h,p+U3(pazjIlk=~p0w4e$6eyq;2%,T/v8V$WkVmix!e%4UpNV8I+!NSOPPIxaHy]85!XZ!yUnqbD6?I0Z#6K#4!2l5uMk7[LFeD%Xkcd+NBl3tB0Y(6%HVqISfq:LNCIkY&BM7BnK#@5bFbe/MfH45ZSOX9U7(f9R02ujv2!I7TW(Eh#fG]DUz#.(KIs?km00K=S"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block100

namespace DiskCovering.N24.Lower.B16.Profiles.Block101
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RWuwLLI5-XaEAaiV;afF)hK?efG^N;MnM2,fA#/302renw(AHr0YLy5#LPbY%%I2s&-f.O2KoXhNp_LGz5=whKn5fqToZo/13,WbK,d7r0k[)SfG]EOP-&;_h.pHT222WZ3[D+#&/E#_w:Qii0L6h2uLN9b5kiUqfQldr5n@Nbktqo13G6KdTBR56SEC=G00x_QV.2uoVITsgFd-k$0x%YUKok%LMUntu05Hq^P:/^KL[4xo0YX9r5D^beBA_oHVgVqA0ylsM1sN"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block101

namespace DiskCovering.N24.Lower.B16.Profiles.Block102
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RaG1sG5^AGaEAaxqe.0!U22p*lmUVaZ5adrK:zFjG5^3~VQz1jKq(XeZPpMd1q%R+6EOSKGJ@xkKn52B0[vq;B)0-h,vNZMAOjK)B8N;b0iZwz5M/-k0BWG,4=nUGO9Jo![+^E3C)TM&GZpB@lv^LGZa=GAI1[Pq00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block102

namespace DiskCovering.N24.Lower.B16.Profiles.Block103
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$Wi/fdG5^zY=RtBH@-r8rZNXzuFa,-Os!-id0oVf,0W=R~83XUIKxhEP0L8ah^KJJ-fDBB,TndN/18jf]5)ZzZ(*d9ZAOjZ![;LWQ3qS=TF%&y[*b+hj0c[*b0$RgW0hmkR7#J,ud-m(T7k~?2B:v*a1@ZtU9Ks7wUjPzRX=Xe79H-6*1Xe%:n*bP0Q9qC*WEb@SuQL.$M-#K7H(V3g19AWW022EdSPF];zyQKRGzZKSfT/(dFb$Ef0OEia0YXDx0TC2M.p2y20fGR,Y9Is%L-y(0E1(PsCRG4nz,3=zAW1QTPzXUUP%8Nm093"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block103

namespace DiskCovering.N24.Lower.B16.Profiles.Block104
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vV?$m*K:$=^-V%F+?1Q#:ga,.TKn$okN*~yi,GDN+,i(3(1OM0nbO2/-mg~j9U/)x6$Opg%0B,)[PzDKn4;qnAY9-h2Kt&n/b9_&m11t!OOa_3&TXlpRfG9u)88Z*R8sHrOqyT3z02p[(V*:%xUjQ4[?zZ;K0Ehqxn4h7COOUS#p2FOGRHFXi/*TDQasU7]2v@BUF_lPs1)~?,6.[JsU/u7N1waJ_0^S6.q5z.&5QqZ-!T/-gH/;!xa0F3?6#x[9HSjgMRWJ%h0rYVQMgX1AA?:LrgTWBQq5vqwhY$k.6d()[qZkB03/)U]RKSS.0aF4X1@ew70Xh,Df&pNu8S:Nt0iP?=U-w8~0yb"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block104

namespace DiskCovering.N24.Lower.B16.Profiles.Block105
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]vV[dy0Q2.3]-U54sy_%:ms!-yV0KzHt;ks;Km%s+?AT.DB19d?n0BlR(0B/S;jDi2[P#OR,0Ax$(]Q(qo7UubYPzG2LZ7:@h8Ew[OUI3v005WDDz_~PL2&4dIN$:%f0;+?tVQ#$.QGakxG6]96@)NsQ01Z5Z!XVs$5iA235]Lk!WFr6!13?*%0^13g20ky0U]&!T10xdv3/j(tf+~w31!)EmB7?~g3/jwqfG8;JV-cZq%K!^B08)W~0/xjhLlCF~fmH)?0Ilc.*3tq*000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block105

namespace DiskCovering.N24.Lower.B16.Profiles.Block106
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RyG@OLI5-X-XeQ~uYLITq4Oe,Kn5#R#Tf(dn11L00gwTS0_(/sFrYRda^kv7z5pdqG6(:~m].Uso8_CltpFHX5F8*B0E2DTL9imr0_Fwf?aNF)ZUsaG0^]VA1^%Oo7,I%NK!6N$zy=9eRxmJR348!eWDS4_fC+zb)B%AngHQ;z4K3G-m.X#tVHf_~D4%do83lUPFXm!B+n+;F4afih0Eg?kU=9ym00RjL5DbY?D1ZqW5eNZ+fIt[!0V5&,fG]Nx5kgRqLMkLhfH46/*aHv^Fn^G0foxKc1XKV_"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block106

namespace DiskCovering.N24.Lower.B16.Profiles.Block107
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77@]vV?$m*LI6Zn-XeQ*[=$RLSp!6eAOs)WRH5^:qyRAMst#cWD3?c=H%37KAbs[#H2=f+VkPt@fQmE#b9_+R3^J8hFdN38w(AHL0YLy5#LPc=dcmjwAOjZz05O1yfB?KK83k_L]3c;(v+*86eZf71H0xBNgK@[:lp,^%2mq0YfG]8wMkE3tFeD%XB2fr]fD8pj(E/$&0)z(u0^/!cm0^^uI)E=Bn/l4G4_&ZONEPwiLI9wE1qd2_fw-h65Jf&a0APR!lm=_18UY%@00S"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block107

namespace DiskCovering.N24.Lower.B16.Profiles.Block108
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RWuwLG5^DH=P[0IxQ$izS(tt5D4,aN:Hskm!&-:e!VHiA025Rk2m;gFumL(U#Tf(tzF?1zPyvOxgJA%q2s:[Du^QC-W:94aC-,CXfxdu:5*=&(;^]NskO7GY7X-tIfY2ZVkTw7=08RbHKo_DI8h_N[X%hMrpdyL=IzX.EK@p5,[+^E5C)TM&GZpB@$N&J,]oG?;p(scI4.ZtbfV2UD0f,7R02qLTG5]j&0w4ek5fFj!AbbcF2f+X?0-vD"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block108

namespace DiskCovering.N24.Lower.B16.Profiles.Block109
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RW%$MG5^wWaGL,%ZI*lc7e+w.RH6Ju;;47C0L2*t+pHkS1q1+M6EOYoC-?_YfDA.n0K$OSgP1?gm%s./8elMp!rb35fKn&[Z2/ZA3xSzH0w^yZfl&i[31CV4Bp*HlHUmHg02qoL0gMKL00Yug!qUKfQ9j@FG79yoEzHDv0BJ-^G6v)TL]SwM0VG8kGN/OrVmAOZ00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block109

namespace DiskCovering.N24.Lower.B16.Profiles.Block110
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$WkwttK:$Q%=P[03[zoaN2m;kT.?ZZPYLq]rfAj!lfDEG[TXlpQfG9u)88Z*R6%aK5)@=GSAH6UJ0iXjU1_+J/7=$Nz05oktFlY)u0Nrp+J3vLP8UQjMXEBU[coIYafYSgO4eGIh0KpG];ks;KhrkB!AT.DB19d?neXK*?=o*Yov-bwg0f~T$x&uPg]c4n7#eEqBiDV.p6WCiG003:/%w,1T7)k(jAOeh]EPyaV5C#NbSPCEtArJvZfY;A73-=818w5xNKo_7)A_D~#G6IkT!2uzF08/sm03!wv5Ca4vL;s^v:Hx+FLM/dk5n;J_0Qf"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block110

namespace DiskCovering.N24.Lower.B16.Profiles.Block111
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$W+ogOG5^$Z-V%F*jZ#@Thwc:*Kn^=?:HyG[x,tj;1Lv:,XaLn2Q7=rDfKwm;5E@6r0NSAD1W?+Bo8^*dMF1LG5MB=p0T*r7^ELO9fDKH-a5t.52(kb*0pJ5z4Zpau0iiE^XacxYiU0%Bg%kk5k?#J8n4d5P/!pvXf@n.@)~Q5$G^[Y:19AWWKr0xC15t:CO9,OK0su5%APogzhyZ]r5]LlN1Ry]f05CYXDUE.NU:?!#4Z:K0gy0Pb5oiH]0E^QkvjA!FfFht602WY"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block111

namespace DiskCovering.N24.Lower.B16.Profiles.Block112
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$Ra6[rG5^A0aF+l;UP7#Ss5yifq4Y(Hum&qsbYu@$1N&eC$N.F^g_J@90Hja:w?%=,C^Cp;nTP(Mlo.dR05G?27oZ_FL%0.X=EA)105Kr=-G6g^8Uz4h2EYa^3BS0q0^H,wPzboFB40v,1W[Z=*cH+A*h*AKr54-1qaeRpLcGjRkN?Ru2ICwX00E"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block112

namespace DiskCovering.N24.Lower.B16.Profiles.Block113
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RaG1sG5^AGaEAaxyhfq.n0=3J0gwTS0_(/s)hK,+WPk/5YM^y20ucNF0kmWg83X?YV8]T)0fo7~p#Y:%Ew=,eP!uczlo:)S05G?27oZ_FCAbw3@zWe102q*d6gq4f4FUi$q?JWJ0YU%/[+^E3C)TM&GZpB@v^EsmAOHhQ3C7qr00S"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block113

namespace DiskCovering.N24.Lower.B16.Profiles.Block114
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RaG1sG5^AGaEAaiyy%$ukU#M#DnJNPF*6Um6%Y~t/:QnG3^6T@z5v*OKn5fqE(x~/fe;TU07;MD08Wg80#G+B0~Xz3rUGD~fkFd70gHlZ+5m[9AOjHjE(z&@0!TmxAZ!3*0Gs/ZKo_DEs5yigM7]tfL6ZYS0_(HwdIBh*7UubbKp3zh8t@m:krXJPjDmQ82/g&s2_;z_Mf,w#05sOAZG&.E007[="⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block114

namespace DiskCovering.N24.Lower.B16.Profiles.Block115
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RYV*bLI5*WaEAaxZo(Y.YLq?e05C.ZP-&=234Q/2nlcChf&bV5WB@7_!rb350HkODw?%=,6f6P@OvCR[$@#)E02o]h7oZ_IA,EL~@zWe102q*d6gq4f4FUi$NvH!D0;YspwHC,n-GV)j?]P:R#d.Oc003#s+,(Nr005N"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block115

namespace DiskCovering.N24.Lower.B16.Profiles.Block116
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$R8.=rA?.~Gctrq34ju2ji;^gKRH5/g;;47C0L2*tiI]%qAo.V%aB2WC0K(v#3=8x=$RGls.$w;9tRN_^BmiRD8WLb86HEpWB!CQDA=yhiybVAG02qoL0gMSD2QY(FAAk;l)WEJng_J@9fKreF)@~Yhg__@9fQpa,y_?fGxF=iTy/s(CF&:P9BHV.txc~qg-7&Hd000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block116

namespace DiskCovering.N24.Lower.B16.Profiles.Block117
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨964, "0RdA(2LcDg77[8$R74vZG5^wF/p@I_H?)$VN*@Zw697[RiZTbxSU[]g2mr-mF#g~Q0U!et0gHiA(*SLd05Kr=xF(nq2$/vF7:CuMPe;5QA?.UPC.6)w[Z5Rs5;x:e1OspYQ!WYUgbT(%XaK;a7S?dmnThmdLW*Q1:w.d-P5/M~6Z?)H00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=321 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family03.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block117

namespace DiskCovering.N24.Lower.B16.Profiles.Block118
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Of[j8WIWxb448,QUF9(!arano[.jpTBQ%)F&qYU*Z?*=OECKYlm;&.0Ad2(VXA/CgG:QU1S+wCabyi3G(Zf0Ay9J&1OadW[,1%$fWnM]99y[r79KP_4A2_vhy#iUXaY0D6Cid2cu=dxL8*W;2OOvBpeO+lZoFI=P-LNm0VGT4b9_+B3z!0n0xi12GY^g&-B(vu=*x2,ng9ZljG6$zBtZ-NKH!cXqkuRVnRJmz6c7#q;Mf6tU.eQd0AWBJ1VyS,z#7Datcw-3KtlWh.N~Z^%N@tOH2;x#Y(QurKm[mAVu58c0bs!Rc~lC)WMM;40?w+AA@fFNsu3XoFaWs[F2ukT5Ca4N#l?A3O2j~H0LK78DF9N$j3WR*K+;n!8W]j#0KlvoAOavr0H8r?5CMRpLeW4Q"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block118

namespace DiskCovering.N24.Lower.B16.Profiles.Block119
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i8WIWyay1.sQUFv^!ar~^*O=d2tx^]gj0?=P82_^!bNh/Rm@T9xfB]N@/*S/q$RF50c(=EGJOJw5XqV8S[GDL4Fa;(8TXlpR5552etB4OXq5?bKhN/L:[Y-8x]YVc$QUL3e,~yW9a_llqTq+.ZU@1af1nYsl1WSQLD4+)5APKJ&-AT)718xB@0PBHK!a;[MxF,(*ITS#O(#$=.N&~0?05t([:4C($P(WsYTuMM4z-/Km4x(fZk!_;rI0-^;?dlyK=KnIfa5Z!e5Pi[AWN2tW9unY%VgQJMNJvBhcua6[aD]w$z)oVopsxs&31Scd.Knf*C=2:($PH*F0iyu,DkLZn:;k5CE(OKHii,-Zm-%9D1tI[9IxrKMEkxCTAOQP.#lV83u15=o00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block119

namespace DiskCovering.N24.Lower.B16.Profiles.Block120
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j8WIWzf-1f*QUGLEgnxiF@BEg%Rg4T5tx^]2-:Z:ySb!Y.QlRD#2ms&!oFDo!J[[jRsF;$:1%*fh3u@HjUVz+S*D3mt6o8_wUM:sJF915XnkDoozF=Zi%mHP&R?4F%hu;q!tB4.&q5?bK00lk7Tnhm#25-sg,~qbkTn+05TnZp30Ji[lO;aV2GJ;;na0!.KTndN:AATSQMPPg+h!IpIy(k^V/m69OJEjK8126z7hy#J9@9l899teN~(2-sPjz/S*1,LsM2V-:C#0KvV-Fy5J@(s1Igg^ZzZZ#hd5QBhhfviB[Jb(f40J=+80IVQO*yLak$A%FI!ZtC8Q6P]Rv4O0=77EA$S@I(0g(8q)2&oi@IDirmhO~hIz!s1R!URy%0e6=Yz(Mkb3FiRl7LW-$5@r@W%K&092gO(caX6Cj5rGRDAPrI^i3Z0as5pEyh:1icupzAdwT@Kq6(ACZ3c:(11MLQOAO]$L3jqN13fd^bl_4jr1MUO=w~K&)CAe4u3-@TnykIUE?p?p6S_Fntf^MXh=fQm~Abo6100"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block120

namespace DiskCovering.N24.Lower.B16.Profiles.Block121
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8x]=,bR!)cQUG*U!XI!oHe&$c)hK,V2QYx=I20fC[iz1AWDnm5r^Lm-5[Y5Ss:TKjARK=a06Y7Og3tva4z1UVeF@V_9l$1uTHN0,SU@@CzyPJUSWLtBcQG2?b-6.o)(gM[Ku)+D07SSHLW%)yq5zulTnx$s5DwrIfE:6LKahO*sG,zw1&Krm3u@HjzJw%TS?xo~#u&k10+3K#rl2iXn!p2t6?BJ&P]d*=oIqCL5CDC?@#?-v:INe4B^roOA@m_K-1$4L*8%[4,ZGE[fdhy=pim.ien3EyF?~[d6bwLD5_XBc5di2wnt@.41OVXx4TxIk0W5%lkjQEXT^if15CXIT@JF[9KoQ~q[j7,X1bBh/WCFDU[+?^Z062gF1$Y&K-,O%~3RVEF!N3y01FM3fKnGk1-31C?7YqjCPFnIVVFP$Upf[j.uVbNzpj,o:OAxPvsDMOb5CU9)pn!@#AVp*kjKG9c5HP470LS6*9q2,c0BwQ*(DYqIfdp!y*h:I?#1i2J1z[:d0p36x06rMRhD.;,aYqzz7-y&:GaPZpjyVI400b"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family04.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block121
