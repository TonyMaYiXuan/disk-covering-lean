module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block162
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$b^xJfLI6Z(-V%F)=aq5Lw*[$uz!okEQiseu4!^0%38Nr=kUsr=27nDw4O;_D]s5$a0jZdOfl&a?+0X&22j8XufY1S]0jq*(v-h&&fDJ;UD0cJ~B%_apv-Z-iYYkKdaW8,g!D)aD0##VR0BB3#@ZC3BCGY@!5L$pV0Ft2QC5ICDexw$dbO33_14)32.Ow6,[qe0(C,h@&B0^1qPhlK,00FOX2LKz8?f(.3cK[&^p_6P-Tn)!V#o!18b1MN&Hw/Ja0u^J5q~TTq5FnBO2;0z+5Cw._jKhGL5CXXxMx#-45Cd8cDS$EHI.QhI.b^#fI99F)aD+?t=D3yxfLCBObUGUjfJM024M?-"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block162

namespace DiskCovering.N24.Lower.B16.Profiles.Block163
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$b^)MfLI6Z&-ST?a[Ceb+!V3zIKn@$Kr4N]t9e@1j6GlM*AbtA)EdUy$YTbCaunJ=VWDCFsfC+zb)B&L]1.(UQ8$[Z?&/F36Zf_;[0jmNjrUQA=R?4F%fGHpYH8T(28sJ(0$N.+d0At[H#s&*aFMtWE@3#0q0EhqxV*f)Aq9h~c3G5=EwMr,MUW^giHy]85b?/_iYCs@?T#bgn004*qy#ucy&/4%90FOg~07Q*Q2I2t/u-6SwLI7u:Am/Cw0+9f0APs@^1Z2U!zyS%WZaM*7DF6_ZkOABRJ8[(Gun,XpkOe0SVkm(GKv+l$1jv9ar63ZV0M&;uQ3#Bx$3Q[T0D"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block163

namespace DiskCovering.N24.Lower.B16.Profiles.Block164
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]vVrCo~LI6c&-U54qy_%:ms!-vU0ir4O+*ttdOW*/uAT.DJ0F?.?Ko/7Dzy#5dsK@7w3Ijj_02+yXAD^+wQrzD#r~@667fc5A4O;_DJ?,YE0BU9*fxTcfMUVljZvYy/7JvYHg;jWrMg74&$RpON-WH8F02?[:bOE?l!fU^jHXQ)2aj=ugI]?TTfJ)F1SOZEF!(o6B1OTo?EXC+=0iJ+;#XzWt2o/f!fTTdtJ3.F;Y(Nnh5s^5Y00H):xFE]60Cxckpwe8V1JVbiOo#%)QUNKzLfBAB0C:aFz5-ZyqEOz5z:h3J03"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block164

namespace DiskCovering.N24.Lower.B16.Profiles.Block165
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$W+ogOLI6cp-V%F)Ui.OmhweoW02,_QRAdjG!~dWI27nDrH54eIN&^8LVFBO+zyzuef&jReRsbf9?8u(PfDJ9pUJwdagKgFj=FME~mjg0=2&+H@6%a4zHGv@xAp7@XFd6@g0M]]wW#BYO1@Mk0fC-L[=ByJOU))&$XiMM%0)n*w:&3uyRiFme02)jLa8F=e[qe0piTW_Nh:)+D00FliFF+fRZVbB(18[socme:oN.bwY0~7(dfx(jKBm,ouq0rcLBrF8Wbx-kI25/kJZ=#@(g-Zrw2mzjehAJQpa5oAA05j0s8u$m1hNE$~m/Riz#]gjpW-q&+0DuY91GF5D02ROxXuOUA*]Yz#5GG*)"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block165

namespace DiskCovering.N24.Lower.B16.Profiles.Block166
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$b^)MfLI6Z&-ST?a[=$RJWD63HfD(Ukr4N[;AOVkBP-&;?#J&I_nlcCg1Mk/XXaLn2Q7=rE1XG][o8_AjYQTzHfZlZgw?%=F3P/FeOvCr!tQLR[05xzo16T-M01r#xAg//$?D%#-&(RVQ@XPG4uUe%O8-_42y#cQPN+1xJQvsMjCQuF[2mwfd/yEn2K:%&A=&p4e:VX+D18=LEHysVfs/-e;+YQFyAVm-i907zXKoJ:s8wUWw93kj,10Dc;:4UV8gb8d7fN@x_okRgLY+&tBCJJ+a15HpP00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block166

namespace DiskCovering.N24.Lower.B16.Profiles.Block167
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$W-GldG5^zX-U54q=fxe+%)^FNiUDL(paT&;)v8eWL1@RC0V-!,Kn5l7zy#5d6l4#+?97&,fDA3o2M7f$Alr3:#Q]RVGJ=11Kn52B1M~z^NNxp0]sReMfDA_Ka83Lc4FUi$1:gf11i!el0Kk]PbOJ8QkuRY?0xKW_qzdbLB#B5*a8F;vdetbO#r+ut001]k3(*5^*tado0ga2IS90Kl*qpo&2:;K4-2K-50D%A)AP#au6cLXkXQB[uP$MD$1)xA+iC@alMHPUAy=IF&(-Zs=fEq3WUIPFsQZNRB1c9oc9Aqy6VE_/E5ConBuO$E^5eGUT%9KDD0ZUW_00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block167

namespace DiskCovering.N24.Lower.B16.Profiles.Block168
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RyG@OG5^wW-XeR0+bs9;evE.uQit&ry#N=k0~BNrZm=$O6c7Q6OvCrUpay?p05KFO0_2CT4q*Y]FMtiIG]9jIg_J@90Hja:+5#+L7XvbY1W[Z+0,?=/31CTgBp*HlHUmHg02qoL0gMKL00Yugg]Q!MqJ6.VWEJaFznO?i0i@a.h#Qaq2mn6b!E[_hkO5yskwEkspalW^EsKKKz%.ypM[d0~00@FE4dNiIsDNm/V3]_^&-^oV+Xx5300F"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block168

namespace DiskCovering.N24.Lower.B16.Profiles.Block169
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$Wi/ccG5^wXaF+lyeU(ysK:%T:Ie-lfR-fey2i^_TkO7J?#kW]N-0g!-3]1oS1w-&hu^Nhc2j5HqfY1Sn1]Va^VL*sL0BDr_Fklpb0l9EZyFf*XGyq~Bj$-[Bz:*LF155y68:+;z0^H+FxUvD=FMtidfYbqj2Gs]JeTbL9=o*YoC-,K_0^^hNx&uI]].TUcVt$N*qEZ#+!99heAOHhR0lg46g1is]zKeqBFr?:=BmxEq1d9Mf#o#s&(Q-dsL-]Az79a$2s[5wx6jcNJK(q)X2m!K+"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block169

namespace DiskCovering.N24.Lower.B16.Profiles.Block170
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$W+ogOLI6cp-V%F)jZ#@Thwc:*Kn^=?:HyG[nlcCif%Dh?GyrOhsF%:7z$uUc2n^3Q03_d!0xHD5&GP_KR)7sH5MB=p0E2DT^I[I5KnA8?xEt031X%zY0Pq2.0$.!&0BB3#bOBtoiU0%Cg%kk5Bm-WlF+N_o(GnH&1ojo.tx^~h+oK=A4afihUIJI300w#iZbt)w3i1d8(Eu~h3s;Y^DMSIK08F7jHXZ^UVbIua8xH^Xi4X$0qySKds,S*O6yXBNfGIUdZGwPp5NL!=T7U%26hInK02"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block170

namespace DiskCovering.N24.Lower.B16.Profiles.Block171
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$W+faNLI6Zn-U54r[3kY+gP1]~KBN%p0M%,g83X]f@t*g40BVeZxxQf3NYDYLVFJPdU/eoRAG(00)BtK[rNGRf0w~Y]0,?%;4PZ%kNI(7q]2G7@05xz-16U0bxUvS^4_cB7xYPlmg$B;FfEz=.kI)fDbVk6ga8F;=detbO#r+utX~.8?2IK$$#:0WYY&sha2Z7M&2E[qNKnmnI%pQjzJLm[t6a#1g!7^[%z-7PJC:ul/7KR[rd.QK6WPn8wxDncb$Ux4JY-73_-BXTFM1ZBp4!QvzWk4Dc00V"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block171

namespace DiskCovering.N24.Lower.B16.Profiles.Block172
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RW%$MLI6WWaF+lyd[6,B%s/u70jL1P0_(/s)hK=-sQ;T*YJ,;T7(;I#4bhN5WDl);2A~5J3=y#[5DG;s+jWE*0):D=2B._f3=!#[&/E#_+zN-r3;+dj7;6GVbl5cj1OQ;vPzEp:2ml@F3G6Hdtx_0=C()2!B@UpB00T_sJrFk@JP,gwbAsrCumuhQPD@H^5#)#ihymY3H,G_1uwWW+01,,q0K.WRzzqy000Yl"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block172

namespace DiskCovering.N24.Lower.B16.Profiles.Block173
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$RaG1sG5^AGaEAaiyy%$ukU#M#DnJNPF*6Um6%Y~t/:QnG3^6T@z5v*OKn5fqE(x~/fe;TU07;MD08Wg80#G+B0~Xz3rUGD~fkFd70gHlZ+5m[9AOjHjE(z&@0!TmxAZ!3*0Gs/ZKo_DEs5yigM7]tfL6ZYS0_(HwdIBh*7UubbKp3zh8t@m:krXJPjDmQ82/g&s2_;z_Mf,w#05sOAO=nd(007[["⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block173

namespace DiskCovering.N24.Lower.B16.Profiles.Block174
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RYV*bLI5*WaEAaxZo(Y.YLq?e05C.ZP-&=234Q/2nlcChf&bV5WB@7_!rb350HkODw?%=,6f6P@OvCR[$@#)E02o]h7oZ_IA,EL~@zWe102q*d6gq4f4FUi$NvH!D0;YspwHC,n-GV)j?]P:R#d.Oc003#s,%SSO005N"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block174

namespace DiskCovering.N24.Lower.B16.Profiles.Block175
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77[8$R8.=rA?.~Gctrq34ju2ji;^gKRH5/g;;47C0L2*tiI]%qAo.V%aB2WC0K(v#3=8x=$RGls.$w;9tRN_^BmiRD8WLb86HEpWB!CQDA=yhiybVAG02qoL0gMSD2QY(FAAk;l)WEJng_J@9fKreF)@~Yhg__@9fQpa,y_?fGxF=iTy/s(CF&:P9BHV.txc~qg-7@K(000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block175

namespace DiskCovering.N24.Lower.B16.Profiles.Block176
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨964, "0RdA(2LcDg77[8$R74vZG5^wF/p@I_H?)$VN*@Zw697[RiZTbxSU[]g2mr-mF#g~Q0U!et0gHiA(*SLd05Kr=xF(nq2$/vF7:CuMPe;5QA?.UPC.6)w[Z5Rs5;x:e1OspYQ!WYUgbT(%XaK;a7S?dmnThmdLW*Q1:w.d-P5/M~6Z[a#00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=321 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family05.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block176

namespace DiskCovering.N24.Lower.B16.Profiles.Block177
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h5(fqaBSak/VgOZ#gnxiF9:81!ls.lXg6CCg7uE(NeSvlWPzR,$0?XDt0dxRr1)9TEj0@hrasWwH=9r#sVFAPd00OEGQIJ3fK:5M]Uj=NNfI7Ev0I:MffXxNslz/**+5n9BiI6)5@*8&81/9d*I&z.:0+1Ad*NcMsFMu5@G9~mV[GD:Lm-%/3ExN)3KK/j&p5VO9hzZvN08(EffVdMtLsTOsjvo;[4hEj!QplxX3bmE#VgL@^AOnK2aDbduFa$yb3s!&+*DbBBD]v8d6=lyP0%s%ECqp9x0rWODQ2-1FLGm-r5&&pGI3Zme!/qw+SA??10zv^iCjhsY04vZ19v&I2I)odn4o]IFNQfy!gCrpfwq0FV0$E_J@_JK(d:]pQ!Ud3mz-&1vGl/05kchF1[3Z=GfD^AAsEC0mA^;n1swxcV3WE:;u(,H8L0~nwQBk8o83%!3p[dsf0BfOP081kS4uk-W)Ic?seFg:tK++INdIExgi3.S$0Q!xMaWSwUg54pp0s+:7YzPrs3iNPnkAv]o]saFH0,,-I0pKMN"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block177

namespace DiskCovering.N24.Lower.B16.Profiles.Block178
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j8WIWzfkYh~QvhXWgnxiGUS!Z8YLq?Iz[$[WAOtm7]?H07Kyd&v0xE,-Ab._5?TGe40m6)dINPrm/ujU3+yYEXt.CcRAUwbn07l!a/3)2X6e]8i-!y!Jb%v;]1L9x[r^Lj[1t1PQJ?(4Mo;.n;*9wRUupa-o1kJ$S1WSQLQ9ushKoedlftf&b4]!,98MqY;kbU=o6NiHE6hMgFn0.kHUZ4(T7z/t(97~[B4A5SfkOvwFpa^CzG6!J26(9~VU-vSBO#yfb12?bKpm!ltECImNtLpf@-yk~v&LT1_ORfSih)75X0a*x$lM=n/N/#]TKp;@Qu&hKBL.M6y0AuCENC*gl5CNFT:69YEc:I8YAS*Z?MuLI=7(_7~DM2@ODM2wQB7W-hd-;!VWe=;IhG[Oz1=V4ZeSKUPTvz4B:,xf@Dh9tV5Yz:0qyXiBSb#/C6knHFz$.8W7Xn[9AO$y.hFk,=n3fh78#fmg9E*b:4CV*^*Hb[%-hx4o!~qWG0_us#.mf(5*x2ak0WuZrUk*+IxSJanHa9K/34JUqTp9di"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block178

namespace DiskCovering.N24.Lower.B16.Profiles.Block179
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW!fkYh~QvhXWgnxiG:_x.jRxmIhYLq?GEP!z:5Cbpns5yiO0Pp_JANn!~D99f;G6!J16(9~VSZbgS8zum!exwJ[QUK%12hbEC.8HiMp+I~9a0xLlw:QiOfb#%S0UK@xnTOwiP?*Y9i9[g.SO5xpjc?VEFf)Ic9]:&4&A]HUOMyfLKn~yp6J97$nLu.va0x4cxD?l&efWSG6=u[PK#0(h/^OnZfDB+Qx;pUsGXMgUfH)dpW[8d/FJJ5ZAFuVmFXfS7mNoT%AqH;yj(LVc1^SOfHH.^ff&zvZfsjWdAPV;?0s=4Jjv2[$89-y-6@yAG351eJED!/Sh*1C&tAa/*B=xKyaWsZV1Qf@t2MnH1K#Wi*fUMAKOwT715EXoZ7bbK/4v]1vXHce7f&xaESf~YR3dM4]s8kxZ1ZHtKqE04)1(F#^SuB)FlBr~(DU*P$*/Vv;w+ltGfF#,mCHrN70s!RzVYpi=03m4rxunvd5C@%z#la*35)o;7a:z,^1vjoCpnxF^,6I!EW.gLI(.6cdD1;J(0EX~pKs,XEAyEyoR)rxkA*yP.WCX~H/3qb?i_7LrCKZWi.%87MPA38m8Pg!VAayr@04rS"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block179

namespace DiskCovering.N24.Lower.B16.Profiles.Block180
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8x]=,abz7FV*qtm!XI!nHe&$c)hK,V2QYx=I20fC[iz1AWDnm5Pt/0+N&pIZRxmJJ0muOj27kD+bOAyjHtWT~6c=k@0Fx5:b9_&e1DFDv2(7xp%s+epBU_rFsDPQ~,~qbuxEt0B=F-+p3%CIiuZk2.pgJH40!@fo0,?!jJ^G5H91r9l1V$)zR0YJMz!d8Z9r@T20;+?r%wdcd-8F;$)2Ito1=HmER];xHyD&.C8_m#N)G!f;+-Bh;B&s+ADvSVE!CaVDlS=HXOq=.8f&zva2p^S%3.UtsDB3U,kO?c!(jbg#D,_cl(P%p27)xa0kjP?#!LCyo10V=Fh#(0$OhzLi!5^@zk[AeWN1cP.c5e[i2yX?K1.)$s$S=a7Tp)lTD:^SBdXGE_!RLSjWCRY!V/y3?2nQVIMF9)YKpaB4R01zhD*%Os&JY[v!%%0e(l7-H6Dxp8u,Fh0O=?Z(r0h7m9me26fGv.WLc78!EGs_92x:W"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block180

namespace DiskCovering.N24.Lower.B16.Profiles.Block181
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk5()@jGE?NKQUFDF!XI!q&p%).3Ni/ow(AHktx^]X!_r4e4eJHW#G(IOzqqmmgclG401Bu%MnM2vps)b:1jv[ro8_9+6krQmqJUWe08I2y24w_&7jOx#4qOU^NI!f)!8h.&fkX(U7x)OLJrp[=!FT]71FM2.1k(lZpCAO6o_3pCQ3HD5n0.j]3s488H34r*)j(PR%mHSwDzSlr1l&Lg2n?6%iAV#g7SIG^:Lx(!+2K+EsRgD0fI4!YdIFFXmg~jAKhMAp$)GJDq5?dY00(/.!qWjH0$u.C-3IKt;+!PX8C(Eg4S,9-Lzw0]UW1rE8HfVGAumzT6A45E4nT=P!*K39=C?G6jpN8O04DN0dK.u%hp.2kvFvdk%yJ%w]2YgYYybkL6Na&]hM^~Fv9N9%I875qZW=K*=I,,_7)9aeJTZW37sX=LMgf3m0fb)](lCIo-I8l$j+@h#(a-:gkTna!]62(7f5*=j]s6E71qc8;kKjrmd[E&lAP4Zo6FrCiH_D04kOD#&sPRMqH((G0?#x!60.c10K]zp_X9gfxqsZ[rRt!e4fT97/z%~E@umLa:o&Xb)2w+4(Q_6-:Ai#+Ohy!25]6LHVTEh;V37[OuKp,Nggb=cCmK;#_!vGL:!2W.3Rv/,,f;?I(LT3?%fE5,o00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block181

namespace DiskCovering.N24.Lower.B16.Profiles.Block182
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl8WIW#f.zr0QUGOWgnw[*M1EjDD99f@y76!vYLq?G7C..S!~o~@Dh?/*03HAZ!GA@U(4aZb+yZEqEzR/*5FTI)02OW4?DzJTiWPAM97I4)wy=Pefq:/!AOxzhkRAZO0oN(^/n6n24+sitJD81d,Effs:jCfpASYZ6fDtYNp+x]Y(Ev;&E(T/*ARgcofE]ou-UNF[p&_~.yktO%P!]x]8!Mm#1F&A0NCT*u01sWlQg-C;Oa%_CAwUCx!,$a.6e0peMFTjIp#Ul=AqE5k62Jp!0b~H10RRGwhGGOrTsQz0VO,@T50(H6gjgwz00Mwv0jNOwV_Ztl-Aa]DW-]iRkN[2DAb:gvNQoeFQXmFM00#gDAOzT!02E*gA@8y,I1mECx$po/pa3[k6ofzkC@oY*Py;X:0T2y.09gPgL.HfIMlcS5X#kl3HO5Q.f?kRzaNq.2ET^FrE(*Xz0C]S[&P+ytF#.0vWkJdb90Mo,AOKK+D*/,NI0VZGgD;PUAPE4/7/SD0niC:mwp?GQfCg+CbO-DjA&~$&-Wz]Z2Tp=IneZ^ofB;;[p%cIcfCyh]M7RJ?oj3qzQ:Q=!sD!]E%=[m924DklfldLWhym1~G(af~ECJAfm/Fg+PlEuODqsMY00f8:"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block182

namespace DiskCovering.N24.Lower.B16.Profiles.Block183
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl8WIW#a%3GGQUG*k!XI!YhsdyB%tp8uTBQ%)j0@etSpX$fbNh/Rm@cFyfB]N@(U3qFAb#+F-?45O=B?!LqF+LS.@mBMz!qDZ+pHkG]qO)PdckurhzZvN,~:Z_6eyq-S^ACJGT:%Vq6O]&hym9EKM4o#sG,zw0:nfJ1+^8%FG3P9:y,USWN-Dy4H=tP3jy!^qUJEheVhb/Fd9GrrT[8F0AocEU:Z;KG~mDi4l^+v12q5uq#S6R263PU/tn_TR03fD-vY_~52hH0VL_3NL-wJ4s8opofCFd,0qUqz07L+w0CWQ&3sxgQ!9)N9TmZ[n-Hng&28[sy%s:(Vuo!;XiokOszy[2UKrXElkOEYoRAOi#,nbA4!hARbnScuOgirwhU?Sqom2jm7Kw9Ppr~ou!Tqb_zZy:M-csS5t0v%8dNI*WYNCIRJYY^Wa5o8DfHbW5m1z52F0MvkN0GL1u6N~^3m4E:dKFJ?e/myLXZCU~bn=_P?YzPCO!c+n-!V3U_0wKh0HMkLU8n@S/1UDeS"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block183

namespace DiskCovering.N24.Lower.B16.Profiles.Block184
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2:/Sm8yXS]cO)GgQUGLS!XI!a*-Yso(U3p~:r^oh-YL9Dt8TD:!_q[d1w-eP,w*;;]1y=qME[J2abyF-9v_yQDxl?N#0B60qF+LSm/ACXfGuus0b~U6n(-!4ln0?!z$UmEV6y~SiFl#YZUf)^fE[:DxF(nnK74/=NUVW-84x$91,&RQ0cZf!0=_k:V*:=4lt2kp4#9i[AP%BrFb3BNl:JC8AQAxUi,Pn8zz(g~y&yD~(L$~udx(e$0$2bF%tp8t*Dy1GST6t#0XpDs0EuuBQ]jP_n~(tD&gfQ!61x@@1lFO4I=~0.6J7xU0c+4-fpP]+g77(uHRyB:8oUMwyBDAUzzy&L0~:xWn$dOuCfHYi-1K^55Cwz*1*,%wB;S,w8ZZM[Y5)M:gaF(@04,b_H~]3ph6thn5CVX3U@eq4MgXo8#0Q2e0iGBEoKY4r2ms,MV*vo@7]CV]03I30699,L06++(2[d3!09k,U006cCumoVOP5_T.=B[Sv18=PGv.MACAOn&Ph(!ZB3PU+U0O~*hA@y3u#!$,#1B;K2a]z+uh5$C21sEg%!GHlFvPC!m0HPo=1EB/Ch^yvI!iWIo020GF03,kt!5]!o00#&J0FZzzhzda:BY+z$01"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block184

namespace DiskCovering.N24.Lower.B16.Profiles.Block185
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2:/Sm8x]=.h$I~xQUHWUgg.a7d*=IuR-fex?kfg8EGA*^zi/_s2m,)EfCEZ0mfc^mL..lJAO^i5Kgd6RsG,zw0meWB1+^8%#s&v4EPxWK9sR^S.[7tbAOI;$)PckaAP%[tA3#z8:fLy@(4c$(+yZEq*5:(wK(QDC%tp8lcu0Vq!1w=e3D*O91V;~~D4,7DAPJuo!1=^85nRR;54VJf4g-@N&2UZphIj~qrojJ!0TJ-,0B^X+aKuh.kONu(3jpSffSm9kpbkt]Xp9g804N7Yga+XeMt_el0B5EvR2k^G4RCtHfCpS@5C]iaApP3^8vrL]XjcQ-+#6ue01nUrApiukw7;F)mZ$(X9nfF?x&#g24DStLfOG&U,vS2k8~]MxK+XZ,V3GisbHo4wH$VZ5jX(pw8]-%@vqo??7y$qw0s$_&zyXEi0F4knml%WW5L(6n.s2iFz[!~ICJmqbz$W1Wh(p?U2itH2oB-Cz1^S1#Kp:Wc34nS:he!!fP%s9%:Hq]c=DDfv013zsfGl7Q2gm^&G$0cY2(SnMpdPSbAVr)Pdq,elKH.y)47,O^0JlgW0Iu+6Km*(a06+k44&Za%00+c)[HvueW*[d$)Orsv=*V&u0024x"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block185

namespace DiskCovering.N24.Lower.B16.Profiles.Block186
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2:/Sm8yXS]cPAYjQUHWi!e4+S#PJ]x+jWEo:r^oh-YL9D0p;,%0oMYe2;yVZxF*~e0l,B61Jq-;4&WUC61XOq]6BnviXFWJ3_gUOTUctKU^/%.$N;&:zqqmmgclG401Bu%ATa[]1Flo[&/i13w@Yv,C/UQS0GcKAb9_*fUW=?2BU_R=BtTB)JODR5:w&#sBfvxiPy/uR1kZ]TW:8%a/Kz_EF=Vf95F)vZ03UA&@zVYN1)AWS0_SvHhfRS0pP(Y5d4LB3J-R68k67ve/Kuh(ApmOuvC04eDIoNY0Hgu]zB#_NIe,8q0Hg!TKp+9q5CDh/xBvk!0nq=BfC_OQXz3h4gnPjcN&x?.1t.i8qJToN-Q-7C7svnr2rbA6WC8#aLc75Lz_?WEHHZnVD1gR5fEZu?ict@EAOI)-fFj5UJKh0;d@emEfO&xif%0Ir01QY3.Cp-ZPq?hC1i%gO9^NcWHwVD?gddUa0stj=SO=;l-1Gxc00Afm0Sl0PhyoxHz!4Au3CILD09AnC[#1wxL.p7u04E4EyMY5lhsXd4xcUeACxCv(J@pbM0Te?]7/V6&0$0!g7We/l.Q:2OMgn)(ARhn-0w=Dk0P6wp2uy("⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block186

namespace DiskCovering.N24.Lower.B16.Profiles.Block187
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2:/Sm8WIi)c1Ii/G5^D2-SXRS,yf@8b*fPPSW%Ea5pC8G%s+Sl-AT)f0:FcQ0!lInfl&g[^HJ?xn]YgXya3^hLg1QU7._:ohcS$RU;M-Q0Sc?O+*tw01Bd~i0xAw+1VD=cac-a??e7GhcL0(lrMbRfkRb*DE(Z00B;1r/C-=N+0Gh/L1EC_$h[1*H5mX33I&25.00c[E0+/6b+@)#EA9M&n1P5:cOB6eJ27b?Bd,PxqFR@3H03rG=gZ&y&AOIlW00jXBz,%xB0Z9Om0og]300KLl"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block187

namespace DiskCovering.N24.Lower.B16.Profiles.Block188
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨166, "0RdA(2LJ)477[8$R7D#aQUF3#2IWvNfMMSFL*:Azf&12_GY@7O-5i5PME$[w83X@T5C8!6fK@eQFa[n803~ouqz4b@1rN9.3FrYJ?)LmlKm%D:05zBE00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=55 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family06.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block188

namespace DiskCovering.N24.Lower.B16.Profiles.Block189
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$Wn:*2GXOMIaEAaR/uUe1D1OKRfD9@t%s#+cEPysLpiKY@0k9VI0AUdD4O9YXhky,h5;_)eYO5F+4TL,Z-:Z@(hky.Kg46,90ksD(APW%izy@$u)MO97%:qCM05+h23Sc6Neak/tSP7s2J#bH93iYZ]nTz=^98btckN?Rt0+=?&08Eg-geDCbP;yvIjljmkM_P@$-]a=,gGVS:JOlvv8VG/H"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block189

namespace DiskCovering.N24.Lower.B16.Profiles.Block190
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Op1k77hvpWkektG5_Oo-U54b:K&EiD15^%5CRI,#s&w4QUErpX=CqNzwRu67!vRSa^jJUUH~?x83X[g@pkxA0L2*t$Q?-[qJRuU0K%9EYM:sNcmUg2rT]RB&Hx4+KT,#PUJ2IaDS!+jE[R^g3Ni_d3Hg_68c:P(U2sof4K/D!pxl4_0Ax@CC.6jQ97e^NC:0vO3JQ@]1f:#S0f8i.kOL7^0G[?Ss?0;x1qUqCm-#AR)[fP~M_g~d-G_pSz).ah1waPG9tj[;1Q,D*KpY;j6vO~v&]]K4A]zmFU:3H30kFUr02C3Y1yL3"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block190

namespace DiskCovering.N24.Lower.B16.Profiles.Block191
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77@]tRW/.PG5^zn=RtBH+9eb5$RGXp!DLtH1]UkZRH5=gvH&wHf4H&%U[yZv%pf%Yd-m:BWDo&~L0^$=/uldNkO72Cfc*g#5f.k8;4S%,ga()m02o@!KKubeXaK~@C[L?I0Te(6E)W5m3.bR;GYNbGR0XsEfC+02zy=J2tYBcYCGY@%Fy-U,MR?MLC$Nl/s!=Kp[Z5Xi18@]lI5!]wHG$Bwq5uKpaX]z*fIwg,5QYH2.iIu]P*4H35CdBPB2obH=)f]7D8y9(4Faiv;^@L/1:?u78F6yOfG^LiI^2aWj,ntK&;YcECRC^n(genq5RQOgl!aLkmSo7lfWb=xh)e[TL/9L70hA7)"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block191

namespace DiskCovering.N24.Lower.B16.Profiles.Block192
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77hvqbR,/cLI6c)!ao2sAg$xaTBQ%Y0MP?$2QY!?HGl&3f&h8^*Z]hW)foft4!~#tKn9]=11^uk)j%6S=BwzPFaee!s~8v!5cmMPAU?-a0AKrypbZFo4uCM$vy_Zv0TpNgTfhdB12@N=ZoFIuh.p:BC2R(TToc$&[qe0(e+n[QWGC_6007&Ikjf3n7lnW!0z;A.0ZEjD2!I-BR*x(R5FW%FfIOfL7)SunpkZR5hJgUp!T=$D-8O;&3QPhHfC20fgQEaM#J~eA)C2(90jUT8Hy_lf1Q/le8z3_T-sowM05m[X5da#4),H+y0jLB328K2$U/2VJ.A8!:Cje,JGXzWs*fb&@7Ql-QM-SCDKpzkV5dvEyOaQM42tjs:Pyu5CZ2,H30Vc(-"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block192

namespace DiskCovering.N24.Lower.B16.Profiles.Block193
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77@]uWJVnuLI6Z&-V%Fq.c_%ils-oe%mGDeLChdC1_Fec$RGn;]/fvN1_MlMeF@UeA?.Rn0TlQJ/J^l]67Uu@2ABmW7+ZCO[~g7#0g0G:3b/yMD1Zz@fCfGSVXA.(67T?n7MK9XB~?;J0^H(ExUvD=CEx-o2^9o.?&q+dpazap7)%6H]^O=ipRH1hn4hB]Es(DXPhl9A00UicQfN0IKmf(71CXe+AWBtO1@T-_1XIPj6rN3@2qx5?i+rI%00J%L0Z_kFhz!mufJ^]h3.m%([7k9aV%-i+Kr$I/fRX;x6op6wQ2.1U2oR$Hw4fR&5#fP31[tUCfq4Xhk@,t,0a;XR01"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block193

namespace DiskCovering.N24.Lower.B16.Profiles.Block194
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uWHuZcG5^$Y-XeQ~l9X,hhu#$*Kn$%;Y5:5LFYYXXFeUH,.[7zdd-m(I$RG!a;@dIG0g5sQ*NcMCRzL.VKp0E_KmZy!?e8L=APQO~F7Odq#cpqyrG&l$VFS^uAOjZNhtGg0EdUsqW0-L@un^N6g3^yQ0&1~/0ANetd4V2mh4=Uw3G;wBMSFsK$RpON000_Pyu5+Ako:&3fGNZ!sbVoH158H&Fa.P@MF9d8PHj]JB;IDM8GNEY04P92PzM1j*uc-gssW~eMNla/&G,nc)5[D!U?@zwGGJy/1S?CBMgSlPjsU:az.8)C-58Hw2*w16Hcc3F0C"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block194

namespace DiskCovering.N24.Lower.B16.Profiles.Block195
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]uV^N=HK:$T&-ST?cVkCv*RH5?~0m!fG2J~bQKKT[ZKn78ew@Yv,Ku~_T8eju0yZehE7$xula^jJU@yFBdm..aO68aPdBCP,!,!LDb%K];Y0ljJf,C+UK3J;L7OvCr!)&oEWfDE[B05bs-fB?K~=9@]K@XPG4Us^OTF.(YOw-:)A8-_42vKWkn0UE;~$BafJIbI;F1J@U^F#w9=69G@w32X+/U.yDCQGqhbxC^=/1t10l2(M)=wgF1)5MYGb0+kd(f_^nCFo39w+XK*m5&*D(lGq?,U=0a9*ef84vH,S#1g0("⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block195

namespace DiskCovering.N24.Lower.B16.Profiles.Block196
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$W,_cdG5^zo-ST?bjRU]yhs/rufH196MnM1@^Lg!/0Ah=R+pHio3J3tgOvCTspca4(0AUm-1~3ss9Kr)oFMtcwG]9jI#ksy.fKn&[Z2/ZAi,DOy0TfUHfl&bc31CR-NI!l9tQLR@0AhrQ7-qW](t@atfJ4ArfCdpSVXA.(OW*;S!Z!e5Mf%]LkWbdBe9TwTktno-Za=GAL58tlmQ5CmOaVwRXn+n06cZ_^B8F7J1](P&fvJEg8$65#06[W^Pz1-?%Yfbmq)Z81AO.7/xtD,YK?7Pw5P+5pLYM][WlRA.F_i=*02GrL$Oa,6Sq*fefG_VRKm!dHHUPsC1Wf:73;U![k%54K0^*5r0JWPa"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block196

namespace DiskCovering.N24.Lower.B16.Profiles.Block197
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h777OjB2?t5Qvg+F-U54r)HY+sQ2E5GKnPW-Ffd#ykO4JTU-[c%@ZC1p68He0AUc3C0G&b1KnD[^025J/qac6#V7dS;1~D/RFcD8cbif8Z+QU=/c$dHg9qE7!fX)C0.v&sj#J&l_uS=[A1.(K@!i.9ad-(=KIc@3C[rw^z*Vd?-4afihZK5^Y7J#h802zn@R=w%sJQfT9N+1GMgus.R0x7iGZ#SC^l_rFi!h[@.iGZy@Tnmc]Fe14EN+3RNgJVNL9^iO-3iugu))fNyQ6jHFDv;H[8jVbsB&@OH6(9pMuCf5-0s,@yuE$2gkVc+:D;,Q[6qhY1TB&R(YF&!8K~o6:a/B8eWx+1:s;_/L#bT?hAgX_bRWJlOtW/8:nMkErp#Y-I1Vr"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block197

namespace DiskCovering.N24.Lower.B16.Profiles.Block198
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77@]vVMQGqQvg+W-U54sXpe]6kU#xvfaF!t7@HZfr4Q[=Kn7h_;ks@_OW*;kgK7Z81=#9o0N9tn0eXyrI)g#5D3]Qn5m!J4,!N~[HUvi88[n;.)(~wlC-,K655K;?bO2*BVuf5l1X6$u+5j1RYYkKZ#J&J82TTBEy-Y11F%tLy0,wGB6W_3$wh@c~].tTwPwP~on4i&*00FlN7cd)-TSG1)x)hcKbh&i[1OQ^_8/IRJqoa^0=K]%~xw*(;$+?MF-kntlql=X80MDRT/pbf93]VYUAQvwn(f_=M(d1DK1^FnCs2~D1q?P8*q,%f[OVX$S)Cx+0J[cm,4+G%v-3+&j0s.w,m-#%@B+tYW7;u@S!OC!PUyh6[]x9KSfC+:W&&&ZR2nrv^C(L^INlAeKfl:ka6XXN%003pA"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block198

namespace DiskCovering.N24.Lower.B16.Profiles.Block199
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77@]way1+pLI72E!ao2s$9-#d%6@B^q5F^f05I!R#s&w#4FDRdKzl$D0k[)SfHWoWLChd_CGY]Yqac7T^N8(N05wKHb:iT9D9]0[pbaJhKmZyh/ukWafGHeH@kfBt*5:(v7;-3WL3F;/0M)lx=8AkZfDKH-n2m5A5o7:sCIB$,xFe$v]=^X%Pu8hL%umsf5s-sRAOHhR]4hW@JPsp:R;!OLz^/MgLaYsf6~@Uj0u=^o1G?M12/5UPM$xoH5L^2/h9L@EbRZfSz%c^su^z;5+*O7S2IDG#5M@WA1ZFTq5pFDDaU2-[06+:n5JIF0aa4c~2rkM4FkGP^LC,88u=p,Y6h#umR$x5A6P]/^ig27W2CoqTS-BZA5)#h@6F_6!fGadi6@h542moBL0hr4yXqF]]1Pf@G2@k5e4LB[m&J+NE)58EQ=jwUw@OJrn2wA[Zbig4OkOra/0e~bGAP]KM3ak/W0,8]m[j]mF0J%Uz0JNo"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block199

namespace DiskCovering.N24.Lower.B16.Profiles.Block200
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2m%Vn77[8$b]8BPLjXl)-ST?cl9CDI51eX008;6_0k8uT8?5=+1^nYo9Kr)oz5q8/WDo(we!vFw3~0z7yj%u/v-bpn1_T7w01X:Z6b1qy3Re:P-3BOc+_^)ACGZxy9WV,3V]O(D-0hD~7^g=:Z&(cgC-,Ob05QNtfB?K~Qi.:rqad%X5%V#BBhSc?Htq=R19AWW7Kr;cCJ=PlD,5Ddw1~s,1f)d.kwE^xA)ZenOaw=PfC,)=VNeN3024=*#c7hmML~d&RVosSVxdr~M72dNVvryRe6[9&1j-~CRw=Dp03$%4)hdNjrBFb$3_@O]#Ijf*5C%1hn5lpvKm::slnMn.Dj))D%mIyHf3JYGFKVFS7wUi.8Ah,G9OL2"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block200

namespace DiskCovering.N24.Lower.B16.Profiles.Block201
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77hvsVn!VsLI6_%-XeR0A8iBA59maF06AKvr~?U~:JDKBXotWCZAL)/K:h3hY5+AxYTVy2fKoI7w?%]2Qm@cMGY]QB2cQE%G:Q~ZSO~HJ2)U:O4FR^Sr(6um5F5sTYd~m=X:ckafHpJ$8jyVH)NnljkO8Qn0K:p&YM:s@@yF5j9Kae7vKR9)@7/~;r4[o%qad$ZfB+3JTvq@xYk:[6B-XAM0I.k@f-9zDVxS,c7?owNh$Dz%0kHrp1u!8HLli@2NC7HfV4w]I3[G$^d^nlU2Z_MlL6Z2f04"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block201

namespace DiskCovering.N24.Lower.B16.Profiles.Block202
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j4hjedBSRb(QvgPH!ao2sDvlf1wMrkgfH5MXRxmJHBIp3UAYK450K5B(fH4yIpym),68HeRD99iSeft0x05PK/Df*CFQ@umA05MDifB@^b#lc[R-GFjB0BF2Rps*Bx8.:~Sun4Evw:Qie-xqxW3G6Ef)hM4X3Ni[$C,X6X003*[k0S/-3?8JiEC=iWt[5ks%zQP[609s?t7Iq.v=HpkfGJkO1Y8z;ErYGmsDKf+m2d_eV_%4$wM:BCmKxx6rLPEr4qM@NjgbslQK,lWlXNMBi]dCiAVDN.I0A]3EX5G6b6poit$@.ur!qCLp[DTt)F4R!089#Vk_wEk7O-RBtZX4+NDED=77a=Y.O:+Y)/LO74zL4e9D;S?fHQ~=03pei:t=,pM4^u:g^J[=u]d25giaHMAud:_7c8WSP#A*7a:iVtD02+Ko)][XZIlon5F0s1Cl6cJQ2,arAqvg[*BOC-0aQQ;"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family07.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block202
