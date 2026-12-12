module

public import DiskCovering.N21.Lower.Residual.B12Input
meta import DiskCovering.N21.Lower.Residual.B12Input

@[expose] public section

/-! Pure rejection checks of the production B12 format. These structural
checks do not replace the actual network, shape or coefficient gates. -/
namespace DiskCovering.N21.Lower.Residual.B12InputChecks

theorem zero_response_denominator : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨5, r"1OZb+00,y/1qB2GGX(@&0000YRssM3281s7Q[y?a000o"⟩).isNone = true := by
  native_decide

theorem negative_response_denominator : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨5, r"1p!k,00,y/1@c8FFa[z&0006bssaE2*h6#Rb31Mb000I-"⟩).isNone = true := by
  native_decide

theorem zero_taylor_denominator : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨5, r"1OZb+00,y/1qB2GGX(@&0000YRssM3Vla023:N./1xm"⟩).isNone = true := by
  native_decide

theorem truncated : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1111, r"00C1&0RRZs1q1?EL]bL?L-!R$a-XMz7:phH0^mdz4G4Syr;a,-T:t/NRsVfvfGjuwKo%ZapbHPJpbHN+:(7afKGgbCPp+R$Bk!l%sy:+d[y/a*kGekCljsxglj#%alj-,clj]=elk5_glkF4ilkOAklkXGm&!98![XfGsq%,KuT^Si0;f!Uv9&dO6lm~DCxBw3~2b.~x%:mp1+yDoga[G+#0NcKSYy)mv&9Du.ZtZ^/8+&X60NeXutOIT.:aY#D0MwE"⟩).isNone = true := by
  native_decide

theorem trailing_data : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1113, r"00C1&0RRZu1q1?EL]bL?L-!R$a-XMz7:phH0^mdz4G4Syr;a,-T:t/NRsVfvfGjuwKo%ZapbHPJpbHN+:(7afKGgbCPp+R$Bk!l%sy:+d[y/a*kGekCljsxglj#%alj-,clj]=elk5_glkF4ilkOAklkXGm&!98![XfGsq%,KuT^Si0;f!Uv9&dO6lm~DCxBw3~2b.~x%:mp1+yDoga[G+#0NcKSYy)mv&9Du.ZtZ^/8+&X60NeXutOIT.:aY#D0O[?"⟩).isNone = true := by
  native_decide

theorem weight_row_order : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL]bL?L-!R$a-XMz7:phH0^mdz4G4Syr;a,-,2eb&U,#B[0:gj:0b%8+0I:Sh0I:6Fy!e:v;N6mX[swu3KKgyMqv;-LvOc)@[/jlTK7l?;K9N3&KA_FDKCwQjKEXb=KG8nOKH)yuKJh-3[U5[sqBH1BLq3ep)9Fn5,]*(r/J$XOKz9HEfB?G(dA?[K&:g=4zyNu;FCyR@4ZG+Uz&7Qu+W@0v;$[$0x3.7G4ZpSlz&7Hrs]q=Y4xJ-"⟩).isNone = true := by
  native_decide

theorem weight_dimension : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL]bL?L-!R$a-XPkF&IDj1[B@bG$Z%[p3d8VbN~U8s]QpD3F^NbDo;%v)_RXyn=^OZ$4~[@DfQ:Xrk[qk;WfmIeG&K5$JHN9Y.,dS@s88I?hxvy?vU#z?,1*!?~v:#@DS]$@R02%@eu8&@sRE(LTAt!W@/N#XVMw-KQ5n206Ski00*1i&E)~yfbIYT00HLu/JP-zfOh_?pj?C*mcTaeZ(9J]8*?*_0NcA=*aqI)ioiDhZfgMB4Z5rY26"⟩).isNone = true := by
  native_decide

theorem zero_rod_weight : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL]bL?L-!R$a-XPkF&IDj1[B@bG$Z%[p3d8VbN~U8oA-HO2duyXsy?=pT7WD(Z9o.u9Y7Wyr[MkontiGCwx3,,?he)MA5;uYvGzyT,yd]+(I;O+(.jm/)hE-?*C*B^*(ca1+b7y5,6z~9,zVND37.e[ne-^^pGarX]JMQ90PTG603L66H.Sl(1GoSW00*1uo6P~,0o(uwfpYRLTL9a:y/((+ZOyO?18(hrU:kdED*)U3xvT;jHtMhq08O"⟩).isNone = true := by
  native_decide

theorem original_key_order : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL]bL?L-!R$a-XMz7:phH0^mdz4G4Syr;a,-T:t/NRsVfvfGjuwKo%ZapbHPJpbHN+tor$mQ^Uwix@vbJzMpMA[eW#ikFGwb//):rpijO&q)(zxs86O(tWT-:uurZ_v[;~6xKFlEyidAMfX_]9jQSHk&!aQw[cpoT[QiC/z2F149l!v206gAMZ:SF72XFu$03L5N$hZe?Zu$kw4Y@Osz&7/-wgI-[;XV5IZ^#6:4Y-fWz&7Tv3jo[y"⟩).isNone = true := by
  native_decide

theorem mask_out_of_range : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL_CdBL-z$ma-XMj7:pnJ0^mdz4G8/Ir;a,-T:t/NRepVDfGjuwKo%ZapbHPJpbHN+kPFF.Q^V8qx@vbJzMpMA[eW#ikFGwb//):rpijO&q)(zxs86O(tWT-:uurZ_v[;~6xKFlEyidAMfX_]9jQSHk&!aQw[cpoT=bP(cdEf)JJAeT50C~Ki,%uUE4&VSh06gAkk#G*+x%3N]Hs!Dl0Nd8U*aqC&w!k*,zqSFlHsY[i0Na^tECX(."⟩).isNone = true := by
  native_decide

theorem template_out_of_range : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL_CX9L-!R$a-XMq7:phH0^mdz4G4Syr;a,-T:t/NRla:=fGjuwKo%ZapbHPJpbHN+ecy;WwLX-k&*#%m:Gsh8rap,K[s3/4kG4L=1pDLeMEWH9g!*Lq#QLQA1p4IqMEfNBg!?Rs#QUWC4EyB!&!IEu[ZGR/r8DUao*$P@&j1~@+yDog1I?@D[he~LcK[wA0p]~Si,30k&!Akqw/IBe2Hv&,z&7UCwgI.x]jd$aw,tbG2He&GU:kK.01"⟩).isNone = true := by
  native_decide

theorem response_row_order : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL]bL?L-!R$a-XMz7:phH0^mdz4G4Syr;a,-T:t/NRsVfvfGjuwKo%ZapbHPJpbHN+:(7afKGgbCPp+R$Bk!l%sy:+d[y/a*kGekCljsxglj#%alj-,clj]=elk5_glkF4ilkOAklkXGm&!98![XfGsq%,Ku,9D7h,]*(,2b+Kn.pJOT;f;VL0p^LE?FVh1cK[wAT)c~bz&7uoTL9aZb8G[^+q+-J2Hx8Mz&8HaYXIAdx~v0k6KJ"⟩).isNone = true := by
  native_decide

theorem response_dimension : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL_CX9L-z$ma-XMj7:pnJ0^mdz4G8/Ir;a,-T:t/NRepVDfGjuwKo%ZapbHPJpbHN+)6a:HeW~/PpItthN8eAjRDCh=@D9zrA9Q[OC(tL~C(.X-C)6j;C)Ov[C)g*~C)y^3C)@97C*CLBpFn5d?hSLNNN3TRx@v31cD]GK]9il(%m4#TZ!6D$2XFu$01r3RH.^-u1GoSW0@EgfYy)n6?]==Ow:H2w4ZF4hfNkxttOIZD/CBR8+p54e0XB"⟩).isNone = true := by
  native_decide

theorem taylor_row_order : (DiskCovering.N21.Lower.Residual.B12Input.decode ⟨1112, r"00C1&0RRZt1q1?EL]bL?L-!R$a-XMz7:phH0^mdz4G4Syr;a,-T:t/NRsVfvfGjuwKo%ZapbHPJpbHN+:(7afKGgbCPp+R$Bk!l%sy:+d[y/a*kGekCljsxglj#%alj-,clj]=elk5_glkF4ilkOAklkXGm&!98![XfGsq%,KuT^Si0;f!Uv9&dO6lm~DCxBw3~2b.~x%:mp1+yDogFDvc/05.3sTL9aab8G[^+q+-J2Hx8Mz&8HaYXIAdx~v0k6KJ"⟩).isNone = true := by
  native_decide

end DiskCovering.N21.Lower.Residual.B12InputChecks
