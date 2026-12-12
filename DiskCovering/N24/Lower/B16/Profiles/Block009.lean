module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block364
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77@]waW=;sQvhan!e0P2j^~qWg7O%B8o5u=N*@G]01P?]V*:?7Isi3Q0qp/p4ga]Z15qD.IfMtOegHS9$RGp6[v4oLYeqo,i,Pn302,~/RKP@Y4HKvXUIHKhbW7+?QPKdUm/C,J1+Q*z1tW.3)(];-r~uV%55K;??Z-u!#R^BB2(.tjv-Z*ptTj*.J%o6Dr5E+VjDmk!@)Nt9$I%%I$N&J,flp[+2W5vlg~CuEKm%.X7mecZfDN#3;,dKc%zzGrE0T)fQCzA=+BS=$5gns&hVg)ADc&JBjk4KLh_J3;=Eb.C1VC.t0k~)w(l:~XK0*U]AO~y*/o.zC44Z&GF3c@$3xuHp4Y+O)5L;27.9LDyOcV*NB4IF-Ic?z*(4E3S8+eckW(6;,04p%S/0MePE[kjgQ7F1f!ZI9&auEOvwg=0U%m!uv);o+]2IM9I3#N/fx;m-~6QTe&USSLnZ5fat2YG/2;hwY]+,;K@40,?!-atpS2Yu#(;ZUVqDb)l3odU5yUJ7,Apnw(1Y%,OM!(o).E0xTq"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block364

namespace DiskCovering.N24.Lower.B16.Profiles.Block365
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77hvsf+ZarVgP1%gns_vbWuLPK6s4r0TpVL0gr?pU^@wVzy^89@yEX]^G2UNksp8!!UNO+02^aC5CP&pfDP1Sqac0#AiV$;11;kbFcD9nmHYr=fX)B_ZoFI.5%;!vKmasfp+R?Gus2aJ]GcMA]^Yh*ke_va!aNX&iTdE417EFD&?I6ex~hnEgaDeV#)5*NW,_X%0/-EHon=FH6XdO-+gVmr1$2N-Xea;aBSAQv1aXZ8g*91h5D@9hR=WtMQvu7=5F$hf*1~~6G;)#v!GPKz=OCV&wpU[xCuIl*qA~$Q=3jyEaTweH0JYV]-HOm(EfS5!aVV5,Y!eELLOBoygaDd^E/wxB%PPvRS[-l:g3&mTWfFj#kuWlqLOF#aN+6QfCl%0vM:w/lz-U1)FaW(EfPmXb:]2,[08g.%l.E[-fTAEK=F*I9-Gr0p-44L.i$H(]ZHe.$0eDD21D;.zm/G~H5Cv_sz/7L%/&%7hih.5UKnMyelHfp5MbUL!hylG.iDn/OqUgD.grz7-R_O2M,r)&zn!E=BuNR0bD1c;/49E)=Lh*RG;z.(%01?"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block365

namespace DiskCovering.N24.Lower.B16.Profiles.Block366
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j3JC_YBt#q%QvgO^-U54rUrk,:RH6G,KV%gv2Eb8_o8_8ZG5^JPpbeA,QIJ3uDb=fky21,kG5^I$VgK+27Jv./ZOlfv-3DJz7MK9XFI9]T4TL=b-:Z@(J?(KM7N8A-E~q(#.HSAyE(/Tw05,Q;$$*M@8ZS=/ECfIRJ^*,h6!d?87.2CdEs&p@p2D!URHCxrG7Io4=R?JHxc~qf1zGL?.Cx^EK+rji.~fSvGY(:;F#tErJ@pQh7/Rn=A4BFjz(5W8D9SmC$?,!4HVuQAilVs602Zn%2cY*E4ngoaZsXi;xPbT(5$t*n&~t3s$X@GKN67RS@5/a2-*X$VI,!UJ?b#Tf28e(TqNwmZ-1B@7=E]2X2m!o.I,(/+gdsM@(KgMn!BDuj3%[Y5,,qxZ)=:jHKrjW?P_N]b8mk0L+XP:Q3:iTcj8TFh]R.EPg(yNWKrn.c3@.[^9HB@VL:DmzHC7nAXflQ;3@$/1itT@P+5jb:GKe6Jc7O%wEMo.2MF67+00%=6L-,LFa)4[-iXfN+L-wk(0G"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block366

namespace DiskCovering.N24.Lower.B16.Profiles.Block367
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2m%Vn77@]xV:TQbLI6c(-V%Fs-)g58;YhDPQ2EG%paT[E#Tf(tF#G5L0iXjD3^tNCT7cMqKs3Mx19$fpfG]QCpym)767T[K(U3p~8@NJ2UqXP;t3U/K%m;TQfe?Phy/nl(2cpvf3Mc[zD1Zz@Y5:LpZU6!/12TZX:p)W%j~:@!zqlu[3HsG2nTh%[kr=i[.NyF^hgc-BfB-B?FbW+&1&JU4Diuh8gi,)N07vlxYY;GA3IGj^u.BGG0N4cr[XB&c-C&DAz@/gc1qQ#xY/d9oPyu1UKoAOo0Du8N)Bp$ofdg-/4FHG&3^C;:pfmtVf.!Db0Z,x_fThZSm,xi0lnNza00JeV"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block367

namespace DiskCovering.N24.Lower.B16.Profiles.Block368
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk5()@jGBq6.Qvg(E-U54r=jTDttROL^.?ZPKtx^[~51Ifm0Adtm8JK@cq5+=,Kn6Dg]V)d40K@C84x=tTMF1GZ05R$W8mJ4xz5y22OaNoVRg4T5iF?QUAYT9&0kivy0AeNZgP1]em%s+fMnM1/(KY_#exw&r/m5pa7?VU#0Fu7^!EhPCI=asO8VHxctx^~m[Z5df3GkVVBLtBtYwii[2IK$$07KZO76qYL83Mwv8oxjQui!/aXf_vuhu]T:MF1-5*B;jF4*,A&mVlx:KmmRLMRWyV0I+PpVE[,q1m;Jb#0ysf1zb=TIad:vQ52OCieO6@Vwkoq5vDDQ0?I_wL@oEHC=Kgm17;Dv0BrjT*n=9ivON!D0iJ[.#j#[vv1C~mU/%h*CIBa(7$#5+00=8sD*.4b5W@!24j5.XfNRWrU7!OW&BQYVejk8?1PfF23UZL8DM~@FCL/JzS&EXZaG*tE&~y[(PF2Nm-h:K:0d$doy+yEKKozzE&~y^RP*w#6Rz)R2#xz;]])krM5oAI:F([8aX.QbUVEo51gt4rCD1Zr/8a2NGZ~zEmCW.C"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block368

namespace DiskCovering.N24.Lower.B16.Profiles.Block369
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk5()@jBsClsQUFJ1!ao2tc5BPmQ2m8ZAO]tyyZ~rQ?+C)aEKA=5yrUq12mjar&-hD4qF+LS5m!J4Z.sI8s]$!*2KCedy21,gNdOuxn0=:K0;+_e2DymWUjY@CV6;yn0]X0A0BB3#@ZC3BOW*;cVRZm#i,PC@Kn..eX)qC20iksO!e%G;B8bROa8F=atx_8mx1%7R8-_42L$rDf&m1ioA;KsPT0kCQD#!r.j)OdK0;32MfU,d60uc_tQGf$dKn3uR9wbDRW55A506IVs7!Ax)i2xu400S.[e=4ZQ05~h~Ko0yeGX5A-5Fo=r=c#=8WEKJ^G7V9Qhb1V/=Z_JwR7wd)oM1v016LdfaCu,LFboGNQ~+2DB4w8Z%Q7X!X=auDWDL(RW[u)O69jjGS+Oc5f.cxFtni%?Axs8f8GryS3Gpf:d-oXQ1*sW-CPfG!3WN(n2C9fg$O6#,04"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block369

namespace DiskCovering.N24.Lower.B16.Profiles.Block370
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77@]xa#S1^QUFzU!ao2d&~oRuMnM1bLV)BaKn9]-)~Q4L4v+xLy,-%q4T$&v3+Tuo:Ik)fmgf0=3Rge^)(~zGtO6fxhu/?X9RM1c)xh4cU;Ru:kPm.j0KNUipbZH4y#QA(MF0Wmg%kkbNCx%dE)XKu*jov4D8JkjG70+C=R?DF05.XyWCL-lo(42RXMjxT4#h;SKqkS8AV:mXCZH4IE%bmuV05BDBn$!S3.0WffFuJ:3TXie)e4bN(SQK%A^W3b)qokG0)RC]1RkoufPfuZ2=nIT/2/Z_3h-H]0V:2-3^9dYiy-OMU-y]oUI0V=0NII/UIHKmUI0J;D;orX02~uoBEkf*&d:-u3bYl#fdD80U;3Y:GJqcYTmw6BJCHyR4gl5A#jq*55EY1S1dzqx=Ey1i0lgOjXeEF)./nCWqP!PEycaA009EJ@-0DDa-1C2y00V#!d5yp?fNlUt8KMCg-aUJd-wWE:X_^zC"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block370

namespace DiskCovering.N24.Lower.B16.Profiles.Block371
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl5)KLpazq:&QUF9_!ao2s/i]fx$R9Eav-b%*rMbRfD16WX:-bCPdNK$AK&G$(w(AHD0Z9NFshEBIGJ;.nKn9ls56_=$N4OOb=EB@X0Mvv3#u&k9(I5j]U-[h3RxmJH5cmMSkS@ol0A2mXpbZFos5yid#6AEn3rr0Y8n.39z(qX(i@[(60T2KNiG2zSu#JGGN+Y,=$S1.J]LEkIEh5.o000]BbASQ42Gjr,p-jvc7pwpod]+SgJ_STl+*b+#C-+g/&^o5h!gFT;0B?msHakEd!Q+A@y$GBW25.lX1B4_jgg?n*8zgYRSBelIisN7,fEl3#Jm=e@f-1o~n:,#k0B)QTQ93uYj0n)I0jzMV#^w_I1aZbdwb_p&g5;a5z?j%rp+p62qnHXg1]DC.Ar3Ih-feqO0C"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block371

namespace DiskCovering.N24.Lower.B16.Profiles.Block372
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl77@]xaa0=]Qvg+V!ao2tKH:L^q5X+YKnQD8:Hx$l)dw(uu[hrNeHjD+5C5.MKn65qw:QiOrE~ydVFuv.z#-bC[^1LQKn61~a5t.6B9s7Q9];EOd-5zZVkPha0/abnzJ&qkT:v!1(^.rkz(fE8#R=0?2&Dj^*H8vHf@_gvCSrb!B3y+0dkbJor5F2x00VDYoESGCJPPLrfFJ=,hbXfyG(!UDst-k(1/BOY,:7MZRM89r),/sygf6%Rft(d^0C&3v#uO1qxP~_o0B?@wD~=M;fC8L/oMS91ECPT4k2s(gaL*VZkO%[D3z_nx0w4rL$qy@5XoYq^![cjhVX@r/0@Gb/14sZ7L5P[DXdnPYg90f4bPxtR!*tva00SXigaU@n6o3%#5Cc2]9w5(ztHdw?:0$*W6(L;S.qwb$$OxPh?Bkq/h*f^zUNXo5zC(z]nx[qW1FtgjVG]EIIKry]1VRPh#qWSoCFnWKdVnuTkN[ZXG:Ll6tiHg3WGeQDb?-KG9p[bxuYulK1y)t"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block372

namespace DiskCovering.N24.Lower.B16.Profiles.Block373
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl5)KLpVpbd)QUFzE-V%Fr8UicFD1T;4XoULJ1Oc=G*Z[dwf]cOvgd0ExfDK!9KmGuu/m6Brmjg0=5m!J4Dj-vr)&z%egYV!lfan0!2CfOeYXPD@EP#9f,~w-%I)F4IH9?cE*AegmP#rKS0Mtw9[T]EGTbt$s0BXRB;*v@SMG7bZ0xW.jMalryCCFExu(kxUlv_tbkY9yryv$G0+.*WL4@NE~:-yRwd@nrl8Bh(1ec(VEX;@D~;f?ami[,urM@_a_M&iJExrXBJ0FwYA089g6000flzyr)X19t!(2L/)VfEmUrO=JE?0gy,mkca@50+IlUG$0~iECP=KEPzzoJOBrz1b@j+U-rzq5CVV+-XrO7@~,*W1t0@#r~nG:h-RS@0?Pu803Rfn5YPY&A&3gVLIBVJtB8.Eu26?w,M^D86uE$h09Pn5$B=VXe8&:_8UPi51OUtc02~wKMZ5seg9w,a0$:YyI)DH)fF7aZ04vOR00uFT9zXy@JjZbB"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block373

namespace DiskCovering.N24.Lower.B16.Profiles.Block374
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$XD1vQQ2.qD!hZloG=VzsTBQ%J0KyD?G6(=[zhDD-0hDA9&GQD(M;eNG5H1i30xxaW@oxaiKn6@1xEYiiMI8VbsDQsfuq3?_51)X,2G9YL21O2/8Gz70.[8W@=BzA=0Q8(gbMP+![+^E3udPyvn2)0%5i%F~kN?Rv,#$be-(U(*$oZY_1o1tm3-,A):pTF$0A6GxPWb=9pEBZii2w$2fB;ZC$-5~TkpR#D3--ejFu.HZ;mHL&kpLHAf%CZe$Pob-0sssU3FJUOpaIAL!T:,32iRO23;Kq.0_KcP3/kp!0YQd9paOz1xPTY^V*s&%z:e+%0045$"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block374

namespace DiskCovering.N24.Lower.B16.Profiles.Block375
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2;7eo77[8$b^xJfLI71~-V%Fr-nn_gZVQZufGk[SN*@3RdjM*+,5CS[1Mk/X/m6Cjt8TD:z!Z/HH8T(YR6sfaGyrPg@vwH(bO35W)xk8t0ElP+2BG[fcJvoOqyTCt05I;*8mJ4jJ?(h:(*PJ?RbvAMp&tMnvIXz~02=EJ)B&L%Dh?/.F&@XMg6V/,4LMKLFcC(8Bs:6Vr4#&tjDr7KSIorz9y~,yr*KbU8-_420GGaC,UdBjguoIBDBKvJ1+l.RcK~Ss/oH2P6Qc+KfB+Jl1[x*:00V$%2&=7t&-x[RAPHEBAQ?BH1DXT=P1%Y700XcAK#Bp^3dK2KG(#i+h!@pP5W?N;1Rw)7ct&8$tkIYT01u1,LFB+1B=h8zpqeqk0Fj6!4Hh5)FcC]4bYKQ@3D5uqhtL4cWq/Cm4?Ti6SSQ;j.a@[C0Tcm"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block375

namespace DiskCovering.N24.Lower.B16.Profiles.Block376
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:fB@1_2;78F8Ws[;c4BrMBvMdS%i%8oC,S@%2QY(S5fB5FR-felfEQp5028AiMnM1j-MxE+0jqW58o()#iy&@R@yC*xE_#tvpxpp818A4f?aNGVw:Qii0M&sMrUQEFt,8Vm08&5(YGxmQYk],;AOl:)122G!U^[x]=Buok,vAmB5dZ,mC+K0^BrC#ZVJ;0mqW?GD$S3Pm003;1kI)9:5CXlx#DFRh0g;i16$9LQ0JbQj7-?w1KnUE$paDMsE4~JJm-fRm]ehDNU;/bd:-MSg,S!VZA@5YCK*IF]6x~0dAeS7dnN*6PfF59AkOk_g?uPtWfDgMtECJ.x8xcqVjGzL.AQJ%DF#rO@^Bv7RxCi(/3-[km0FVy!umA&nbC;SE5+DTt[Yr&*06+Ku0YCBh02&Dp00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block376

namespace DiskCovering.N24.Lower.B16.Profiles.Block377
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:h6W19j0AuLk@4Uv00g)M5()@dgB%(bFlUD(5CAt~a0vMRN*_&&28d;0#gGrc,~#:q?#Eu[)dw(u#C[xT(U3qF^Lg!;0je;weF@86y#N_C0serBMJ:(qdVn/x7t-Z~4O;_D]s5$a0jZdL8[cBRSpXWi=Byp=pa345pTtfDa8F=h)~QARAEO^T=(:d,.NyF^]QrjrA-5r,P#i!S=DLyk!~dUf-lKfHC,[u0o**bRpn!o)I4B;npeF.Zs5F6KAyWcyASpq;hzKx%M6RcU0N~(CU-tDgB:)3_002lvNPrrIK%r0o1@c3yfdBv~0s_Zu2v](&F~b3dLxzY=Lx6%5N?&3v;J;a;02L094k8F~9bv.RA@7RJ7l8N*(Ty+#6aZ)q0H6r?4%!L~zyK5R015%Z0bmVC5+G54F#(7G?MC=vT5^M%2mk;NfDB;n#NbmH6R^ipNIe[H#KC$z01u*I0K!.9fuf-?8Y&[z1B(Cv0~ZlMfD]9aIg0^AAUMc=$UG::XwVLf5uiW,EscX4&@$#MvCu;u5+DYJFal=*F=YWg79cqAM_bTLkAZA@Kym-BgybMP1Tg;O"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block377

namespace DiskCovering.N24.Lower.B16.Profiles.Block378
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:tN]wg4hjMU8yXf8Xox5rHDO;8dwvlBhxfkxQis.e](uav22qedW*:h*0D1s20g*zA1_F[Xa^k!U[~Xi,kU$HFivSbR?9Je(paU(.UJwdT9?0%Sz:8P_a5E=3ihTeXq5_Saz:xO:]r&;AJpdUX&SMN.=EQmJ9+&]fJytL.7$fij7C@$s=Bu&feLxr?0rUcb4O@1lU;QJD32*:nFZ+Uf3I4T8W,IzK]32u~001=k9E5]%a$_Dj01O53#s~lq07$t3anl+kY/8m-nF8]hPzB:S0ON%~KnMT/FoIy@Q-,k.7z6.P00IC402m-C0RR9X6C;uxm-[[]01@_c+yM;FGY~8?03bpX4d4JEB!B?eK+++Q05^]-1tS7*29N/QAXsUjuuOmqpc,,j3*#im0meuS02BZO8N~=qKwux^0U:4zQvd_34hnIi03-ZI078L~3Px_-h[)%AF=u.#0e_N&U[@x;6M&KcV;-n0umB1Y2p_*3Fbn@*CIG.z-RL4%U:rn%ArK$]FaR(BQ=_C+qlO^x0Fnq8q$VH-fHEjy3.1E2fN,*40mI"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block378

namespace DiskCovering.N24.Lower.B16.Profiles.Block379
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:#svz-#01m;+62,B2;78F8Ws[;b^!NiHc~KV[2G+85uWgd]l$.k-W7Y8?]P.$7o,3%zNk5b4,xnPU!x#?1OMy*/m6CjM81UuB94F!e8GR9SP=HeH-$kUSU[GUNC4Hh!~5V0UVsfu)xh4cU;Ru:dQX52xER0y#l0B;OUOV:*hkOAD8Jkj02+GL1wpw0VNe[gAYvK,FaRnH=c-opATTgw3J3wH6hgobSP8)dh6RHN1t:Tq.bn@cSU3WdaB&d-HUL+?78(Gi95h3KN&o;1lnms-WZ/TYOb&8=79tpS!3KoL%K,@:a?NKaD,K//fW)BDbV:sTY&c2)**J#)A%GG.0*HW-0HEML0lG1!pb)SPV!_!S95k2(AH~36n1Ce^0LVLF5uhOZgR,$Gq#ZEV02tPX3,O==0+1*G.?sgIr7-A6fXsk?GUj3/5CfTuDr5k20l+W,96%EQ1x$bd05_F9U/SJLng#;~CZK:CFaR280HrkoU.*xx0%qaH0DvBxMA#JPKtdtToq_gTCxFiZ(ac@Y39ts!C*Yaz&w)-W0IB#1Kn(!Q097u"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block379

namespace DiskCovering.N24.Lower.B16.Profiles.Block380
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:*Z~U13IYHG8Ws[[cXD(bBvN2j[2G+8?E?hXLUS.tC]aKTeDnZn8G6+yVFA(rfDNh+1ORxC*Z^!bsxk,v?8wHSfDJ9pd:^CAUAI@3pea_cpgM$H0j0pq?aNGVxD?l&7-6Gc)Pwi%zkuifKnAV_0BZrF;ks;OBj5vXF1mm-LV)xFKn.c@U(gX(kc5F.5%KVdFZTrY1pc*3nTq[xkN?R.5NH4!fM&vSh=db60U8L30J8z137[/W@&?e#7+8P+2z-R$4vG$l-OOFvAO;?qkpLL!Fd9%WIi,qFsGxwFz=[8J*hZKQrhyg!-4[NK=DZno8i/R_nvkXfVhN[Rpa3WU1b]:V05(A^u=VF,0d4Rr43Jkqz#laT00RI4z%x(+)ff.YS4IW?fB[=p2!OqW0KfonOazDkNPvw=R8.7jjiA+q1x:&JfB:WbP6bdf2X~EJVKxFJHIY~hpa:m8A0XC*SrY&Nk3luDbXNh8*M(:u4R]zA4SX[dOEB00HP8^ua)DU=05o%-eP]uA0etWQ0GW"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block380

namespace DiskCovering.N24.Lower.B16.Profiles.Block381
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:x&jKv00qzm5)KLibsQQNKvj2g5CA1o%RT+RjDi5(q5Y7qKnAN+RAdkT!VRDUKnAV4KK_qx/m6BrqJ.OyKyE+/Kzsmc1;q#CVO&SRe86.TpaV-DuLuPzpgTZC0j0pq?aNGV+zN-r7-6GY)Pwi%O=QbCKn9^R0BZrF00Yx;EyuupU+xL)3H=r6GZp$WZV;g=Hy]855Yhk[77*1ISQZmvQow9t2gV/(ULXem0NPvuKrtHF0U!l]Yd[/R=DK)ufB~QyKvDn$0i!2*0H(+Qz/p~uz$ut)%ok(_4T5apI?Y:#7%2q68%VH+n?1ECiWCuOX4Wj;0H6d2C/dpKhj6wEKmxV40NDU(6-Og)r~?PECIPhwARAdg-Ft!S0Qi6j5CVZPh(I.WF/Lbf0ZP-a3pliasDK)/2DJeL3Oob/?gtU300ww~0B8U.KqT:%$bh]v02"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block381

namespace DiskCovering.N24.Lower.B16.Profiles.Block382
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^::-nqN=C5Dz3IYHG8Ws[[W=2^7H9]~]o.0x&YX4.aqac6[/KR1G4OXc[WDmZ80iXj?16JK(,+(C~05vlYa4H_g8(IK0kbLyOa2)?^0Mg)@4JZ*v02(%+m.$CV0N%JJ.3L5N4uB0qYnaAB=Fb)F1Ev5nH:$/4286x.-:ZWUd-o6#4xkMQ,B5D~YZCYXxDJ:f0BYTMNq~y928E~t)hM5I[Z5aoi3pj9*hhZ^0Bzh8Xa;i_paARJK$f-EfEEJR5CG5/0C,DUaAmRp3Wxz#S]efP0YEij6[%kQ0+.V43cx]dAeI5R9s+@wRe&S@wO_9(tb)7%+yww5vVe$yWfYJRQh,DY0032hYyb-p3P1$[i%o3+28e3FML7Tx#d4@w3jo_pkPX0)!&#?R,~xy/KyIUn00Nr"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block382

namespace DiskCovering.N24.Lower.B16.Profiles.Block383
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:wgn2u@5_U~lm)Z^3I+lN8Ws[[cY/o-BvL;CJ$;[XL,DFhs!-jD2#5jIfDWJy02[wqMnL/fpt/Ax0jQVI8o()#.[7*#@yF3Vm.XqcZf_;@r1Su3VFBR)U/eoRe)=o/&-hBKTn+050xW.H0]8&d2H)IS0BA;R/mNO)C-$&jD4,VtKsTQhU*,VPKgdMP@7UUpN+.UO83lf^fB+4BaXA3o#dH93RNw&30$;Bj0M~=z0B]W800Te(pa20=4A/k,24VmWfY(6C1a*)B06YK#M;3),13Unj8P7l@156XpU:FEy04WH9Qb@.TV+J4yNPrXrAO%@gSU;5:16qY,fb-;Y)ks/?HB15kLIhEOAXP]M0MGy&utnP,W*[j/6adhGLqGuaO??tHAO%?#Ljc;oa17W[VKxE,U;VjY-bZ@c(1%AA0pDN)007jG2c!TgQX$boln8W;6)aE%00cl31412[-ENcDiv)9!BGbS;(S-NcdQ=-3kRXcy7z#i$xIzTfO~6~l)R0ktJp_*&O~FWjU-(uN3AP]ypa26v7[O&q3Rq3Jvw$st0HNvu(^^WL0K7f"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block383

namespace DiskCovering.N24.Lower.B16.Profiles.Block384
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:+yM&53IYHH8Ws[[W=C38BSKI[c:Ey%8~#G9[k:^zr4O8mJ%BM.HjIJ*K:PLp8UQgy!rb350HtUE,C+UYP@PKLW*=ykpfmtt0foTK[T]D=ZUsaG0^]VB3[jnHP5cIc0st]?,~$*9zqqmiU[xOT0xq/xFQGtmRiFluE35Pb,=+rX;g]K8zO@mxVm?$52Hb:Z5N.#KT&=Fe0ch2]6-KTv0)dtQ3aAE]0AMS;Fa,v#fE7:-TmZmV3h)W0jTZoAfK3]+60!+bS%.)E0?2_^fvZ5cgJ@%q!mus;hR7%Y%^r]/*aiR&1Oa.MKmafR00y84lYnIc3r2vss(=(Vz(TwL05"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block384

namespace DiskCovering.N24.Lower.B16.Profiles.Block385
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:,T;~73I+lN8Ws[[W=C38H9/5S[FtS&qx;ppCSm);Pz^61fDDQhtx^]9Hjn@r,B5D~3ljJM8@^$JAbtA)Hh:JHF:Y?^Kq(pkw?%?9D6j~.Z9*)dV&G-@fQmE#fl&c^g.wg0Bp*KkHVvQyfDDQqfHMK0KmhcbJ%q3*sYLz3(U4cxkc[YnH0SYugK@[:Yi/8W3.BH)*~W?Xvxo,=$UFfz83906m~8[QWuQPkD[*e?7O4O*xMrhgaTx,YfCjEZ1czIYh/2nS0N=X60uTT&2(f@JY#.GCuz)GRi*XPE03d*%!~@6R9?486B=iGu0GL2f0t7%P5DkC?#x(#2fHA,ZKvD%@5HbW90,ewXrUEFy%Yag%4[6@xssR/-5_w/"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block385

namespace DiskCovering.N24.Lower.B16.Profiles.Block386
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$Q)V0*LI6ZnydeN2]&Y,y$RBu+3Lpe13]1oK3Wy4T:VOPf3^6T@J?.K&Kn5fqToY~$0wDkx0aO8n0lG2:6+qmu7[E#OU;vR!SU@kRV&Ix!07NtZ0Ae34f@h,ok[MulHvkyGZT,cN1@ZnS9KsDyF8~[.sez&~5ig,Z1W_*?o8_GlV!()7f[T-wLW%*mD~JgZGZE-:elO%BxF=idoobX%Za=GAt^M]~36-n~ga9PC0lRqH1V9)7ATR_7w~m0/5.nOV9.U(,Ko^l*ECP~/0Eij[17k1,5CZ@98D.Rt01:;4"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block386

namespace DiskCovering.N24.Lower.B16.Profiles.Block387
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77[8$R8$,qLI5*WxJ:].w@y%@wMrjK02m@Hs5yiigueh1O&J6LK:zFjG5^3~VQz1jfKoI7+pHi?3KjtdCSmueWd/Y7fDA4M3(yfpklYH0d.GK0fDA_KiXAo#27v$/q^?b7fo1:)I7PA++!NSJKDA0On6E_bfB+3S,N~Tb005N"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block387

namespace DiskCovering.N24.Lower.B16.Profiles.Block388
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$R8.=rA?.~Gctrq34ju2ji;^gKRH5/g;;47C0L2*tiI]%qAo.V%aB2WC0K(v#3=8x=$RGls.$w;9tRN_^BmiRD8WLb86HEpWB!CQDA=yhiybVAG02qoL0gMSD2QY(FAAk;l)WEJng_J@9fKreF)@~Yhg__@9fQpa,y_?fGxF=iTy/s(CF&:P9qTGbD+.*WLz=5mT001"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block388

namespace DiskCovering.N24.Lower.B16.Profiles.Block389
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨964, "0RdA(1?==d77[8$L[54KG5^wF/qUh2@s39rr4ON.d4MTeVvK;F)(^8Bf&ejX%s-pSKu7;=0Ak/&RKOc#Kn5fq7X-G+0TUnt0_%YQ3F!r(q(BBPB:,VSe;~z70!yp@0Dx[)3T44PFoAf-Mt_=HL2YW3Ow3D0K=3A7y5OF^6Mz5#C,/D^00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=321 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block389

namespace DiskCovering.N24.Lower.B16.Profiles.Block390
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$MPwZsBLG80=Q(mCxtIUrQ2LmKfG72-01HA7P&g3aH-4-*L-#9F00rWppd1Ha7h@mz@yw:4dkE^Z/E#eJ%Fz_V,V#f/+!&-ahg-Ysgb[L-R?+:a+B*:IJ-.n_s$yNiZ5c:)DUtI+mvB#FLLF+9e9W6hE2MrzYLr9(fB,E8fN/mqC4dU$2!JTa006vH0eAr7fB=;kP)EQmpae]%lmIE1h/2_;OTZfl3QzzyaR6q7pf8LB00G3"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block390

namespace DiskCovering.N24.Lower.B16.Profiles.Block391
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(3Ihtq8Ws[[MN_OdBLHPI=P_YD:KiY^D1A6W,~qbTFfcw*=By@_R07aJi~s..abyR8D*&]Af%gC^78M6Dpdy6-qac74v;c(kAbi#U9];MpkUIn89];MPIKYVnlWThfP/YGUYTSo#FGpf+PjV@LYM6&[FGf-r6v%m=L%1igAvU#2Jj^D)L/qlEh@Jsl(Gaat5.^GkMnMkVaAJ_n2:$@XU-Bc4xGDg!04?2)004EC04~565kLrlupI)xu3Q8#CSquSxJU;)nqs?FYKl+*1(L8AV*orLfOVh(tN.TNM$!=l2qfh^0P_"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block391

namespace DiskCovering.N24.Lower.B16.Profiles.Block392
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$R%9F+BLG80-XeR0;teAQQ2IcH00Q,=00QxYP!.9x0=18BE&;!6VgLYQv4MiX005CH05Jd~@ZC3B0,y@r+/_oLrXk!D(UhB7Wd3MJ+!NS_n@8tIW/GMG.bFi]mjw0@78mBoA]DApNOu[p6p:rPdjva!+RKw[Ac#!Fw-^jV(b$@:0?*8CTms;9f*1g]fJOq0pa2X,fD%9pFaQiOTmujSz5oN%-)HU5BNTuENFo5ZCSU:40y,)H5iktIO(p][uq(I#puhs0E]YKlS7Ql)n1BZeP#DMn0P+A.vmh?&00N"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block392

namespace DiskCovering.N24.Lower.B16.Profiles.Block393
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$Rbw0)BLGB2=P_YDvTfwyRjN;@%pf^5=CLO(SOV_,2Ce^W19W5%1:mFL83XFDAou];.v&sb1Rnq!3&ns%7z:~PMOH8]BcVVMzyX1Pe]p03$o@zyxL/zlXsuF,i*c2rf,Srxib.l3y=D-l[pc2?f=qnD+:3Bfj:LUx$+S]lVlBZvGLiMFL(K@#f@oEY:r^v$lJsOFkI09a-GV)909,Np3V:i1Ba47YfDwY/c(4(]0b~FHlr91/f(jM@3xF641=izH0J5C0kcB2l0?^TpERrCQ1jqn,5P,fwS^I/_FQ6g,fCutG5X%F7-^d%Aq7cAS1i2yn00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block393

namespace DiskCovering.N24.Lower.B16.Profiles.Block394
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$L]%IbB:+P,@(cFU;$=gFr4QnXQ~_:w;*L#x6$dbaND6:1K:%yOQ~@~DeJlZZ06(K3i,O2LfDi50z#=VVPyhwu#gHrnpar4*z[zht7I&=yk!FO_a8F[s4z)=_W/*3Z!bOo5mjw0@HW%i_CKaktBv%.)G6/2VgA^hrb,jWsVjX433J?:t)~(2]Nwjt$f@sxub*f=31@c:Nzy.-EbN~d1E&=0K92f#T02hk?7XT1IU;W1]-J7Bi?B2;+jB9[!ft~-c1R"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block394

namespace DiskCovering.N24.Lower.B16.Profiles.Block395
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$MP;itBmhG+=Q(mA#-cOyls_p-/m5QHEC9ejdNK$D=KNvqK:An$J?(L9UqXP$2fzj5-b0L#ga:E:0Z?zp4%iV)0^D3o/v$lS15@viH3jPJ2qqITR?(R&T00YKJ-^t~)iD*p7L26YG^2g(BDg29kegbiA2TA+ggHNvvSq.Nlud:CR*8jbcu5t-!i.6^ir~d0a&2#590M0wFtvaeSOItd8r1,_m-%6o7Xk:=-1:!&v0xoS1sDJwKWq(900F:~"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block395

namespace DiskCovering.N24.Lower.B16.Profiles.Block396
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Op1k77[8$Ra6_sBLGxH=RtBHUnxD$L,z3szz0?TWDl7~LGS@8TXlpMK;lGG2!T)$OvC!9@]YEp(L$~u0738p0K8ZV4_j@b(AFBL1F%p9003ex:/3^CYc5T#1hF#]xenl/j:Ov4$#haaVjaOf8A,LOCFX:E!99s]wW;AbWPKS4lJX@y3,e?K6]/A$;lQDXL$[#GNi0#20Jyj=)Bso@E(z/:3qXLn0tl%fA&LM*lopbJAs#:~ZCDE,00Qv/1:gg4f(Dvg0_(JClmh4gM/)](EFUNV1VjKEB1)lPYyz^ZU.jg+1^I,iH.f=FC/,YPRUmMZzyc!+1O)b27$G1k1OepW"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block396

namespace DiskCovering.N24.Lower.B16.Profiles.Block397
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$R%9F+G5_OX-XeQ*ex2#Vfr0TszzXWIQisf^F8~]=000/1EP(J5fL.=^@y90ARR/JEAXNZd2mtQ?Ko/S?)qpP*2I$BikUWdP0N*M41bCHrD99$x+!&-WFI(6q5JRlFTa#[I(b$)*LLQ1k!9B/g?]QfR2zoM,A.Uo6Nw)-]$V/9#e/]NI5%NDGkk.tEL@9CeNjBpv02dp0R-ffaU-qXrfD8l#=BkQP-3^X&MPLiY0da6PCBy_Qfv@TG=c/L:Aj=P!-N@G+LI5Oy6yPCh0D%C&7zT;]0Kk9.0759%P6Po%h(HuT4#EM?:%b./kpKylE-tBUQ~)4g2~Gh4Tm/Xe0ubata0FOV!eCNi0[WKn06]AeI[9Rv0Y2a"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block397

namespace DiskCovering.N24.Lower.B16.Profiles.Block398
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$Rz=5eA?/21-XeR1z-$iQQ2Cf&fCcrc=CFmbs~8wAl&Avg0M1^p1%Q^U#Xq:R05Y!tgP1]irGOYp03IME0fk0Et?tZzUq(RwWhLMMKbjEq3G73etx_V2L(!0z]zU#_Phl)1]Mij~YLr95jI9vG;cpTb+k+I4CF?;xGZOWe-GqODdeyl$q&*#ph9n]ACfpO-0fkzoFad&qAesO!a1v0XH~.4VWCJ7uDgXm6umZ&a7z//60[$Vj5GVwofGB@n01T%IoSIULfeGLM-aNy1izt8#1q/ZIfXE:b42l4S3ZO6-1P_%v6#x[KBnRMzK@D0w1Au^:E)WJ501Ij"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block398

namespace DiskCovering.N24.Lower.B16.Profiles.Block399
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$MMWGMBmhH1aGwA)]BA#Sc(=Hrr~qEw)hK,@X7B,eAOHb~abyDlTmgW8-sD4CDh?/*mKFeDf&f?6umb]&]agbO0A7rNg#nekfD6RF-3NXKB,jjE5Rj8aO_HnyDHgR%erQRf3G78Otx_V2l4!@9PspE]1ojZZ7v]*9xXRHMirx_UCfpdLT#H,SLS[b;HsGNI#9Gz4v.2:tAgxk_1YiIL@P@/JG6^pp7Xc&+G8TX[042si5[YXK$P%G^z+4GHTQI%/Kn?~kCt#hRG&CRqfHQPBZDa,(1@yRPRq22_C;wnf"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block399

namespace DiskCovering.N24.Lower.B16.Profiles.Block400
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$RYn]dBLGuG=P_YDWM*N.D19VfkO8]Ya^j,:d-o1wRsg?lmjGl0,5CS[h%op7K:4l#J?(jH&GQ4wkAMxW0?lS95:a3V1Oh++UM-%9fJh2_:cDLU05:xat?:$EfDQ8z2;/qJJA!+WlWSDO%;WxkJ&2_5s!^/ny%[C$=*(DA[LZC8YLrEV##V=hR[8M;4&cQk.l5fB6EQZjcLfL]Cf2RUqLTD:gna.MWA(v3f*1h402l&]WC$4LfG[sP1-9%S5.:tbxDtVolvoB30O$Y&=D~C?0H@N9TL/s0mX]Ym0We1v5NTmdnv]Sy1kk1dk?y=@3K#$^V1.$,C4vA.03*&^NlOVl$Pj/449ox/1yIW"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block400

namespace DiskCovering.N24.Lower.B16.Profiles.Block401
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(3Iqzr8Ws[[RZ^=sG5_RH=QVO77aVWLt5l)/0A6aK1HfGXQB[9D1:sNx00D@y$QJ/50[dOhzyX1=s5yiefm8u-5C*&ifG#v,MbH.D3G5_p7v]-X6]/A,cNtnHlUu;@1UrKimm%wW-GqQ7deylOq_;5eOe7_g5bg/;l!vWTE=(~B3G7WWtx_NgP0?5t?CB*00yqEyu($/njDi:dD*%ilA?,p_EC662M_PpsmjP5D5ou5t6%YY2lT,nICN3ZWHVgoT5I@(RrUAkL3g7?tfO,@70DwWX3/jZ.00W&6rBx6.Ae6y[]w7EaKoAfC0Z],=AOsKv00RBw"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block401

namespace DiskCovering.N24.Lower.B16.Profiles.Block402
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$RW%$MG5^zH=RtBI[XQd;WDlxDLm&fm,FUbSlzaegb*fPQIK$ur1b@er]l$.BM&Jw;9v_:[GN9%VC9/Q@K:%(bumcT7thfd&fX/8c2I5~r2;0mIO%f6O5pD@Yl%K6rUT8.r6WE(FTBRb~kE0.!UPQdier%c&8CoXc+rmh.nkdL3BHS3Hxj$Rj3J?[Kty@@9N72_yIssye#lby.5EcXly9t.^N+zHH05QU~V89~)AV~_W%P0a%0h3w)00Lh!0#g9OG6btIFfIh60vY8XRIWIH0K%3kG:8F15Fi5r0YOCo100evfz&YA0__v1AUp?J3!#7=4V0)Runjo~1i?q1:rex;3-@ZF#X%qr7$6Q_AOl!]f-b/w2L/Fu00YF3Sg4Rf0BzG"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block402

namespace DiskCovering.N24.Lower.B16.Profiles.Block403
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77[8$Ra6[rBLGuG=RtBIkGR3lq4Z$^fClSSU.L!lpym*LF!%u4WG(@o1OS),@yFA*t?tTJH%37D2g*JG4Xw=dZvu~i03=a0ga[zH0K8ju3jmN6AJu=[d-o4]?kpWHOqZGwJA!)/6KhnY%*gsO-U(ltmjw0[78mBoA]DApNOu[p6p:rPdjva!+RKw[Ac#!Fw-^jV(b$@:LOzN^-GX0]YSl3g09,f:d-npV83Zr?$?bA00LTzA7XV,-N(+FNAS8wWA#f!F2[I1(hyl.50pKnKssLOT2dP9j6U+[E0iDVK-Ftnp=~8m@aDXllU:k=6.aGc]a:hr2U.r%?k?oJL2],?O27pM[0A=_D00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block403

namespace DiskCovering.N24.Lower.B16.Profiles.Block404
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77[8$RYV*bBLGB1=Q(mA?odjDq4T2vz!mFM00rS&kSqjH1)/=LTm)dC1:gX]Tq+J:fRGgc83X[#-ZOy^1NyK9cmTZ@eF@UBZvYpG008lYJ%q3j?JF!@%Fz!C,V#l;xG@l%7PqiX5JRlFTa#[I/.G$UAwNYY-GX0$TGcT&LVk:,#5s_kDK@AqjD%X%5%V&B1&~PjTBQ)cU-qoja0[G437[VW0T:E06=V_nBt[%*zzd)N5#ewVQ2_JY5#UV3tO0.S/uZH-Or!uVoux3DBLJ6#0dF7zmH/e]aKd3S108[u&j6q#!XRd#io?g907PIE-3TXP+W,,8QjoU]0V*IJ7y/,&aR71;0+av_@Hcr98/(QD5]HYxC_(l"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block404
