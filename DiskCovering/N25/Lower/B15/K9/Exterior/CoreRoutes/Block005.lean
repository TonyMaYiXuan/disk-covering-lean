module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block005
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Family checkFamiliesPayload decodeFamilies decodeFamilies_sound)

private def payload : Exact.Certificate.CompactStream.Payload := ⟨8265, r"00C1&0RTYB1q1?EL]$g_G5_Ila1Q[f5COZDT%%s~=w@kRy)Qe-FMHbcS3bW!*:1_/U!nl?+ji@8ktC!2nhd3a@&4)7D&$[b0w4uTA[fr~A65#*0RBC&0Ej;eQa-/Q!.nSK,l7lJfPN6a]KOBg-1C2t1V5,/DUiHfoJ_T!8u)uT5(HR8MjQZ#flU,Z+WZl$M5qwwet2J52*RL%q(VlB3*rFwc5b(Oi45OQgtS-B4kq&]d/vj3NdXRzz(WxPLx;i&hGG36hA0S,WiV)f4bXr*w(Q%Y2~S?7h@+QEPDcYVd.*:?2#HIOo/]-Ei4cdJhzMd_c!3uBgfw9QZF_P20RTjady;R-[2GR:Jv?a9fd(.p%=7a,BcX[p3-0AT@3ZF*#qtoq]yv.HpAPs_4iN&Rpb$j@K=.:6YUkR(d=INxM1%?GKo8I[egOnXW4i+cumjOV:D0h&!Y^k31:lIj-S:G%LKnaXFP2K:QJl.R,3~?xK#LgzHGmNULP?(xka372a6LId(nthh#0X4DTcpQQM1#%N4aIV)#6A[LkPoQm1K^)I5.y3,u=_mvK!T7!wy+QcEyePQK)sL-2X,$g0pQl[O4Ki+p:J5xEE[ESo#5hH#s[rm0pN%]#i_n.06++Y04N8S2$y~VwRuFS#=Ap%3=H#0OwB^ga#cuC-2NpaHk8#ya1aHGKo&IHi)Pw=7Z5((PzQqs3uRKzePb~f5uqMIl,_hgkY$1Z5CxtbR3lX*s,aQI0a_-=R5rW:m(U,EAB0Hy5gY4_ldHfz5g~x7HK)J;LWr:.LWK$.]H7O%LtV/PVo4twA[F,au3p0V[:4YS/7R_XJ[MlP41.G4TNz,aL-+[rfrt.7g+l[5NE)yYK7_A5u)+F3v&2e@h+x71T8LD#0pOTE5emcBe,uO,P!BEu;)w4!5JZR&=W]g~GjM.[:HMh2Kp+VLBv:ae0zLqMmU[a,:s$f/&/2Fe0!IsLf%V7-jv%23BTA,QhzKA6TaG_7phKD@!1U#k2@O,LgaKg!%W*a#IDrmGz(WxN79c=BQH,!bVgR$lG5SV61OY@H#@[U-4hzs9%r)1tZq6;dC.nwpVO-/#cmxQD2m(O/2@F?Ud]w^8T:$.%0sxuuLLhx^V$X-uxP)p^1QC.n$PiKRFsgzMB[^+6PCa1EDvm#c5II6U2p~ft2m&C3#s]aseh7#@1^SPOh(E+)6pg/r!DGp?1JS;(-0LiWGX)DHeY1+HXQm7AF6Z8Os]r?+2f=1L1VHlSD~o@1d%!&tz+WmB;n@yy.uG@PIbL8F1QBpKSU]RYl;CwtK*G8!A7[ovKs@GJJr$69zxn9Ux9E4ll*8c4i,GMhn/8XX56bI)D*!$dFnp)T=ytUo4/]i%!]ijA6_t-w9tnfhGk85.d4#kidljvlP!BEuGPVKitOMbKd4.hPA5rg#%0Pbzr0AxaP.%kHe5nwbh2Z~IMS@t-VlbA/Ghw9A3IES0Xt%?Z0UAsZb$~zs$U:eJdDB4(@.)(xe8_kF*]j!KA]7uGHNXd/fF6j3D:HjN/t1?+AbmA25JX2hBN(fI%S]A8jp?%IMX,YZf)EC!L/Y/DF-cqIH^Rbk,Wyp]=K7)8NRVp)xdH%B2mwGmRRh!Tw3rmqd*eOUp;pS~ga(=~Agp&,0T6@U1EbsoApG,15jgpdN-JSgGKgPOU;2(y0wM;3kYL?ce^Q1@*a!k3fFuWJkRM$DhhPX8*a#!?vosoo-_(]*q,^w-]t?k5=DB#1dmNYgh(4[/63q_l,WM/uSumUzefqnrhyCm)#re);Lxyk]fWdv;R4K?@M[CG2lq6rz9SL$V(DyF=LG=^=4PXaCLJsw;=thc3&^i343oT=;qJ5exhT_.iK9O&)0L~:K/r6n^QD(ARv.VqP3oF&sJ(mC-.Dh)P4.[ddUl3u0)j^^:Vj*u37Uo+U0EhuZf#L81?G,Ecs0ag9t5~U^ySHrH50coFA8.;T7/U&v"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block005
