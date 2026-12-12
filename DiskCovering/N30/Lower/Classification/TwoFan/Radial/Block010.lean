module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block010
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid readChart)

def payload : Exact.Certificate.CompactStream.Payload := ⟨826, r"0^8S*0s#iP5)ls#MIIX#07OI+X8,@Z,/4*.wd6nk*%?YHx_irmSTMIHiB;=hXowt*6BBjf(pJ*Te&u$BMn8LbTz.&KG(dCMt84^2(^.^lxSD$+nYp#wbgsqiEZ93@j5*D,2$g2axEru/#]qL)V-S[,v58K1IN+-3WHm.wxeH&9IZ?=4[5fm6p6vj:Zs[i?8Lcy_)]Z6Hd%pq9&fY0_69a/*u8X[=54J)A-A1.89+IBrRo#8=rHS2Aly?6S?)54$g4W+Iz.0Lu,z._u-g-S(%G.V_/L=lPah7:6d:cB(2yKT=8Ft5OZ5d+W=V.1;&)(3l)~5N$S&f*)Rer@e,C^)]9q%Eu6^%sW@#*@z-Eq(:t$z[,apa1ag^yhDvBI?zw=x*y;Fztt7Mg4qix&e;!-ae?E?SoeS:X%gtV$p74lU-6xk;kBWlI.$aO0nw%L@x[E[E$f=JW296feSD+/$9Fqin[/lj3Qoh&,IBEkYWtrm8vSEXA^W/L1Ea$%UIS&r2oLpFKUX&4heInDTejW=iF&@~,G!fzO_E?TUZ3h/9y[Pa;On7Df(uWmg:ZltUbUn@tdH/Y)h5&qNvohsdO1jCsJFKQec/Zgc2ai09C6VWW+!(S^&jKaT0Zb,:e~SU^=.G3u*PsL9I^AHPlLKTPhRJ3u#o=7Ndx;[J3l0G.2]S.;*NN_vzFfV/Fo:W6;H%wm9h*16Oj(a@f]tgzRfwAF,hm_5#NYU,[2sg1tGZ;&NjB3$W51YZ&[%l$P2eswjlXd2mc]Q#/tql$5@B0^[4l3-_:?LYuj3P]!U@v+.KHGz0/?S,$d;yWJOu9533,G)+XA2d~s&#oqLd9[Qa)qcG)YNn[zot/c9qXDVykyt~[LXO~n(Id/IYQd.5s.nctqXXjYsdz(d7;c^Q&qG;+YgLem$fb9ng9l-l2xwx*K~&1M[4bzhw&l/_-2Y93EU-xhoa:~1S5zuD$cNjw:^5(F,2j?9yNPo0GRcXcr7+19!nTWIoj[8hKb[i0)j/X7]i#^YO)xGK1Egf%oKS6)//K.kRl&imPO629#]9+x??W:8E=9QO6M=iQY6Ol0nx(v1lnvTUmRNkYm2zcmISF2X4jMKXUG4wD%1E69&/fx14!H[(9GG[NNc0#X?q@L:W*rj0bnYL~:0D0p4q.zsAYciDE:k9SZOpkf8t(ExhkDj^d2=#S:Ba!!uBdcifEKI_$G23W@Krk[Yq@~qk&9x68Ht-r6&M::Gec,ouW$*,a#fib:ZEUFgiLO%c.OaMLEPI8,#c-$pwsBxR1/FDhQms$%a3HTqz~.^3OBZ:J%^*_[+.=_m&ZY%1P@z4L.a4$5&O1uyooE$P(~)B74/^!T93hVR(#$V-f/dv/pw:AgED*vT+j1Xj!5I~T!:,z)Zsxp2Im6_yW:%!]vL+%;ATewb[_-9v]W^G(SVL(jHz#lu_m$IfG0JnBh6SP(61523UBOTl(#x*Y5-mtz;b%9bT!*FNVM2U5wq/.@sXWlNIAGYIwlMFVM,f9:oik%]-V+=QSz2$Us!?W,gwOrO$z[:MwohY@Gsa:28RLl05x![6a$4fcf/Gd)q&2S3;dYS30bXYSY#e79ADTuYx4z;QjVtSnZ-=DF;^4r=xm@[JxfDEFaFp_M/SQxBbh:gh#bCtoVexTk@ScM(#U$M6eH;:;rtdEa.l,^rwlIVv$UAB%[O(w&?AJeldb3Q;LAy31)_&;VdX6m58G,jBm::U.b!a(gHoaMtlr89e189vCKjs+)#z9t4;,jW(H.BCx4Iez)K7MWW]9Cn6R$7n@.Z/H=@p#Gs)y[]G]$s,42IV7Cq*S~1khvnVT%&=o)h&W;lAkZYv/AsACQ.jUi~nVH(UQi$EYzY!vb+=Mde,+P7wL@LTbKgHHMQDN3h*gcPQm:V5yC*-Earai1=Wqsk+M+IAPSKSC#PZ0z:K*P6Xj&jLqE&?CeAwK$Mj!vujBb(SROy#I.4Fa0X@TJ]1vlM,TufUBi0YV~k,OaIqLnja;Ke0,"⟩
attribute [irreducible] payload
def cells : Array Int := payload.decode.getD #[]
attribute [irreducible] cells
def row : Chart := readChart 4 0 cells

theorem angular_valid : AngularValid row := by native_decide
theorem price_valid : PriceValid row := by native_decide

end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block010
