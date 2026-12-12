module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block005

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨5590, r"2;0^:q5&([1OfmC2;z!SR6^t=Wl:-N%V,+@Y2iqR3,Q65YTGvL3:OWfqa_kzTs&~$UNBxVX~^%+q(kMjfNkT@2cI?K/&%q30wDnN@=V::jKbL/BN~9^AV7jNra*$irO4ycG,L+M,J_CaV+D:829#jYS%=tNXtG]307T-95F%58%m.(40Qipx@yj/)D!FN35&]N,DFG9W!v:o-ff~ytVFaL9P=q8u!OS0!*?T1TF$JLl7:.nE!FZ4g:0t0@L.I-q0(vcjH1xP;iWx05gz8F#?bps0ZUJ:ci)pd)44z.+wS~h(rU*Fz0)-aYpdn831tpb0&-Xfq6q434q6@f^i3G@(EEb9eG5ES$0yYBH1VD?7fcV4JH80NHK:_oeT]N&43&r4w3tUH72$wXp4sQ[FA@Rmc#C^P2#SJ92K&O6[A%Zv08W@F/FhoZXz=x4p3q&MBTudy-*Ac]W4H@R,xN8Tp1VZ%ea##.l!+s#J8@,M%SeShfh.zlykI+~TLp^mb2B3v8$l;bC-uVZ32XI0~NT^4JrQlr]$++M=xDo[rE[UhFeTpDMh0~$HKV??t3JKWYU;@P+0W,&;ssL2EJRAq)F;fXu%?-:Bj]!i0H7%1L(7!O@5aU?DCOtZ1KpJdYDl^)!4H]$ulOBstAR=(Wqev2,8+MMZ34]k$NkkEl3q:(8#C^T9gk.!&ihIQTpBEJ&0pNi7c*oGPqT(Zh-DF/CdGNadk?;^MOny,wP~.?Jp%5.D7j)YJAW:0WWJDmp7zsMOv^!N?3luEiwplC_;7OD-j!A%g1rVVan_8b$Bx,c[&@L.v$R&dkXbe&fh~Q$2fG/H6AVWa5H+^Y7LLuHEP6]F3/I)zgi_m.l:M53(C/v/s*/dNXy~%s6cwd-sVXiRL5Lt1fw.7mj5)1MR8gxcsR1yLca0DSUBHAC*3SrFP73&6Jg5V5JTJr_sz=nm]fFW@B%u[xR7SM.T1ZXN1mf#1(=q[ktCiII;iXf/2,xi#gu7Hoa9?4:+kToNhlR[pACDvi0qxgd*K^-.,i/[lMM8_VB-Q[m,GexFJ3qibP0^AEu2tBmA6LEvtHWQK&E.L@2zYt41ii8PaHwbP7]Jk5HB9]T6D-RLrX@!Zp)ZBY$+q8q(=rGOM5E,TnBw0)ekU)YUCWnClF2S;]f:0OW!MtQEoH6tWl*u;u!Lec#U:[];Y$P,.)EXuXa0FvybOvWT7orM=#e)Pe23&+eWCmu#VGzcXQ#=n@dJBe,7XoyLaEYUhtR]j27UPD+Z$OmcqelhcOhj4Z2*5*OPV?CFK)^FRWtdojeLPBi1_4Iw=HeHW.PqoP1b_Qe0^^#w@@$aqO8mYC4ful!rkEjG=GO9RKOuZ6+(14++5q]5QGo4AA]BWQLnT3upjiPqeA+/kw4)+Ba9EKbYbf^yxdGxCXsnM607l~J4;NraM),Uvgp:^^2.S9GK;Io!0vYFsqdqh/bJev1kdnPT!,xtDmry7Ra~*N@rh^%I$jC(QmSWd2WE4d-LWrisa~w=nfW,7^I_qFkU@iuB9m?cSLY$Qd(eh_ZY_:R~m&rxL2oZ&W1(#G+!lH.,Sb(%3RRYkGM/%Rg3!p0ykHjL4F&9*n7MvH2Xj@&%]DqMv5(!BLyaUr9!~v-g2nmSOwLvt[qD[V89D[8:huAIP]tNLY8yH5Az!-:6k03_9]6Z*)-sE/;&M9h4s1?-#K/8fI$O.70*u5p==oC9-el5HM!jH:LzY3tLQ0owNPD;-kE%6?qkWskDqS6f~fer^-Nd!R!]9GwCkE3shN+?[eIN@)d+LFjp0P-#82x2lIEC[M$X=UsKAUi/sQ,Rt^N(W&OX~9$u9wR8DIZ-Rs@&]zzIDp[RZ:AbB5J0x#P_^VMW(7,qTjo9*AapEnh=MD+hKUDB[H#h;MQDbOH3)#YJ%lt2DTsOmF5,X-OdQ=IKw*We+XEJstr+PhVW46m/027]qVhmHizDLEt2B3M1u8@D7=!#53/Tv_wmhX5.q])z!Zd?*t^&.6=WA9v1E3Pp0~(FPvMqx^bslm7ArTF6rN-xfRtgA4?#~yiDO5oe%;pkP7^xbxl1DIGwpq?$VuFY#P)qPYzyaWo:/)+5QmzbvfOsKZ5E?$ahD:2HIWi1b3J4Nqc,uAHvq_I!XbJe4BW%^oIxb2bxY5w4FkldyB=QW0Fb?G.ay%iguWi6+R9YY[LKK4-VS9=d-9zitqoDsbk4=qY2$=1q?l9)F3BvNIJRD%G?5y_?67vDY64n?1WS0nmxqxv7$3TfVh(Ji9UTq$L1V#-a.*LdeYqIlb%WxhjNdyNT.q,TK09;j_Xa.HsmJ+;oE%9)z9v@2uP.snB$N-3evz6crZ-ORob57U#Nyy@xtp)uyR6vFU5THoZhNT6,GVD#FQ/%*YKteHU*+@F.GX9&/m?!=.3/^qiUIXM6F9gLH(MN[-rjR2mQ,4j.UQq,U;]Qc:U]Mz!MqC2HO-9D*V*Z.:0HBDv2oMYgH?s0Tf_*4S=)9T0ARsymofE,KN]9Mxc0eF=5H)$V:9%y(C^xoi(^TC^P[YM6rtGo+p:)uHP03?cLg_dgrufJKp:)[PsPtq2L[d,NC?/(.f=1@gfT$vJ7s3HRgI.df.=C?zB.xT?Bja(R1TSAr?Kb)X13Q,.B*E,mf[M)Z!!6M-%(w$di~Dr6LN!j#VIVXhFYPBruV5cLf[np20Bj=x664/)Krv7RXehV~(gO#O90)e9-yRuYz.gn,;n^0%mL=JrBCatU?);@t77tNzkT6g.mKb/-Fi,]f-(a(Hm!P5+UzkZ93KIz+#21Ve/xo?mkGR;aU-$xpF3q+ukQ%AOlO+f=W*936coZ_UW!bhMdFC02482[Ib7ll&a8Q:YUb/yb-1fsz/-c3F6G~6%EsImUD0?!A@FI7XTWAqg(w/iRftVtm20_?LnCJ?aD+CTm4Kd-fCjrG5l*$AU9rnm1Y_:R#K#+pbCO()3Tawd2We/OSu4bYT2LflCKFfAdko@tYkO&=Hz-rjkZ-Bw6GtUeC.vcIU2!?1TLUt17nCO%sx0m^ZL5Ua+z:SU201"⟩

@[no_expose] def rows : List (Ticket 335) := DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (PriceModel.Ticket.checked Headers.OldHeaders.bank))) (rows) = true := by
  change rows.all (PriceModel.Ticket.checked Headers.OldHeaders.bank) = true
  rw [← Headers.OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block005
