module

public import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.Atlas
meta import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.Atlas
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Balanced.NetworkBank.B18Actual.NineBalanced
open DiskCovering.N30.Lower.B18.K9.Shell.Balanced.B18Actual.NineBalanced (atlas parse)

def wCode1 : Exact.Certificate.CompactStream.Payload := ⟨157, r"0^8S*009A/1@cBHLkbB80CO=k!vI$X!g[yzYN4-3P(m(WD=IyS/YwP_Z@0HfnQxE9H/P.V)0z;$DGNt7;sOzg5Gj6o5uYeeKqQfUI(3s7LZtam[mM-#N^iexm0M%HT(*sH0)Ek:o=aQL8_?1(Zf#tjMfp^cgLvJKSiscwBEP/Eq^AqiN!E*LKB[[@ebE--0R1d/Tk+6bryyx/]oT:306*q"⟩
def tCode1 : Exact.Certificate.CompactStream.Payload := ⟨479, r"00C1&0RRKv3JC=TWK$Ch1OQ/XE9U;-]nRJvLHZu~Q#YPSqjTp%j&[GS/gxZP[T~A@Dre]?eF=pT/x)vaNBQ.^MRZ4+5D:91hevc@=Bkb1og=[#LcJ~0ritl,O;2QF!*BHW:Mo!PzfuwvUZxNZxgXU5db6s801o7VR^p4OU+Vxbon$qOAOUmMVn71!;f$sydDlZ+V0H05!Y~TI&^mCM*&U1_@Ge[ic5nbaoup4@E4=G3kG4BlLUzKWkGDH$i;_-@kGUxOV@Ex_;A].Leb6QI,Pzq.#J%C&,b6q[,a,:M;cR+ao%P/x]v.2kL;$erco%:L0]AzAQ6OIkHcy6l9g*Y]z9r%w-uE$+Cagd=JX?&K?~hJoel$sh,Z()wK)ylaLZlP6mIdrWN#sHkowMZLK2QZP=_vpdP=TUlFrUk(GM.iqKQ]AEI[fA*0Za4GfCcm63(tVQ]S(i.u@%Qd[Y]j;0l!EBfL_=g(f*z30z$py*VKvi,:Z6]udD!2NQGUH*9N^]C8$r^68iCgp*;;K:@[B%g8h&y1-[YFzRXGhB[;^l;L:t];TP?RAv/EE0EpT"⟩
attribute [irreducible] wCode1 tCode1
def graph1 : Planar.Phases.B18Actual.PhaseTree.Network :=
  ⟨DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.sourceFor 2 3 (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 1 0) (fun _=>2), (Exact.Certificate.CompactStream.parse wCode1 (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat)).getD [], Planar.Phases.B18Actual.PhaseTree.decodeTreeCS tCode1⟩
theorem paid1 : Planar.Phases.B18Actual.PhaseTree.paid atlas.val graph1 = true := by unfold graph1 wCode1 tCode1; native_decide
theorem rows1 : graph1.rows = DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.sourceFor 2 3 (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 1 0) (fun _=>2) := by unfold graph1; rfl

def wCode2 : Exact.Certificate.CompactStream.Payload := ⟨157, r"00C1&0]]V;2L/TMG)4&s1ORg)bmah7O/-Gw(UeEOw9QzgMJCvkms:*-)9p=+yec-_kzP@jQ3/5&oueZIA8M~?udY77h0$t%Zv+cpWB=.:0bZRrEI4vRA?#&OV=3c#9w+avU;ao/jSU(#Ph8yGmF8pw--z.gvQyS@]M;&-yA;v.zuyfF*7qP0.EKs)$*@P!2_+BP55jvnpGxkaM*V~XAPV,k03V"⟩
def tCode2 : Exact.Certificate.CompactStream.Payload := ⟨479, r"00C1&0RRKv3kn7VWKt6h1ORg+M(+SOI[zZyr;[om@gA=s,cEk*xzYRE]/eT:2ly5KS7yNho3nmk3ivmlkk]egFnn0_,e#Zgd*e+%z+aJk3-e6(Zonu2ePjSwZ~!ZT/HD]-]!f7ya(qAo?Y5JrV~u[/3l[XbsDKCXzLoS~3vn-g)U&%Fgt???Ui#P7z$wDN53@xUwFz@?e&zP:vH(kgRv&u%^9%qhemq?_GiAh(cvSomQT[Zf[078!.,a9I2nai$8-O53?Zf7yvwx!V?ZhrQ]cwJ$;Z0Fd3RnHt=dZEfj32[N=8to1?_nV38h_y1KfV2+YXbjx[z;WXz$!sV?M8vc)qmy:,)XQeFZzfmxI%rv[w#hl[,OpazwALoK^bgH5CDJt[;c/2fD%D26Yf9_0vH1(f#4K[VNi?M0zDZs@y#wKz&XB,5;~-;m.ld%0_UJnb-JZ7-]l]XeBGOX5I%4oNLSgo$pS@M0&T(spius_76ngv@bvs9x&81p75,2@z]!DvY]1b11h6.=]iO,l-uV3=9l,g41Ox)V]6,V6L[wuGOM)]52;zmx5Kg!jtP,F13Ct4@6cG8YAf0fmQ6j,fgdnWJ0Ax!A7Z8He5S;+X"⟩
attribute [irreducible] wCode2 tCode2
def graph2 : Planar.Phases.B18Actual.PhaseTree.Network :=
  ⟨DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.sourceFor 2 3 (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 2 0) (fun _=>2), (Exact.Certificate.CompactStream.parse wCode2 (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat)).getD [], Planar.Phases.B18Actual.PhaseTree.decodeTreeCS tCode2⟩
theorem paid2 : Planar.Phases.B18Actual.PhaseTree.paid atlas.val graph2 = true := by unfold graph2 wCode2 tCode2; native_decide
theorem rows2 : graph2.rows = DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.sourceFor 2 3 (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 2 0) (fun _=>2) := by unfold graph2; rfl

def wCode3 : Exact.Certificate.CompactStream.Payload := ⟨157, r"00C1&0ssM:2L/TMLx:3o0^0X(bmah6yOa;sR;Tj!suAz/.$6W&FPBC~sN9y3Y)WKVkyuWC)9+~tp+W-r0Im^[7ytAk;LpE2kFPlrJYeJkWC#Mk]Q0M3+(04WP8rQV5#$0dnz)33vjY.af&p&wlSHB3Sf~r)d~Qm/1(KC$]sc.HD,;h]L-+srEOZ$%krNvfKM)IWzAKi1UA+hbAPVMf03V"⟩
def tCode3 : Exact.Certificate.CompactStream.Payload := ⟨317, r"00C1&0RRHM3JC=Tbz&0;0^0V0E6,pyes:S)=Lwiw1jsO)GN^xlgGvnOX!GFK@HIA_cz_fgoCY8TYqNhpH/mk/gNw6x2YI@UgQy@ppMc%wYh~VMYxdB0Y/FQ30C3q2S@68:Iu9TKgFZul5[jFQl-r$;q,V1o2-$Ogw37f=q/=#TM0wc@cLIP5xDcM+ppgKp1B2KH695IE9@n]u0GqoILG[?7APew+!gx/58W1GS-D9ZJQQYA.lp)ZCgj$aX?TIVp2/RpFk$WTuKRhJR0PH0_Tp:9[(+QA5uq?/nfDI6ye*plP+&~9Fp0Jxh1MpJ,cmV!0!gK%!z^4YvLj,gu33vehG70JcPeOzPXb.KvK^4eNJqf~$oeEI_0C1?73bBOcp8:+PuMh-#3p6ZH0&-,A01"⟩
attribute [irreducible] wCode3 tCode3
def graph3 : Planar.Phases.B18Actual.PhaseTree.Network :=
  ⟨DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.sourceFor 2 3 (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 3 0) (fun _=>2), (Exact.Certificate.CompactStream.parse wCode3 (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat)).getD [], Planar.Phases.B18Actual.PhaseTree.decodeTreeCS tCode3⟩
theorem paid3 : Planar.Phases.B18Actual.PhaseTree.paid atlas.val graph3 = true := by unfold graph3 wCode3 tCode3; native_decide
theorem rows3 : graph3.rows = DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.sourceFor 2 3 (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 3 0) (fun _=>2) := by unfold graph3; rfl

end DiskCovering.N30.Lower.B18.K9.Shell.Balanced.NetworkBank.B18Actual.NineBalanced
