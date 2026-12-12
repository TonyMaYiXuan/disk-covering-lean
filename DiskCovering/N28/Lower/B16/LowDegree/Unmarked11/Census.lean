module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11
public import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
public import DiskCovering.N28.Lower.Energy.CompactLedger
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
meta import DiskCovering.N28.Lower.Energy.CompactLedger

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Census
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := DiskCovering.N28.Lower.Energy.Area.CompactLedger.streamArrayPayload ⟨2837, "0^8S*009/284(Q$a3LWf002dZe;voIU..Y/WMp7qWMpJy2u(ar000N=00000^3E=0KfnL~fIq-19],:J^Nry?5C]YNKtZSgfIq+g5r6:z^L@0s0095.C-%h-zyCl&fB*nL0002M&-UpHfBt_jfB?u11Ly/M00-mG04M+e0)P4V](t=cXZQvG0S2G^0008~dH=-#5AU!L5Fh][04I.F!~oyGfItsf03!we2w%Ve?a2e-1Oxy9z_x?l1O#dUfJ?iM[T@!a00/,40096PAl0_206.;rKnp+s1=r.B000C458x1Lpa1]:0S2N700IE~iU1A(01u!LAOIi$1b@fQB[6.+fQ*MQ0)GI1&.HgE5C9Md3uOSX1ONnJx&TA-/nw(m]xSeZYy1EM08gM027mwn5AmengWuo~0RVjfF#!Mo-0QG?5C8xN4B[M#A:0Q*^JVpMfB+_/00J/p01f?A]s90y0fZnFfP@$,004h_8h[,+00a00(A)q30Q~=j0RRDi1R8(.3-X_]WpP]p^M~(E1?fg302odHQU3n]KtbpLfB,+ghynlrzz_M)58yBleE=^_0ssI2e*l00AWTrdzyH8S@yQAu1ONa5)BFMe[~dI?l7ZX*001xntPlJGKtBLMCjh?IJpeHP2lv.rAP?7$2nUh=oC?:Gp5OqW,^!F,2ml3d/YV4b3LpRfKqvy#KrKTg01=B,=&IS(0H2?w1??sDzd%4h1R8)H2mlM]z/8Mxpa5V90Qvz300IC408%148At~JzW=q/&^oY8AR!b2Kp)=#5kNpd8-~~[55N#/Kp+4BJRAln5C-$s2ha#Lh!79_C/3h:K++Il0SrJS5[KUH0OSkM/nw(q1TY1+Vfq370uU@$/mZ*w5C8xJ7T^z5TE+.hAVdPle_90U@zO[%Ktbq$0KdQfAO!&cAv7@d=30VRARr(QzyOK?FW:MZ1=qtmL4qMr-s@/W.OCXu2owAN3ef-S@!R)QfM9_*K(GYx1Px#$X8.H52q0!ae_Iet1RnnY00-x.1JDQnAYc#y9*jo,fnWuZX#h9GB7g&g3-W~*2mlBG6d;=wegK150096100RLgRUhC01Q,bb-Rj(5xU+Erf&wB4BEz5_c=Ut210;0eAD^F/AOJ7m4Nwgr2v]^YngmcV5ATo/ARqt$s!zZm][&z30ssI4f#m_j1:le17mz.d1@%j&G/@-[LJ:d&0u4YG1Ox%_NJ:_$(-kq60DS.10RRC22sHpr2k-Nz-Q[PPj0;yWLI]Ba0q_wN2%,+7]]Q&@1ONg65PD@g01xlb1rQ(r5I_gCjUV9woCbmf5D6$Y#,RWo=.1R2.OCjy5Ci,FY6rv!12ED7pP(QhpbiKEEspuqBk~KtAP[UofGkK%f&pR]Ak-TdfFIu/lo3Ec5D6#~z(fFagasfj3.AJvz.=;T0@Xofz.:s*kdHrqpb%-W06+i@Yl.^$AS;pd2cbDm0],~](EtPh/?n8jK#M]y0rUb5Pyhr3Qa]H)fbNL^0$4@1B:?7J.OCvs@yhy]fLI6.1-F6Q@t*$EU/RQo)D$5A-0OeF/)oKXpc#~jwAX;JfFA$~ARzP$fFIxgNOk_~]rUn8q67c^$?)VR-0YW-EdgW&fpBX84FFINe*b@0fD4cga_rSj;Kqw#0H@N90096T76B~&0qYZhY)Ayci~tY.et,agNDCm9NC%^;i1b1PgaweJvjamwVjbf/nE@A%Q3CJ@0DS.1[Tzj^6bBekSOZvrgq#OJi4YSA&?6E.0et^200961)C&,H,=l+B0RRA:8j8gT@y@O/Art=$0019AzyLr%5H.^IATCiW)^[$A0Q~=i009Ai0$KnZ0nmc91@c3u[T+)=0ssI4%wzx,LFxhMzyJQgB:(^G.OC+z00-~F?Z*C^0AD~L0000$Xu/5tNFV;W0?u[qx~Lo8H4ttA2lwa*03ZMm1HuTv1qe_qdLb^nAMel*=E]N17%l:Fiy#Yt3Izd:K:Pt@6How.09gVk0uMj_0005:fUpDv1Hq)/1Hh]!GjKwLAk,&7U%):/3.*F$KoA,aL8ylb0KdOLiAR6]2j~PM2nY,C3W+EHkP!?F?u&w:,~V7BKtKRrV33prkslBcKsn05^MCJA1ONf~+yn:!pdi(fU*G=#[~e4[0ssI2]vZwjB2)kU6d(W,1pp@4&JZ0CZ~z6UfB+E%*aOU9Kj07p[UCy~^2)Ad3f%qy0^):t0^N@C02d(U/&mDhzy3f$fPeu%AT9@6fM=?~H9!C-0iZM%uh0M:NZ!=~1M~t7Gyn.wfF7Yh09h6Q2t5F^000Nz3t#]c2&gjv]sH-]00jO45PE]3=BiP:0KfoG6HI8v]r~m;00-m9?#j5H-UEP$l7Sd7zyM$jKo~*Q0Hgqt2D~yxpOM/?LFyn5zrX%K20(y,=PJT20st8V0Vw;dz(J_m00BR~Pp_980Ev(m0?^jv0/O5.13)7HzrY]:1Ns353.3cDT!Tnp1O5Oppb&ffPv8&@!~:uJfC3~Sn1v7v2q-K?YfH!*-6I/c0Du555EnfnkPwOh-6LyG1K/Ppu!sRj[5]11!~n.&*a$s?04MkV@5n_-xFiHYKmZ5.i4Ks#GaN*$Al3kF06,srgaE(*1RjjT6Zi+]fWQC%10w.8=DKUy1Y[,fwgd!*5Ni]Jz%UQM6OwQ*=B^)+0000Bpdi!$U%)=#2*2mx00Q~_00902pg-fv2M7h9WCF.upa3WZaRHH$@y@:c=A;1tK)(P%002LL1SWtE@yhy!3,^-J27mxy#UnGtAk-;*z#w0M9-)CU2n*-0fB*mh2(CDl^Nr]^00IL3A=c$uA-:~Q$cPXG!2n.$1X#oZ6k.#R58x1b00000eE=@^00002Knef/,~a#v5kLZ800I000000055N$b000000N;-14g/93pb)Ac0000l001BW0ux1W^NsB;00ag7ACfXcC!_+cfP@%oe_Dh_6Mz8#^IiSc=Bjb*h0p*m0Dpae0RR91ApigYp2Qju4u5_u-0QGV01yBN5/8)=FifcekO]yL.UgbUfk46l0:ThE5PAU0AOH[*0Pp^+As74r0019/Kmb4h5Lbu,J*glV]/h,00D!-0Fe3?s0E7TI,/HBhKi_X#2^!/K9)LK63-Xm0KmY&$00R"⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex (appendDigits "") keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) (appendDigits "") priceIndex w || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 2836 := by native_decide

private theorem slice0 : slice 16 11 0 route = true := by native_decide
private theorem slice1 : slice 16 11 1 route = true := by native_decide
private theorem slice2 : slice 16 11 2 route = true := by native_decide
private theorem slice3 : slice 16 11 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 16 11 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=16) (hk : A.rim.size=11)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5)
    : ∃ (rev : Bool) (S : Reading 11 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (by intro h; omega) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · exact False.elim ((DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing.advance_excludes A S hb (by decide) hQ ho hn hu.le hz hd).2
      (present_mem (appendDigits "") priceIndex pay))
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Census
