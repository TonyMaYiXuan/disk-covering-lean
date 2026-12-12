module

public import DiskCovering.Geometry.Circle.HarmonicCapTree
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Data.Int.Notation
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.Classification.AnnularApexEndpoints
public import DiskCovering.N29.Lower.B16.Ear.ElevenRows
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group00
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group01
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group02
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group03
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group04
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group05
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group06
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group07
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group08
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group09
import DiskCovering.N29.Lower.B16.Ear.ElevenChecks.Group10
public import DiskCovering.N29.Lower.B16.Ear.ShellClusters
public import DiskCovering.N29.Lower.B16.Ear.PhysicalPrice
meta import DiskCovering.N29.Lower.B16.Ear.ElevenRows

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
open Geometry.Wheel.WheelTriangleGeometry Geometry.Basic.VectorAngle
noncomputable section

/-- Against the same acute/obtuse chord support, unequal endpoint angles return a
quadratic amount. The squared side belongs to the same circle as the three angles. -/
theorem deficit {a b ω s R d A : ℝ} (abω : a+b+ω=Real.pi) (skew : s=(a-b)/2)
    (area : A=2*R^2*Real.sin a*Real.sin b*Real.sin ω) (chord : d=2*R*Real.sin ω)
    (sω : 0≤Real.sin ω) :
    A+d^2/2*(Real.sin s)^2 ≤ R^2*(Real.sin (2*ω)/2+Real.sin ω) := by
  have cosω : Real.cos ω= -(Real.cos a*Real.cos b-Real.sin a*Real.sin b) := by
    rw [show ω=Real.pi-(a+b) by linarith only [abω],Real.cos_pi_sub,Real.cos_add]
  have doubled : 2*s=a-b:=by linarith only [skew]
  have c:=congrArg Real.cos doubled
  rw [Real.cos_two_mul,Real.cos_sub] at c
  have tr:=Real.sin_sq_add_cos_sq s
  have eq : R^2*(Real.sin (2*ω)/2+Real.sin ω)-A=2*R^2*Real.sin ω*(Real.sin s)^2 := by
    rw [Real.sin_two_mul,cosω,area]
    linear_combination (norm := ring_nf) (R^2*Real.sin ω)*c-2*(R^2*Real.sin ω)*tr
  have gap : 0≤2*R^2*Real.sin ω*(1-Real.sin ω)*(Real.sin s)^2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg R)) sω)
      (sub_nonneg.mpr (Real.sin_le_one ω))) (sq_nonneg _)
  rw [chord];nlinarith only [eq,gap]

def apexCap (d t : ℝ) :=
  let φ:=Real.arcsin (d/2)
  max (d*(1+Real.cos φ)/2+t*φ) (d*(1-Real.cos φ)/2+t*(Real.pi-φ))

theorem skew_cap {a b ω R d A : ℝ} (abω : a+b+ω=Real.pi)
    (area : A=2*R^2*Real.sin a*Real.sin b*Real.sin ω) (chord : d=2*R*Real.sin ω)
    (dp : 0<d) (r0 : 0≤R) (r1 : R≤1) (wr : ω∈Set.Ioo 0 Real.pi) (t : ℝ) :
    A+d^2/2*(Real.sin ((a-b)/2))^2+t*ω≤apexCap d t := by
  have h := deficit abω rfl area chord (Real.sin_pos_of_pos_of_lt_pi wr.1 wr.2).le
  have bound := DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter.endpoint_cap (k := t) dp r0 r1 wr chord
  exact (add_le_add_left h (t * ω)).trans bound

end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
open ElevenChecks.Classification.SixteenSingleEar.Eleven (checkedBlock001 checkedBlock002 checkedBlock003 checkedBlock004 checkedBlock005 checkedBlock006 checkedBlock007 checkedBlock008 checkedBlock009 checkedBlock010 checkedBlock011 checkedBlock012 checkedBlock013 checkedBlock014 checkedBlock015 checkedBlock016 checkedBlock017 checkedBlock018 checkedBlock019 checkedBlock020 checkedBlock021 checkedBlock022 checkedBlock023 checkedBlock024 checkedBlock025 checkedBlock026 checkedBlock027 checkedBlock028 checkedBlock029 checkedBlock030 checkedBlock031 checkedBlock032 checkedBlock033 checkedBlock034 checkedBlock035 checkedBlock036 checkedBlock037 checkedBlock038 checkedBlock039 checkedBlock040 checkedBlock041 checkedBlock042 checkedBlock043 checkedBlock044 checkedBlock045 checkedBlock046 checkedBlock047 checkedFirst000 checkedFirst001 checkedFirst002 checkedFirst003 checkedFirst004 checkedFirst005 checkedFirst006 checkedFirst007)
private theorem rows : ∀ block : Fin 48, rowCheck block := by
  intro block
  fin_cases block
  · apply firstRows
    intro i
    fin_cases i
    · exact checkedFirst000
    · exact checkedFirst001
    · exact checkedFirst002
    · exact checkedFirst003
    · exact checkedFirst004
    · exact checkedFirst005
    · exact checkedFirst006
    · exact checkedFirst007
  · exact checkedBlock001
  · exact checkedBlock002
  · exact checkedBlock003
  · exact checkedBlock004
  · exact checkedBlock005
  · exact checkedBlock006
  · exact checkedBlock007
  · exact checkedBlock008
  · exact checkedBlock009
  · exact checkedBlock010
  · exact checkedBlock011
  · exact checkedBlock012
  · exact checkedBlock013
  · exact checkedBlock014
  · exact checkedBlock015
  · exact checkedBlock016
  · exact checkedBlock017
  · exact checkedBlock018
  · exact checkedBlock019
  · exact checkedBlock020
  · exact checkedBlock021
  · exact checkedBlock022
  · exact checkedBlock023
  · exact checkedBlock024
  · exact checkedBlock025
  · exact checkedBlock026
  · exact checkedBlock027
  · exact checkedBlock028
  · exact checkedBlock029
  · exact checkedBlock030
  · exact checkedBlock031
  · exact checkedBlock032
  · exact checkedBlock033
  · exact checkedBlock034
  · exact checkedBlock035
  · exact checkedBlock036
  · exact checkedBlock037
  · exact checkedBlock038
  · exact checkedBlock039
  · exact checkedBlock040
  · exact checkedBlock041
  · exact checkedBlock042
  · exact checkedBlock043
  · exact checkedBlock044
  · exact checkedBlock045
  · exact checkedBlock046
  · exact checkedBlock047

theorem complete : ∀ (b : Bool) (i j : Bin),test b i j=true := by
  intro b i j
  have check := rows ⟨i.val/8, by omega⟩ b ⟨i.val%8, by omega⟩ j
  have same : 8*(i.val/8)+i.val%8 = i.val := by omega
  simpa only [same, Fin.eta] using check
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve
open Exact.Interval Geometry.Circle.HarmonicCapTree
structure Price where
  s : ℚ
  d : ℚ
  x : ℚ
  u : ℚ
  deriving DecidableEq

def leaf (P : Price) (B : Bounds) :=
  let m:=midpoint B;let rad:=(B.hi-B.lo)/2
  decide (0≤P.s ∧ 0≤P.d ∧ |m|≤7 ∧ |2*m|≤7 ∧
    P.s*(Exact.Interval.RationalTrig.sinRadianBounds m).2+P.d*(Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2+P.x*m+
       (P.s+2*P.d+|P.x|)*rad≤P.u)
def run (P : Price) (B : Bounds) : ℕ→Bool
  | 0=>leaf P B
  | k+1=>leaf P B || (run P (leftHalf B) k && run P (rightHalf B) k)

noncomputable section
def curve (P : Price) (t : ℝ) := (P.s:ℝ)*Real.sin t+(P.d:ℝ)*Real.sin (2*t)+(P.x:ℝ)*t
theorem leaf_sound {P : Price} {B : Bounds} {t : ℝ} (yes : leaf P B=true) (hit : Contains B t) : curve P t≤P.u := by
  obtain ⟨sc,dc,a,b,w⟩:=of_decide_eq_true yes
  let m:=midpoint B;let r:=(B.hi-B.lo)/2
  have mid : (m:ℝ)=((B.lo:ℝ)+B.hi)/2:=by dsimp [m, Geometry.Circle.HarmonicCapTree.midpoint];push_cast;rfl
  have rad : (r:ℝ)=((B.hi:ℝ)-B.lo)/2:=by dsimp [r];push_cast;rfl
  have dev : |t-(m:ℝ)|≤(r:ℝ):=by rw [_root_.abs_le,mid,rad];constructor <;> linarith only [hit.1,hit.2]
  have doubled : |2*t-2*(m:ℝ)|≤2*(r:ℝ):=by rw [show 2*t-2*(m:ℝ)=2*(t-m) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];linarith
  have sp : 0≤(P.s:ℝ):=by exact_mod_cast sc
  have dp : 0≤(P.d:ℝ):=by exact_mod_cast dc
  have sm := (Exact.Interval.RationalTrig.sinRadian_enclosed m a).2
  have dm := (Exact.Interval.RationalTrig.sinRadian_enclosed (2*m) b).2
  push_cast at dm
  have linear₀ : (P.x:ℝ)*(t-m)≤|(P.x:ℝ)| *r := (le_abs_self _).trans
    (by rw [abs_mul];exact mul_le_mul_of_nonneg_left dev (abs_nonneg (P.x:ℝ)))
  have l := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le t m).trans dev)
  have l' := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le (2*t) (2*m)).trans doubled)
  have lu := mul_le_mul_of_nonneg_left (show Real.sin t≤((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+r by linarith only [sm,l]) sp
  have du := mul_le_mul_of_nonneg_left (show Real.sin (2*t)≤((Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2:ℝ)+2*r by linarith only [dm,l']) dp
  have cash : (P.s:ℝ)*((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+(P.d:ℝ)*((Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2:ℝ)+
      (P.x:ℝ)*(m:ℝ)+((P.s:ℝ)+2*P.d+|(P.x:ℝ)|)*(r:ℝ)≤P.u:=by exact_mod_cast w
  dsimp only [curve];nlinarith only [cash,lu,du,linear₀]

theorem sound {P : Price} {B : Bounds} {t : ℝ} (k : ℕ) (yes : run P B k=true) (hit : Contains B t) : curve P t≤P.u := by
  induction k generalizing B with
  | zero=>exact leaf_sound yes hit
  | succ _ ih=>
    rcases Bool.or_eq_true_iff.mp yes with x|both
    · exact leaf_sound x hit
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
    exact (midpoint_cases hit).elim (fun a=>ih l a) (fun a=>ih r a)

def piUp : ℚ:=3141593/1000000
def table : Fin 4→Price:=![
  ⟨1,1/2,5/8,20342/10000⟩,
  ⟨1,1/2,-5/8,26811/10000-5/8*piUp⟩,
  ⟨2,1,5/8-16/25,25825/10000⟩,
  ⟨2,0,-(5/8+16/25),25825/10000-5/8*piUp⟩]
def domain (k : Fin 4) : Bounds:=⟨0,if k.val<2 then piUp else piUp/2⟩
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
def rawMinimum : ℤ := -6056732675
def ordinatesPayload : DiskCovering.Exact.Certificate.CompactStream.Payload :=
  ⟨2064, "3jtF=0)h~bv4qzF9smOQ9v&VZ02dw_a$o/e1-0/.+eknNVE(A],DtFWewhkABhS4bQdRDdP,UY;KSnR4EZ~CDo#bq(Qxs&BE6v9WmmvcMOgS?orgn9g([vk+Db7zx?zDBjDtY3?.vxC+2A~7AQBY#()~I1,S/2~hiYhPPlocJbKkAXOh;Po1?.t&eWern8TnDMm=o;1q!,#5#f]0Z~41L.CDaaL7.+^:x8i#RJp!H?_+8~%!anrMEyFs*7UdG^duk@GuSV3d=tV6T&),wHXYa!s7HI)$GO3aEq#b,hFqO/;$D@TkwNv%S6J65lEUTa:qgVnOUR9f2s;JaIiVA]8cI*VKMupO/uHhotUD8uWIP+#=RzMX33Ca&dkHKTI6s=~0AT?ACrvLTVz+Pdtk;k69WcW*~ZyW&K(UIctPuL]$,SBY0q:&8~_RpaGjD)K+7oq0VbAH1qO.)LYy?33P-d0Py+yrj29UQ2WCuO?Uj*OksotIOggHResUO7liwwRx!j!o1Xd6JBS!(yuYB:erVvgX@wG%r)efX.G5(#~paKD-~T!:C0XT2Rp9$Q,#,eXT9sVMTAw@p/sLej0oj*A#jemeMSdeG-Eo!l*fBl$B]/X-z[l9a9%A6x5ll,TdfO1t,3ld*3M!dYhRGe)vM2E[qSJ0;P%Q^I)E-oH$Wdk@MjV!H@#WaX6O:d?)wCBLaGU!,jxPs5UPY64qrl&3iF^oV(,xL]jaEw)7TVJO38]ZZ!3ixET1ZmP?M/]MNA:2F$Rm$pRIgpQ(]sSD^K!.mYU72OT2;ZrWJ-d(.TwV:7byk?w$Y[dT!XpeK[_SzMWc@$4;ap6]o$y6-t:xg/z;/zI6(M4(f.eoLxn%,ZrC=-xSSvVUnprfv]A#O[2+FX5-la44rD9Fa&*3:$Nhep2(^IW0hg5yRREnVy(RDv$/(pTLw?yt[!=tS5gCVtINCz)%Nyks]@bCHHGfyO2qNCtz&JJ!m/)2M@ExI53Iz47FKWSdaFKz:9wM5kGj&nD!pnNR^2(YP!C$)67j8syoXlIK8NdTKpHi.:E5c^RX^-DSwm]LLgSBIEDYAJn-=ds&,a$//?[5SbsNfRy3W_3U4__YuF+kcS8rQsE4sgTb:75_8t;~A,FQqm61+y^EnYF3pRXRp5;7Jx*/xz=akb=AT59se=x?&)ShBpb$?l+hjQ+1E9(z_kRsU.qJZiP$UiMn;3akxy=j]Zk;Lp&RaCt@qwA#-C*qOTP:rt!qbs/,wx/AkGT:c,Pu4;&VS1Q4StB/RFwZ!enD&XsG.![1vnzv=_]arppU9O&4WmirC,^MCbY*o=%K+5R8Rz,9jidwnoP*GgoDd;@a8~#=,IT0(83MAFX!IP=v0t=wVlx@OCPd=[(DkXcamR[Kq%i#wr/1H1Wb5VH8xxXR:T.cb=u6xG-S3vV+E1~4,Rnevx3h6H!RdmEY:biIyn@WgX6^Sf/3^CgA#w)CsZ.W?OcPi@/Z2fiwRQ^gZ:MLE7]5r19gL~I#LmO+g-$$[34yh]bm5-4/(wm~Y;APU8crpsEyyA3M,qNEh=1C2LcjuZayZ[!4UIjuDuLW3t*MuGqE5fl$HQ_lCO7QnE.#:)by1Y/eRbDJ:6R#LQc2^t?9qY#P1NGy#LVEG?iq&_rRR+9:8kJs05FD:1$&_ZV^2wP6kN#EUPoEm]soZ?eRvhNME5mhOmLqeo%P$+(.(G~t?37zmd1zW]XZAP-vFf#XTyk/_Gs44Onj_/O%[:J~/A,Sa?HKJ,d8q$7sQ*X=(/i2kXv@k.G(-y_nckVN%*_@@/0;No?A@0?d4%0+yuLEkUR/KxuPp(WSC#n&:&ltGRpmGY%JQe#t$A24F1)W7eO@3dKd&s#n%9.R2wTfMmR%cwH*5p.2(G,a-B#JA?;I)/SCH3~p3,Z^RD;CkvFm!_Us)w[v_LxrU0F3-Fq$2%nQ/2$&0&3O/MbxPbHOuex&Y[?T=c@@u8_vzS4~z*YpDU/b/9]:O6x4nWp%tG9/h-S8(o27=vg,;5!Ynn;rXDqA642uLYnPf#C:+p9jd![7O7psY@P877h@j+]Cg^AFjLjtuvhBu.l_]R@-/pB^3K4SfcGD+!5p(!-OrHv=SZi5cw-.TygHrLULj[2uM-.KSBjvPE5*=5HRB@L8u6-&.#?;g4!n6&rCvX/Rj(mQAy.)3)~m;~8#UysDmwCJm=RobQnI^D107ycLVvF+$Ie%kc*ZNr#DulwW#fwSS9k^[0&96=l7_D^#c]ReVQU)lza-&6a0b[BbxIIyW&vJlBQdWu=v@&NXxeMcCbHG$jF4*c!]MEIU+t#6F7$@9mdqEg%On[r.!(9a=_9jlc~1d)ys8cDURDb:uPe8wSC$.c8@O;A03bjdURnZX;.].+UmG^Ft$0-/RZTLyDc5sel%(UY$[3=:.mLM7=:]ZXc@g74yp0K+UPD(duOI-J*N,$vYsWIn72]PNYVn9+#dxxC*1S,p7hWSxDX$LqP[8FBz!3;EzyPQW:&w8FedHe2ko+:4$ebrv.XtOknE:8::8~Sf-#ZOKNc+hbuOyTu*OFR-E6GdFRphli4)R-F=;wsVc]Lzvyqtc0,cDb#PWrw9C-4q&lpct$qyyRay1b#Ux870Fl$;+cO5Td]r(Ml;Q;BB;a10mT3i6;ZWqDM%6TGULysR$,,d4OSR/h3&Z&(,Jjh%U2gd=DKAH1,H5S2hMs]-GW0Pie(;.].+vWqMWS?]Rg0%8f;Ar]@RXj)hX82_=B31ClfPzi(p3WUG@)0uoAX[M2:yGjAxH9uZwQF?a2m/3p:S=Y5nEY;e2mTM,j1hobCc?5wjyo.gKUPcVcuOlpvH.6(,a#-X5=/C8G8JyRVl7wr;lwcj;vUTL8IBN1+m9/:-U#[5GFWFvBxbd$i[%l,C5NvzNUQn?lZz$B+Bm)3$CcLF5+TK%mh,d_;xfOX&0kyoTc~vynysKc%URJC+;.,yxD@#[.m9_WF%J^w:h&P_+@$C0]dwF7I&7hbAHa+E*G5[XA(6q1u3CND_%QK%u.;0~o)~Gc,03,%LGp4]YnbRxHp=Dto,[AO[SS!pi1C8a*03.^Y,dU[cS$N(N2PX-MD[3Jfh_[ST0%0BHH&x^*P)@o?R[RzX0w6L2K/A:X0Tu!DaUcdj0jNv[Kn6f$0dznWxj+$.G9F@9?B4mmU~eq)1X2;qdoVOPJ;_H-aS$beIs+g90uY&ini(X3%wi@j./fmV6s81;ZGyX;3r1!D41gIxH/+%wKrI2dYg7$g0-EG/L210Vp);GH#R-H0azQ+S&TGvHSe5270tWK%nCuHv0cs#7%mEM;Tp(hAC%n,n9i%=2?8g.30?9lvFm@cUWx+M;Oc=dgA^oIHM4b=-j[=1;ywYuXbbyh(d/JqBg,yU)cmb(S6+jL?R0WiP4ur=ZNdQtn5CWtEuQZ3bSD7t~Ys:U94dtg?K_Kc-)WLCp0wFR20T&UV2wVvjRR9=KFXA=/)Fyxet4(46,P3jDa]:DDyN&&MUd]5nFY9$)m?Xc^%si~u5!e))G5]2S5tsv?a7=4v:hnqN;Rk%.@PoCvi]4s)EC]NB01U[;0ttXZ3%~[c81tI^uPs)I*Ou$nYs-2M73JGpTJrVJRe658PQ1ZoMP6aI39m6-EVr5LCP3.,Av6Z[pc0S;mBR/I!XlM.T)l;89RYLRh^CiZ2a5pnNtg+$p*#XtAS$35ytHafURyQJuPz&lSC:$j:&wV,Rps.lD)Rz8O;iYx2E4-uKVD+79.MRlKi8QqU=OeHR5j*oK1%aGsx5h/1ed(iQA[ukR0P)$7/+LSiGYeg5/LYIWmQ4^FadL3m,E=L%h^qHW8gx20nUTUo(37_&B0z-CTg!OvZGg*/[HKa]EAiOf.b!n!Xk_%Vd9:/F:wiAnD~jW%$!@T/3S@3?ETL3d7p5~ywSV-,f7=wB!,~A10*vBihu=;W&tSx(hvqfNnU5My00,kFxQv$,z&=VZ*_GDV7~J9mwZ/%%eddyxZprL*hnkO.?%QRa]/n^z%XBV:&t%,9p$?G.,4Y!05"⟩
def ordinates : Array ℤ := ordinatesPayload.decode.getD #[]
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

theorem exclude (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (q13 : Q.card=13) (eleven : P.size=11)
    (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (R : Compressed D hb i) : False := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have high:=capacity A M cap hn q13 eleven one R T pos
  have path:=DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.path_of level statePrice threshold floors delta (fun _ _=>rfl)
  have bill := (Rat.cast_lt (K:=ℝ)).2 budget
  push_cast at bill
  have low:=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Matrix.floor_with cell threshold statePrice (13*(13/10:ℝ)+11*(unit:ℝ)) cover complete path
    bill M coarse cap one R T pos
  exact low.not_ge high
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open scoped BigOperators
abbrev Channel := Option (Fin 4×Fin 3)
def roof (W : Finset (Fin 3)) (u : Finset (Fin 3)×Fin 3) : ℚ:=
  let k:=(W∩u.1).card
  if k=0 then 13/10+(u.2.val:ℚ)*(667/1000) else if k=1 then
    (if u.2.val=0 then 20342/10000 else 25825/10000)
  else if k=2 then 26811/10000 else 13/10+5/8*(3141593/1000000)

def coefficient (W : Finset (Fin 3)) : Channel→ℚ
  | none=>roof W (Finset.univ,0)-∑ j : Fin 3,roof W ({j,j+1},0)
  | some (k,j)=>if k=0 then roof W (∅,j) else if k=1 then roof W ({j},0)
    else if k=2 then roof W ({j},1)-roof W ({j},0) else roof W ({j,j+1},0)

def amount (tri : Bool) (p s w : Fin 3→ℕ) : Channel→ℕ
  | none=>(if tri then 1 else 0)
  | some (k,j)=>if k=0 then p j else if k=1 then s j else if k=2 then w j
    else if j=2 then 2*(if tri then 1 else 0) else 2

def rowPrice (tri : Bool) (p s w : Fin 3→ℕ) (W : Finset (Fin 3)) : ℚ:=
  (∑ ch,(amount tri p s w ch:ℚ)*coefficient W ch)-(5/4)*(3141592/1000000)*W.card

structure Row where
  closed : Bool
  a : ℕ
  b : ℕ
  c : ℕ
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  deriving DecidableEq,Repr

def Row.p (r : Row) : Fin 3→ℕ:=![r.a,r.b,r.c]
def Row.n (r : Row) : Fin 3→ℕ:=![r.n0,r.n1,r.n2]
def Row.w (r : Row) : Fin 3→ℕ:=![r.w0,r.w1,r.w2]

def coreGood (tri : Bool) (s0 s1 s2 : ℕ) := let t:=(if tri then 1 else 0)
  decide (s0≤s2 ∧ (tri=true → s0≤s1 ∧ s1≤s2) ∧ 4+t≤s0+(2+2*t) ∧ s0+(2+2*t)≤8+t ∧
    4+t≤s1+4 ∧ s1+4≤8+t ∧ 4+t≤s2+(2+2*t) ∧ s2+(2+2*t)≤8+t)

def rows (tri : Bool) : List Row :=
  (List.range 15).flatMap fun a=>(List.range 11).flatMap fun b=>(List.range 6).flatMap fun c=>
  (List.range 9).flatMap fun s0=>(List.range 9).flatMap fun s1=>
    let s2:=10-a-b-c-s0-s1
    let sides:=10-b-2*c
    if a+b+c+s0+s1+s2=10 ∧ b+2*c≤10 ∧ coreGood tri s0 s1 s2=true then
      (List.range (s0+1)).flatMap fun w0=>(List.range (s1+1)).flatMap fun w1=>
        let w2:=sides-w0-w1
        if w0+w1+w2=sides ∧ w2≤s2 then [⟨tri,a,b,c,s0,s1,s2,w0,w1,w2⟩] else []
    else []

end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
def remainder : List Row := [
  ⟨false,0,0,0,4,1,5,4,1,5⟩,
  ⟨false,0,0,0,4,2,4,4,2,4⟩,
  ⟨false,0,0,1,3,2,4,2,2,4⟩,
  ⟨false,0,0,1,4,1,4,3,1,4⟩,
  ⟨false,0,0,1,4,1,4,4,0,4⟩,
  ⟨false,0,0,1,4,1,4,4,1,3⟩,
  ⟨true,0,0,0,2,3,5,2,3,5⟩,
  ⟨true,0,0,0,2,4,4,2,4,4⟩,
  ⟨true,0,0,0,3,3,4,3,3,4⟩,
  ⟨true,0,0,1,2,3,4,1,3,4⟩,
  ⟨true,0,0,1,2,3,4,2,2,4⟩,
  ⟨true,0,0,1,2,3,4,2,3,3⟩,
  ⟨true,0,0,1,3,3,3,2,3,3⟩,
  ⟨true,0,0,1,3,3,3,3,2,3⟩,
  ⟨true,0,0,1,3,3,3,3,3,2⟩,
  ⟨true,0,0,2,2,3,3,0,3,3⟩,
  ⟨true,0,0,2,2,3,3,1,2,3⟩,
  ⟨true,0,0,2,2,3,3,1,3,2⟩,
  ⟨true,0,0,2,2,3,3,2,1,3⟩,
  ⟨true,0,0,2,2,3,3,2,2,2⟩,
  ⟨true,0,0,2,2,3,3,2,3,1⟩,
  ⟨true,0,1,0,2,3,4,2,3,4⟩,
  ⟨true,0,1,0,3,3,3,3,3,3⟩]
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
