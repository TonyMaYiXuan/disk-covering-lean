module

public import DiskCovering.N29.Lower.B17.Fan.SharpPort
meta import DiskCovering.N29.Lower.B17.Fan.SharpPort
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
section
/-! The whole scalar chord profile uses the same two continuous apex
endpoints as the original capacity. Adjacent phase strips may hit the
same squared-chord slot; every such incidence must be paid. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter

def normBand (i : Fin 2048) : Band := ⟨(i.val:ℚ)/4096,((i.val:ℚ)+1)/4096⟩
def sqSlot (z : ℚ) : Nat := min 8192 (⌊2048*z⌋:Int).toNat
noncomputable def physSlot (z : ℝ) : Nat := min 8192 (⌊2048*z⌋:Int).toNat
def slots (z : Params) := List.range' (sqSlot (4*z.sLow^2)) (sqSlot (4*z.sHigh^2)+1-sqSlot (4*z.sLow^2))
def numerator (a : Band) := ⌈(unit:ℚ)*faceCap (support a) a⌉

theorem monotone_slot : Monotone physSlot := by
  intro x y t
  apply min_le_min_left
  apply Int.toNat_le_toNat
  exact Int.floor_mono (by linarith only [t])

theorem slot_cast (q : ℚ) : physSlot (q:ℝ)=sqSlot q := by
  unfold physSlot sqSlot
  congr 2
  norm_cast

def faceCapAt (K : ℚ) (z : Params) (a : Band) := max
  (z.sHigh*(1+z.cHigh)+K*piBounds.hi*a.hi)
  (z.sHigh*(1-z.cLow)+K*piBounds.hi*(1-a.lo))
def numeratorAt (K : ℚ) (a : Band) := ⌈(unit:ℚ)*faceCapAt K (support a) a⌉

theorem transferAt (K : ℚ) (hK : 0≤K) {v R b : ℝ} (vp : 0<v) (radius : R∈Set.Icc (0:ℝ) 1)
    (br : b∈Set.Ioo (0:ℝ) Real.pi) (side : v=2*R*Real.sin b) :
    ∃ i : Fin 2048, let a := normBand i; let z := support a
      physSlot (v^2)∈slots z ∧
      (unit:ℝ)*(R^2*(Real.sin (2*b)/2+Real.sin b)+(K:ℝ)*b)≤(numeratorAt K a:ℝ) := by
  let x := Real.arcsin (v/2)
  have half : v/2≤1 := by nlinarith only [side,mul_le_mul_of_nonneg_left (Real.sin_le_one b) radius.1,radius.2]
  have sinX : Real.sin x=v/2 := Real.sin_arcsin (by linarith only [vp]) half
  have x0 : 0≤x := by dsimp [x];simpa using Real.arcsin_le_arcsin (show 0≤v/2 by linarith)
  have xp := Real.arcsin_le_pi_div_two (v/2)
  let g (k : Nat) := (k:ℝ)/4096*Real.pi
  obtain ⟨i,lo,hi⟩ := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.bin g x (n:=2047) (by simpa [g] using x0) (by dsimp [g];norm_num;linarith only [xp])
  refine ⟨i,?_⟩
  let a := normBand i
  let z := support a
  have r : ∀ k : Fin 2048, 0≤(normBand k).lo ∧ (normBand k).lo≤(normBand k).hi ∧ (normBand k).hi≤1/2 := by native_decide
  have limits : 0≤a.lo ∧ a.lo≤a.hi ∧ a.hi≤1/2 := r i
  obtain ⟨a0,ao,atop⟩ := limits
  have l : Real.pi*(a.lo:ℝ)≤x := by simpa [g,a,normBand,mul_comm] using lo
  have h : x≤Real.pi*(a.hi:ℝ) := by simpa [g,a,normBand,mul_comm,Nat.cast_add] using hi
  have l0 := mul_nonneg Real.pi_pos.le (show (0:ℝ)≤a.lo by exact_mod_cast a0)
  have high : (a.hi:ℝ)≤1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 atop
  have cap := mul_le_mul_of_nonneg_left high Real.pi_pos.le
  have hp : Real.pi*(a.hi:ℝ)≤Real.pi/2 := by linarith only [cap]
  obtain ⟨ss,cs⟩ := sample_sound (t:=a.lo) ⟨a0,ao.trans atop⟩
  obtain ⟨st,ct⟩ := sample_sound (t:=a.hi) ⟨a0.trans ao,atop⟩
  have top : (z.sLow:ℝ)≤Real.sin x ∧ Real.sin x≤(z.sHigh:ℝ) := ⟨ss.1.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [l0,Real.pi_pos]) xp l),
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [x0,Real.pi_pos]) hp h).trans st.2⟩
  have cos : (z.cLow:ℝ)≤Real.cos x ∧ Real.cos x≤(z.cHigh:ℝ) := ⟨ct.1.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi x0 (by linarith only [hp,Real.pi_pos]) h),
    (Real.cos_le_cos_of_nonneg_of_le_pi l0 (by linarith only [xp,Real.pi_pos]) l).trans cs.2⟩
  have low : 0≤(z.sLow:ℝ) := by change 0≤((max 0 _ : ℚ):ℝ);exact_mod_cast le_max_left (0:ℚ) _
  have sn0 : 0≤Real.sin x := low.trans top.1
  have low2 := (sq_le_sq₀ low sn0).mpr top.1
  have hi2 := (sq_le_sq₀ sn0 (sn0.trans top.2)).mpr top.2
  have p₀ := monotone_slot (show ((4*z.sLow^2:ℚ):ℝ)≤v^2 by push_cast;rw [sinX] at low2;nlinarith only [low2])
  have p₁ := monotone_slot (show v^2≤((4*z.sHigh^2:ℚ):ℝ) by push_cast;rw [sinX] at hi2;nlinarith only [hi2])
  rw [slot_cast] at p₀ p₁
  constructor
  · change physSlot (v^2)∈List.range' (sqSlot (4*z.sLow^2)) (sqSlot (4*z.sHigh^2)+1-sqSlot (4*z.sLow^2))
    rw [List.mem_range'_1]
    omega
  · have bound := endpoint_cap (k:=(K:ℝ)) vp radius.1 radius.2 br side
    have e0 : 0≤(K:ℝ) := by exact_mod_cast hK
    have h0 := mul_le_mul_of_nonneg_right pi_contains.2 (show (0:ℝ)≤a.hi by exact_mod_cast a0.trans ao)
    have u : (a.lo:ℝ)≤1/2 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 (ao.trans atop)
    have l1 := mul_le_mul_of_nonneg_right pi_contains.2 (show (0:ℝ)≤1-a.lo by linarith only [u])
    have acute := mul_le_mul top.2 (add_le_add_left cos.2 1) (by linarith only [Real.neg_one_le_cos x]) (sn0.trans top.2)
    have obtuse := mul_le_mul top.2 (sub_le_sub_left cos.1 1) (sub_nonneg.mpr (Real.cos_le_one x)) (sn0.trans top.2)
    rw [sinX] at acute obtuse
    have money : R^2*(Real.sin (2*b)/2+Real.sin b)+(K:ℝ)*b≤(faceCapAt K z a:ℝ) := by
      apply bound.trans
      change max (v*(1+Real.cos x)/2+(K:ℝ)*x) (v*(1-Real.cos x)/2+(K:ℝ)*(Real.pi-x))≤_
      dsimp [faceCapAt];push_cast;apply max_le_max
      · nlinarith only [acute,mul_le_mul_of_nonneg_left (h.trans h0) e0,sinX]
      · have ll : Real.pi-x≤(piBounds.hi:ℝ)*(1-(a.lo:ℝ)) := by nlinarith only [l,l1]
        nlinarith only [obtuse,mul_le_mul_of_nonneg_left ll e0,sinX]
    exact (mul_le_mul_of_nonneg_left money (by norm_num [unit])).trans
      (show (unit:ℝ)*(faceCapAt K z a:ℝ)≤(numeratorAt K a:ℝ) by exact_mod_cast Int.le_ceil ((unit:ℚ)*faceCapAt K z a))

theorem transfer {v R b : ℝ} (vp : 0<v) (radius : R∈Set.Icc (0:ℝ) 1)
    (br : b∈Set.Ioo (0:ℝ) Real.pi) (side : v=2*R*Real.sin b) :
    ∃ i : Fin 2048, let a := normBand i; let z := support a
      physSlot (v^2)∈slots z ∧
      (unit:ℝ)*(R^2*(Real.sin (2*b)/2+Real.sin b)+(eta:ℝ)*b)≤(numerator a:ℝ) := transferAt eta (by norm_num [eta]) vp radius br side

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord
open DiskCovering.Exact.Certificate
def pricesPayload : CompactStream.Payload := ⟨1171, String.intercalate "" [
    "0^8S*009Y-6c7vu04N^B00000ECB!jYuVn?k2Dzse9xPK@M2)9Uc1z]tW[YSXygIO1GIhsCPJ7*+!cbXXZ#Og09v=Jz64QR*jNLgM([:H34tgYAyw:.!axi(",
    "1=RyYUjqP;AT9tfHNX=I5,38Tz#jvkfe0U/7yxz(H3FbTMO:jkM@:ibJcE!p)G0xLfL.:?d%!t2Di-c&pcV?&0_xAvC-[AwI8*=06(#Bb7XULZj^%[CFvtZ!",
    "0bt^-xd2ph9$YFr02D6(3jqul#09~Ikm3S;Rc~+rP62eB?eh6zLi[m02jhGR,~ge(0XV3p1rV45A@j-^pb[g20niVFQw,.=FajcRfQSh(4p2%05r-4+zzai/",
    "gaWSF5Mp2uh!^lwAXEY%2LK[gPBVZP06B;-0uT*?1A!O?TpPf!KsErt5DLFw6$k(*Knnywfmm$.0f6[dPr!f.05~8O2!I^C2n1jdXaoW.09XP6GAciTA^U~0",
    "02C1b1mJE40t27~zW=O!03d):Ap/A*2oeAc-%EiH10Vnf$f;!.$b1B710XgB2#5F?U.U]IYybv?4RP?Md.)RX05%VBiGUCT1W)h-BBC~6fshP;3qa5oI0c^+",
    "U:F~OY=iYu6oy4xur&j~!0-78B^uyX0W!cYin[x[hCm-TD1%?6fO&y]07OavvVb&YD-X6TfRzjY0]~10lK_uG)X4x;D(PeZ7yvLbjtl[9Kt/^D05K#3$N*[Q",
    "3_jU=0f-032muHfKm,9~Qy:FksU;sCWCw7,/r9A&0QeXI1cZ1A7zc(pQ6X2m2JpZNGzy;Zpcnzb%y10;tTdnmkQpNaVAu;S10Zw-2oaz.U-z=K#sy5Q5dvT/",
    "m.xfRz,SaeF=QQEgV;^b06Yl@0w5=c3W4xX1QY-(061cR7!;SmH3=):pd.#s0RT.]lK?-$b7BCT0J0/12!MJSAO[@1P)q@K0BMK,NL4zLm;i,.f:09x1i:f;",
    "NCAM9l@Ubf0+7I^HURiYKo9[11SkxG0z]ApAykV9kdOl52*5,E8~_hiAO;akw15T71Oh?;fCAxwfJhM@1VA(h36dZag-wbRLO/wBAwd8FbP#~305AwZ*Z;:r",
    "0*MNzKmi1RfiM9BKmeE?Hb;+;6&j/f2mtmGeFOmeU@SzY0I(kcM*skjx,KgJ0q76[1OW61JOdzl5gq_MRfdiMA@GuF*boD:K.o+u1E6#V8~_1WD2S:x2Pi_a",
    "6a$bT-17YwByb17Qi;bQhz$@2=I(#Z1Arn10Rg_ga01BSq9UPG8o:Y+NDW^+U=8W]k)Q.wTd2Sn04GF60H8C14FG?V3I:2wfDj[.h:EAtV_w9Q05XDLfWR36",
    "MgSlTFrxrs0Dln[1c1K;FaiK!=VWqi08ESkA_S;Dpb7xq0J-c)0]~nE76C9WLR.lv0f0nR69UK_%msmDpjZWg0a7diSgP$5P(TD/0-nVf3V~P:,~~Xa[X~hA",
    "1VIr~BnlvikRlEc3xERx2Z*2uBBQiWpr8h#3BZUKDg=wEKmY/OrN96Y8?Xmv03^]ofM61V1b^o=Ef&B$inP%H1V9W3Y/Iy~-1PjffN%(aq5u#;2=w=Xz?(-/",
    "0:DEAwgBKEpojn%DvvDy5dfkVehGm5VAKM=0AL?khyj;itUy#s0+1F12;Iz9&-WpV-v55Ft8EMdL-;6%z#s#NgFp,c1AuS~XaU4H=c~e^25?WBEDX:rFbe?o",
    "g?&virt~lkpao%K0FV,(44?y)69IrcfC,Sm#06Pp7D6B@h%!L1z(=ta7C.BdzEFS/fD8qSf&fMWF=WF]U^4[a05n2;5EVa[N(g^I-KKqy08kSGSO7q/gF*nH",
    "016f/2:_EO!UF(A-1B]J0PzR[KvY?,@!a=&g8T?q0]_b,U-rY(JqQ312Y67Z5&=[0=CXIyz&H#71^qls0apoFKv)Hl0dPPE4FIqzFbfLc?bi6F8,YToSOmcU",
    "fFu@H0H7iZ1q$E=g-Hf-K^nOZ1OXr#JQjdJfF3JA%D=dE7KjR)ATol$0Z:?1Rsb*qJSzZr6:?]e2!Ou^u:wF5fLH+l0DuAkD*!lFY!oUR0JaJN0ze7~Rsf)[",
    "xc~uCRr*u[6aWN3tP25HzyJw;0D[Oo00Kc&5KySy2hcbL3k66P@yvNXLZ_6YRT)qMPzjKsa3_/81uzy04T@Kppa-kB-X.f#2-i@0I3B/wAQB2dihv0fOl3e6",
    "U=?nRK#&l=K0s(FEGhsfz!nt%g$k3-Zv%im=K1pN0C*:WDgX;A1(g5]fN/?H0:C&0P642uXr_.s0N7Ii6e]Z_XbJ$(!OjK%0U(+K[T:zlic$b*0e~n~2mrto",
    "$OHml-+O%00C7wJc&UW/SSSPl1gI7P2ZB%!kOoC4iAV.[1dyRqEDL~ekQfOtk8lhG356gCLZq?g-IIeb5+GOu5(xk#KnWCpWgrO(4nl/Qpa%g!z(?y&D8M8U",
    "J05?C3cpGKg1]FAX#t/MI3obCfE,bPlmJdBB;/XBfD#1&0YHfYq5wceP*DJ&DhWLR3IH^~3.Urh0m/h[00Be+Pyhg-XgpN=04Np!1OgNYgaQEw=jwCMsdS(M",
    "C-%u:5D)+-0tgHQ2ZaCvKm):nppjA8003AI5C]Mu000C4g#ZJOp)!C1kRCxIpg.pB2f#273/[lO-2MeGLPcF996]hZXdb^TfHV(46TmtrvPr,tKyQSKfnaxn",
    "9srO$Bu=ZHfF:t?2?CV4:I4AQpmqX)08l#tP5[K#eJ23;0hkgh1cA&6as$BT=i+nC0l4Y[BvhtOgc1V[0musj0D$BLI08a&#GC-k1-^LK6b9fRxD5k%MA!y@",
    "2cl:Pkx*$ka7YT?2EZf=2LoUp&-yCEGGGbB6u_~]KpJ3xpezkQ6F:$A35lQ+MOP%ifgmRW8UT.p5DfreKnNy)$$$hCNd$@e0Azvy0Pr$@On[V9UM2uM6*!Xs",
    "1b~MLV*.d#pfLeJ0MM8KCICDp]1Pfhfqn=90^3ATFaUsHc$fe^R60xm5&@gCcnbpPK)eQl0,]@2lmpQ$P)Muf0=xG,2m-?^xBvlgVpsqKR-efjNCohbkSGfv",
    "0:Bgn1qomZPz6M/!6K=X6[+s[FbcpxKnMk3i9j6*Po$t904f0m0H7*C3V;7G8YMs&KrIr0go:6)QG!4t=F--[0C*GtB:,qj8IpiBfIJBm0zjSwlK:!3Ad~:[",
    "01!$55,JBJFbM!+z;cPr0l,WGk?tc*wnzbR0H[EY2m(^Plm,DPf/B_Z0l@2#NU3y4cpw1y0U!(n1c4w5NCHHVIUoTd0WgtOEC[TDFcbt_2=nDT2LeC^BB!!I",
    "KtKTj2w+$U7z7^N02~qkq.^BN076AckRX8o07wu(5&$F!5E1^i3Wv!6f&e_O9^1r.Fb]y:00:9[k?lrG;+6tEz-?@I0N?@Uj]qQ#s7C,$D$?qX2m#0tas&Y6",
    "fI0#I0YMx9A?=O]XdqRx0kjeW1%PY;Gy;!?!59OAsyvJX5C([qs1O0D0MHHr1B7S;7z05VP/QlP22el=90MRIU.Lt=gkT2*q%trFkPE.q-8+Xb0?mFa3K4)F",
    "U.C,k!UaNP7C^5?I12!.z#JmL5kM#+xyXPt09FJFfPgCk3V[qmd@=3wfIcFC2o*1gDFT3;peX@X0MHZxA?:QLuOa_X0G0;U1OS/^CIbLW(1,wl00=c!AXNfH",
    "91-RJfQ$(N13*Lu5CI_2M2G?B1SmkM6ao++Kmq]:L@h,s0wN#-fl&z%&[1ZM0Pqw80s#OVKmiDVaS#B64dDWyPy:KKz$62p5a1F48,ySU1zjW]0RRla27sUq",
    "2m;S+z!(s~$Uq(tE(8j$AQu8afDj9TLjZU_3L$@L6,1DL1OQbC3ju&CAPWHi0FZ;M5CF(Rk[OAh044+g1Arz32m!znkU^0BRHi_z5&(P.KnVbZKp+Ny0Ko@W",
    "gaIK4ut2Dc0N5k_1psIg7zBhE0tf~KS9t&jAOgUFP!s?L0ALyb0EjRF01W~FV1lM[0)T)5BmqE3AOZlO2p^gxRpbB+00#mEz.:jRAV2?C3Lt.y00j@0gbJca",
    "1A-&YumJ$zfM5XtAOJ8x7:EE?00RgW0:A+R0RdnFn1BE.05Bi[1_Z%u]s#g6f&K#l0m1$OfC2D+7C,.n1JoQ-0t4s@[~ZXe0sI0%1AzPkIIHwL*bE0i2iOP)",
    "28ZYc@y.GqnD@/D4)8Hn5DySIzz7e3gYX0o1Viuw--IqwKyVtMA7B@A5)YsRz!(pp.KP;zGeN~oP(1)(fEYahA3zK~5(mHrim1cDfq,!Vc!0ohaC[t=04N?,",
    "kAOBGx(5]+K,~j;0KoSEd-s8k2tEK1Dgz$;0s&kO+5&-t0qg()0D$%Z9s#&KL/05g156GB0^TT6?aF#;!1MuNs=!,17zF=0pa2GdgU^y90fW#1cmToZAaPPC",
    "4p0~g1P)*nkOB[dLEs4or_5wiU:Ja6U;3R44.G-:5C;z&z!Ham!No_.FTlVb5Ig[N04O]F4*(P%gTufIfL#HK0Dx^QcYpwIKs$f]fOrmo2NivexB~!jK,:X.",
    "08n/TI]:IV(H#J!0LBg~0fDju+5y4XK.og40HAgO3]^omxC]cc16&3I0)wmpbN~SCG-](00(dy81O+%4r~(I21E:K51%c25aZ.SG5D)_V4Imf^0uGP@&.O[X",
    "aNq+06X0U0Fcbh@fCw4=2S5l81qVO[#X=7CfWQp@IlurW7&*WIKr9=.!+.spN[Z//z,0h]fFNan9Dq/AU/9F46/#kB1Ard~.N&~rFmeE30BCXm8~[*q6b34p",
    "fr.kG06~lb-s7DW-5Y#gRBjvq4gf;P5C-MvLBs)r0,)dlZ~~y.7&xg+1@%rQ2L_KKfC7gIp_+,0P_pz+I0wKn=DvB&4e$aB00V#tzyJZj-KHEM4&ZPd3:&~0",
    "-06ug2H*=0ULl^sKpcR=fIu!lH$VU[7!AMxz$?y9g9=)kI01lgP-LM~04O&A8,OG;NR5CJ0MiB)0f4mu+W/s-m~8+s0CXDw1_eD;%mx6+0cHXK007zmYykjl",
    "mNo$_0]9qI0s@DUU-zVQL9haY0HD^b7?*xp*cbxP1!xQc2L[YP&.261xX/ec3h,f93.^&)um%lahOh$$3BynWVy1A/fN%-x6+kEo0vezMKnw.-qd*n^Cc%YQ",
    "AQM2qKsYqO8h^@+1Pwq4ijqS:0DvR[QUHKbIB5WI09+aXjQ_nUg$5Nhz(NCn03gu,XaJCCWHbQCDlr,W0^0-qKmvh4VW0rP05H%18UPS9+!#~@0PGF]0fRgP",
    "%mTrjz]~;+tK4J*2m!Dd-0OfR25.lb00TGxU.QE55Mft10]_P%1@?*1Fa,u+Lofn?su7R[Fa/-=Ko_CB8DJb46%3#XfDZ#8!G%^03BceJI3&PufIJxh41gXC",
    "lEy$LfD!;UfB-DVWPku.U=[ze03Zy21]F@+9^HhBfR6zH03c)lG5[/V6Bz&~0A36#0Rb2Si~xa*z]UZA0nji23]:VAPz(S@0w=Fk0^AHt!~uZB:^g/l0B](p",
    "0t7e/AO!](Ll6Ll1c1N*VNy6;z&HVr2w)rl4F(Vf01kryF=O$(0N[S$5D-J:Ko_Sx3;K*;3j+WIg+*b2K-QtuAOLUx92fvN01gZQMgSEIegO)K06zeLfB-]B",
    "FMvQ@01N.N6=P@*0s!p/djWv.5MKa50EjOD7XYL$:I5p$fb-@a0Ks^zya0iENG.@DRiYLF3Ili)=Bst7fp[G^06=F^TmaC#P!OtQ1E:fG2Lq=G/m&++V7LRq",
    "Rj614C/7s6kOU4u1-7Xk1@Iy/a0mk6z(S+(4d5?v2o3,!zyucng5U)OQ6XRgpe/z#fDkso7QiqqCKkXLfHMm~feN[rHGsftU?W2YfG_GC3jkaeHidw0fTIN!",
    "0KjPhS?(g*uv!3c09Y*m1S(w%oCE/w0L_sd0Rd(JEC2vn8Y_;,0yGp/0RfN%WB[K5A!GnS0+6r)5U9K;5EKRg0^*QT1cJZ.umV9~n6LpL3/knv3.dxg00s*H",
    "1%Lz#06^~?qM#74U]DUg3!o;$6bj%JU:XHrBA@0HEr5kz02aVNKp,nX6=WY^GX+3Cin&670RS)pRsaB4AS(bsfDjdcihv*$ssa?H0964100342DgXeha1]XH",
    "Dz?#%0^1%^QUL&@z?DO%03fOX6af%aj0jau0+0v,0f9&dr~tyG&]P4SsMJ&d2m#nAI0OQC0+.E[0Ro?0Pym5Ya3NG!36LNO3.SU!kO&1Z0YD4@uCYK4FcM%w",
    "fEWoN6rdaw6$(HKKo.gl!9[19BS4=A04V=4KmZhg3P1n~qeTD*z(xTI0H7lPQGfs/ToeER04=pu1r,*BL-(N^Aff.301#0CC-(7VF$w?v0RjXn1Azntpa8&v",
    "kWc^207xhR5L9L-@yz-if@wo00:XR%Py/B+3=88~1E:(F2m[nfcmx61fj9vI1z^V=Ay%lEfDi[^3BU*g3..ylFa[wRFpvs;8]mSi5Dnl!zzh;B1mFe.0)*fL",
    "g-644KtLLR4M0E*JSKoRz%~hhLO:e;V_c5-02zS506.KDCV*fjKobA_6-p(O0svkDF9E.[FiZg802n3!695bov-,.009pb70Rb!kmH+[R-3NS6RPGW13IebY",
    "Q~;240Vo0j0f3YPNCE(qm/LP[0Z0e_0^8JBC-?11ppXMWQpiXJ7zvO-Fa!c]1ds]^0fe9pkO0C?z(S.32:;(C7!p7jfD8#B0zei7Ork&wKoG!%fM5tfBtRGl",
    "8VLXlKn(.df(nL04_gF;P)C3u0B9qC5&#S&1%!YGfI9*e0RTG!M*x5ws3QPS0Mrox1S-bZI06800UQ7T0O1;_A?:oX+7JP@0f,P)0RY4b7y^+=z:EQb0bq-(",
    "5UQ+1s0-yE0I&[K0^ZzGhzG$C/s*MD1fW4x3-]40Kn=6y1W*qI34$O4LaNY!AW#F~0strk3.!V_AO,^LA^L^,2mpme00aO)zyKlu2tYg[KLh^i3ZFs%0Du^,",
    "Lx2DWKp_ttfM6kjgaB^56ap1L02TrO000XCApihFzz@g]D$fuA0]^Wb1@6K$-Rpf20C0o/5CK3SOb_F@03,;k00ImHfC2#oaDW2.skA=;2mlxm5DWkaga[!y",
    "1Hk^SKmp)=P$5w003Z+m1PBla015-EfdB]ups-[eFdu+o00.wz2mk~S0R#X700o2q07XKgKL8*-2tPm&z$71l1Hdo[yTQOX0CE9_fB.~_9]:P8WFG)PfHDt&",
    "0TpnA;E!%60DJ(z002G!4*&okj_HKV0nP#]0fFWL?Z^kBa6ACO0Jt6j3]@eV&-kQA0q6n)0D$xXcmN:ubQ_T=2LK4F1P2fd,~tDTK/1?C0U&q+5mBgk-0O)C",
    "2XF)q3I_ik=Bo3_5O4rM6=X%:03Cn-U-qxl2VejP6oa4%MNS~#KwvY#Ish-.AP#?yfDi]j!+.CQWq?vSU~+&!fN(hg4gfGYJ@i7N6&]0t0DzSPa]z$mpg90Q",
    "0EjsN2LQwzhyp4t0gM9y0D-B.H~/7Wh#UbBRH@?R00RI7zyJe)LBIe30U&S!8~~6wm:8%-2Ji#_00VdcxC8-X0N4frSNJdo7z-2Fpa/@417Hjd2Z68-&.nuO",
    "-3BNh8sGpG7!6.$U.wU=fuIKiS)jlZ02e?T01!3+4S)z6J[F$wfIkL+0E([[RRDlg5H)_x07x2u27qJ=Ifj5T0HgsG007beX#fDzfEoaR06+_=1_dKho&W%L",
    "z^H_I0pMl.GyrgD9t-3D0$c/D0Rm(M%maa#-A8:718?@[2&/3xNCX6s22cV90fQ(5U-_]2*f0ga2^y821Pq[EAOZ$Z10V;l1A&kSVx*8=pfCeq41gFB00uw+",
    "fB*v?A%GA8A-3jaFfhO%fG]xt1??fs7Xtt-ii.&jfB,:&FaSVcFc.(_08^(Ng8&[^[2rOVfWH8M0Ki[W7XaWd5EuaPDhCVz0^4p*cmM$Kpk4q00Z/Xg3IV7V",
    ",~;6D0[LF.00DRaxB^g+uq*:$t5g&M1P2fh-06WAfp7,[0l:HeC.5TPun^[H2G9=&2n%2UU/9M%fUpk%sF1J+01Ut)AOIF%3qTMH76QNopbG(DfJIecEI.Gl",
    "AQk[s01yiR1%Mz6rNKZDfLnnIfIuyP6=Wl1a0,B60C)ue0Tq9RtpEU90IdLk0Dx8i3ILE5V+8/n0IUKk0D)EkQ~?M$FjfJe0k9MR2vpVzqyhqfflvVg0YIn%",
    "Q~-n.j3=yh0!Rp^1@D;NNCyQd0H6i^1AtHm5mC4(AOHkV1rP[d4FwPcpbmn7P*4QG51:M#2owMS00asE0)PSq1%iM9MM7YpKtK.G6TlD-BniL:Kr#ft!az9!",
    "9Ds@vU[@x)0B_x#34nMfcm#lO6;/jJ0Dv@CO#r__uqFUt0PrRN1OUtlx&$ia0Wbjo0DzbQCICQ8XeIz4RWcF)1OT7_Q~:~_K$HN210YBO5CM/R7znDw1c(Fy",
    "2LeC@kOP8907wJ;RQMnQ00Hn3a0m$S0x%2&0)jveKmkD=phBq71Hdo[2nhffKm,JU0U!bbU*P_&AO,+MKoBDU5r7aQG6X-.0678x0E(PJMF0Q@03v@=06,A]",
    "1OQ^aFoFPLfEfZ60Dy,8AppQb=DKpt02mPf0xF9L5CZ=VK!gDR0H8tv5CKpiQV0O300-zB00IO61OS2vpg-gY0MH,,2&iNb2m_Ba0ssaC1AzbsKmx%4I3NIk",
    "51.iH3.vNC=D2m-fbb6i0f7Jy!ho/V9]:-=3/e/9-0y!c0N=q=9bjM?Kma@24*&oj1P;$Uz#0R.K)=]l0CtKtfIvF]4uBvXcn*M2fP4o40Tp9[.?TZAKso;[",
    "03aOz2LO,[R^fz]0RhY;.N$!;05_0a0Dv3-1?@;~1Bg)[0RhAU.N^/-KyUzn0MHx)/%Qo]18=We0^B=OXa#[S0B]DtR7e-A01D6%U.eIh0k8xE2:]RnU.[m=",
    "8Ul=w01W?DKmZLO0iX~A6ac?o#R/eG89*R1I1GR/KpYIf0e~(B55T_6fIwpk7/R!#Xbb:Q05k:wfq+N[jR6%Fz]UW806-PT3-,Y*NCp6qC@M%MzyJY&K*9h3",
    "0U$5]3-:WAA@f3R0s[z%xB~%nz[O&10?nQ$2mk-W1+b(10s[0sumu5VKv)KV1b^or5m#ss=CXI)0:BIk1p#0RPy&FkFi-6V5EUYdpco2(0,zKM8Ua8QKn(z(",
    "D#aFHFcm,[fH(;(1wbeY69GUJ3MoK.DS$vzP!xb50B8yT1pqV!R)GLW06+m1005u:6ab(oC.*]j02BoPGAJVj0GI#)0YI7o5&:W)*a!izQ0fE$C-^ddfRq6N",
    "0:G325CT9Xj0giD1O#_Y7zP43fQSbH0sxQ)5CH&4fDuxN1W*V83.4ksfCd2&fItfXhLAu7U-q&!2%rcN76Kp;fExh,pg-^PARz;;KoAgs2tWu3Bmw]^fD!/!",
    "Kne)J03ZMW000mG2mk-G5&]4u6$pU.2mpi,-s5@ZpYZ/b^4-b-]QoETurewX0oWJ-1%YZ59s^HW=eTptRrrPhFavO8+!zD60oWJ-0RZd]oC5.m=W[ow26$iu",
    "90NEo$PNLRgxC)RQ,e4LkO8AHAYcg50_wg_3W.Ofzy(aeV.M@786l7oco@kh06qpFnSdV;N6f$v044=Sfq*ju89]&.4kkccfG0Bm42qMPX9hq]kTZiIfyfzw",
    "W&k7?Ff#yPfJHME20+jZGy=/L2$_&90O*+kGAi[U3?D,DfYJ-B13+j7ngF3RD9iv+0Ze37G6JM9Tp9wn!dL^X0OKqH$f^LaSYQIU0-n@v9^2GvPz3/]V.,g1",
    "1-LS0U.%-CurLL12~ZdU35ie~LZ!w~Lm(KY3jojzBn5zIU-+_rnLq&.8b(E4AT0v[0MIPMC4gWH2r^GBiliAp20%89ErVcN/q&:.fJjRKGJqsyE*TY4K$i=F",
    "1E5O/DFe@YY^8+?Dz-;+7yx!-jtl[D07eD;1A!s~k?reBjAT;*0EA[$4*;t*L.fM3-~)dVsqv5lU-#+Tm_CT;fgl+K0mP6CAOPk@!I4yR31GkiU.9yWP&x#l",
    "jF1HaszyKrfCeKXfY1]G1i)wsA[)OEfE?M*424z.CW9ag*b@mpz,$SCGC&q2rm]dQ0C9]8g8+7n4*_pFI7fi+fLvpM7!@@Ya^]6IfN~6g0YEth#]e*njAH-8",
    "0oE[o4S;zyItRdXP&x+S0CA20U]yHA-4lNg0Pq+A1ORvpI0OPbxr@sH2Vsb+FaywJ=E8H-1b7Sp1qL@*fmDV#p=0v-2hhY15drWra0rO,CNK.47sCRs$P3^+",
    "-M4[+5#TBY92npj1zrqbLjWp.3W0zX&-:x;Kq3Wzn1DSoR_2ci04s(7fxs1mMF8LmU@_7%6-v;*3-/2^ECzsCU/].w05FRI#Q:Pab_%Z0fpRec2SB(O76ZU6",
    "af$%pRk*^fFarQ!z!(95z[Pg$0?%$Mhy!yJAi%4+0_x-a7y*bdz#IU-1~38uPy,kM$Out?5Nre:0RT1v6?MWvFa*e-.?rJx2LXT@Yy*JU-3fgUm^z1CTbN)G",
    "ARa~qL7*MR1Ay2E79qfFKr1l73.^ZFABF%wa2^#LfcOssVSr3Sb1-Br0D:451?@@_5Cec901yK_0Pw:AFe:.Ah8Y14z(Ngx1K/PB5CZWK5X1nP16aUR7y%SA",
    "L/FImf*/I^0YeZ1z?NM$5X1qv0GKcW41h/(5C%jblL!MQ1Hpk&!~x*QU=!sDh%g=j3(OD)0.Go%-gAR80pQpJZ~==lAQ%APOaL615e5ZbkO+ey0LTPEApm3o",
    "2q6Gc3cr]DhCoXg2;GEUpag,y08l~zVE[y$Q5Y2+z)lzd10WLygaMEVWWoT*Dl%aJ7yu;PG8q68KokZ503iwj!T_M4@*@(o1N.xl8Uy;k1O$KxV*micsWE?8",
    "WB;Gr05SjwfB+o-06+j5@y:jfVS!h^05HG+H~.h_02__SNB^ZHpr!x:kOM]nK+pi803dh(77zd^01FrZ#sx?21V#V?/mG,_0DJ&IFaSOvkC*=,Knx5D10V(l",
    "0)r3(7(jry08C&27ZoNj:.fU]Aoc_70ucKGzyJ]cVqgHo0f-Ut3IW6x=B](kfcOIe0m%3Qyi~,#kS+pHgUA&F1ViKq@yQsD%J/~i28g(*E(UPC$PfpZ1K.n;",
    "0^oE~aZ!T!ps):54v=GG6Az#&,~orwW$*~g8$#lwpdF!Lps*gm51:3A6&Jt;#Y&6dg5WnrJ-880tUkb)fF3=-7r,.xPYa5gpl5_?flzaTJb:tVa6N$Z6+170",
    "3jh_]-swCOF!2Il0GN0IyZ_tRBrYnTfgUaa1i]7&=B;Au*;0l4RBXHeE&?O!C=%vn1IP)30D.HMcmhK3*tn=72549WE(b6y$O;xr./@LuQu6QxunFODa8L~J",
    "4/?YW2=fzV-0/qwqT-5,8bM$bNF5,sKr^kJ4;rppPYb]U-4F)UK^m~mI].(,5FLPE00/I;i-9UaD2u/-P,%jI0O)jqT:x_C9WH/6fL9k43&5)j)dj$+ICTMF",
    "0Gzr2E,Fr4To(YiL9Pmc1tHc1bO3;Yyt)B,0f1ao6av63um_TS0oVis1Ci7OaH+^3kXQz32FNG]3.qEk*a8Evh1dZF0+Df0Py~?1&;F6=2VfEo1dFf.--Kc?",
    "L2v;s5#eYNBpjejAQBEhi+~9i21UhGU;T#+K~OP)96)R@DJ_pKij.cC1%M6.V_gK3KyiTp04Q-RE&ya)Ar_/gz:o[o0$^7mase:p:~R4YDsWr;763]vk@!PO",
    "LC6Gw0HEXpxByXdT)0&X0#qyk3Iiw.$OQwGLgWI0sPg0ixCd~sSS$c&2PhH,27]0d,~&a,kzrM$2Ee!tE(Z^2-2aIm3vdnwtA(%!U:l-s-IIwB7Qm.$6Ahp[",
    "U:TOcMTJbu90I?NkS+mWz/$?hEr2*Sofg14z-g/.f_lBtZUInSv?N0gfF3shEfqp7bqfI4fVu;$0YKdXw*a7SLbm[/0p/@!3xVJ*x&-Atz_y3Y0O4)]SXFSg",
    "WG(]80i,Pf1-cm:+yLRcIcx%Q1n97.E&?~^P%8yELs$p_1f]3_VOCPm5U:g%3V/[rBn;0)Ko5-DWuOkr6vD!%pbBANfKU_64L~:/2n^3iMNtbtLf]q)DuF-1",
    "P&GiHKqwl3EkG14S&IsgfLMz@flyU~H2~-pI$D5q6.sX/3jntkS@?.%aMl8#061#@S?%82;kp.KfOZ!E3&A/I)&rqRacThIRk*YPECGmEU/#qv1275#0%J4=",
    "WCHTcD6p$_0gzk+69mXEFb#%a.1h,tR6=uBum+)Fpil!)4A3YE3I.:lFa,,RMS[R22H]]FSQB8dz&shC7GNF:SBoGIfE~q!0YDu?Gk~xs3:m-!Kqf4_3ktIq",
    "9)*BCARYyPfbeGlS%5e*ZY+RY06Z2I1ppokmIVNhpl1QV0MN4lEGp.(CKdop0TK!T1%ZeKVgNym-IIL~0H^116#!H&6bgbUp=-/T0uhJ;V5(tYuv[NH1XwNr",
    "4TdNahz7$D1&9M:17TrPTmwO9U=Qp01~3*335yT^!mP!B!C(i11A$,zIvBuIAPo#)O8?#=55.LBa0kNRz@/s97]FjLI4nRgio6y8g+PCbKZ4+Y=I!*^fP684",
    "EC7C3/=k[!fb.Fg0zi5Nz5*b.]I39rD*jgh6am~S@6h-+fqDf11Hilkt?shopsZC$1K/tH34!nzd.4SyGQ0p[srtMEtOwAj/q;Aq1=IOF1A@PuxCO-]-ZauN",
    "5AdiDBoE,E=D&U2O7IGWuBC7dZ~#KW0H?:V5CF6g9Sh(j-2xFWg+*UVI6^N:s2l,M08_mjEC31?f^dXU09Oi%f[Ds.T7f@]1Y3b%fC?Ut6%@;5*a[r#Kx@qo",
    "0U)*lS?*GSxK-r80Nz$A3jwqhYy?PXptb[+0a022R8/ur=Kyr&fw&d^1wz~kv-v[QsaOM21[w#LPzMN5xDf]cLf8(42c:8SQCHHiFsKY+2M^-a5eE/j,~t7_",
    "g:V515W/FMs2E]T08^Vh3xGNn29:_KMMFy90,ziP7XeT%ge!oE030j8m4FQ?Itq%0pj[z(0T3:ND_cyX6f1zF6/5oX3V[)0UIjqB5U&Ct0Ekxss]q8S0xBxB",
    "fc[511c1H=t?+^](N+PVRp@b#DgqQ#1S.mw!oUjy0AXMRSO7AxNT]e81^U!b5(5w]zzv0fWncorP@nQApah]&AW#ZW1)x^32;c,@U.8W5Vxpo&6CpqbSP6iz",
    "-7k.26+jvkMGBw@pbiB?flwy[DZq#mVidqc02dU%l;t-JPK5wHP$vSQfT&Y_RDe@^W:kP[fJ7A)1wfz*r~)8R2vh+O00gQ4Dk/h1j4J;-K%xr(10hfZQ~-2u",
    "B&q-O0W;%pD*~7*qzVF*Ay5QD0TQSJsHlllFi,$s0vIR+34&NCPzJ)FvZw/P4[D%3PzSJ_-3xyo3IHq#1[2/zf_-gMp+Fx(2f&~YC//jN-4_%~3SbZkKg9)G",
    "U;0MOz@1U&6To-UJ_JOF3c3[)g#ZN/AOfI3s89h/02C+yQ~(N83l$XufC&^V0?mUfPyz6uJg5M8Djrk,6aXM93/]zn-X(z$0dSxKr~tW8JWy0z0h_lU7XZu@",
    "L.fNE0,yi?sR2*^R0Y7Ga4G[egt!p@2ZCS,m-/Qy(Lqt,1:mR)CIawWa4QLLN:By~t^cH0P#6M&0H@QB697a8AqjvYKpqKT%0*tv7/nN!kPJa!0B9xvDS#9c",
    "g]goFKxT:x0)R4wOo2cdP$mGNfGAS]6crRH&/dgEU?4^k0kD^=rU2MXHd6p:0U]@W6=ZWxGz37hV44EK0WnMfP*j+v?eO=DfOr/G27rVYkN]yM8At*$1Nfk+",
    "ECKjXcoqQoM0ghj2IUw9L058!5TFP#0svS976^^:FardD#SjmQ5dwm*s0e]jAVdT_2::Dz3yA.RML~)]f[A7K2*E%RU;f0*05B2&sQ;%$N(u?-ph*fq0RR#L",
    "B!GZPKvDnz6(A[93IJ3TB;SN~kdgu*07yvzQUIi+dMGMVfIJld1i(lYiUR/=K^_z6RG?](DggvgKo.ajfIJm^17QpYKm)RbD4;s?0T56E5&(!SKotZ)We=]I",
    "P%;,Bpah]oAW#BO2#@cN8U#QT5C;/n-)0.;1mQplSOQ;MfIJZ(6hIybMG7DffGP;F0YC~uB7mR-2oXR~fFvk=3JRep8wvmmKnj9=fZ#-^Q2-O?EGU3j000yf",
    "1pojFf&zdAU@k,E0I-9]C=NS[0u/xTzyKA10s#O8KmY)M0H6Q;031+M761$/1Q!4V-Q$3d0CIo-pr^/OC]zGg01z$!6NCsC00Be=-(!6g0Rcf!Q~,deAR+)j",
    "gb)!34g:%Yf_,UBK^lhc0HCk^G!Q?Y015~oN&poUJPE__a00=hfVcrc5I_q&FDL*Wima#riGW~.djbGvkUfDQ07xEyCxB#6#S-_Wz~Tvj0zmKtJOLnh2%Z2C",
    "Dg-je69JGW#u9.ZVDJS20I+xio&Z=qI80P51DqrS5(CT,=CQT45@ke2sEIrQOa@pcpdtrIgU_TR07K9ccmss+Q87[%4xpF~CJ#@d&:IJ!N#F&8q=;f(FdIT*",
    "z/$284[5UtH3y(7-1CC(NySRZGeSTIpgDm6Ku]dOCjcl8w5LEcfJ2Fj0zhDdI00aA7#skw01Qq56BPz0h!cQ]z~KbI0pM=~oB(h*98Lf=0U#zS5&=7B-srsB",
    "P-dgE0I4@uOjJ~yBqRb%1CSB_1%r;iZ~y=00XPBz1i+Z7A@ibgm/OmsfyfAh1jOJ0F-Zf1(3lCK4q!wKB;mAnzyk*[B-X853xZ-%h!w#wU@/@/2B0zx7Y5)t",
    "#Z5[TLSPWYGyyOuTp9qlfDR1+CV&SfN^OqpAW]T;fe:i^8UTniB25596%i(Y6M#;;(*%G]kZA%S0LU__O#oz;swOHjfm9O!1p!hMY62kC2]Zr=RD@xVBmrbh",
    "SP_xT!KeuX0btYyGy.^]/$NTl1#nCPBL/u8s1Am(M9:6*QzB:vkO9##a7YN;1~4QH3Wjhh&.=F.!eXan5MdwyP#7S905_W)1^Td3PKkg6KmtU;fgm9Q7(kFP",
    "Bn$vZ01@qu6AFeCLj,?jFkymV0N5~rOaN:cEldD502UJ!1V9uMVgjJVC=_$00F--jCMrry8WR9C0g4EL1AxQ=FaW;_u$Td10CY=LCjvMoj0gfapu[1115#iD",
    "kg2IKcuWTH1,K#u3.dZlzy[sHvS0?f3]fFdOa:sBfF/tN1)wVh4=qDILZ@s#p)eU=7C=K[E(-)Bz!wF8$zTPNGlYdg5E-T;K&ULi3jlN$Gz$QFii;uKguqo2",
    "S?]7+xGe#202~&8O8[zw+Y%K,fNKeW0:HHdEdk(KxRwBLDqKqdB:_)BYzP6o-I-+90dQIZmI1ject_*,0X!xG3jus3xCB9P5;lZvstGIrNCZHT5Fi2^f^w8m",
    "2SG:.PzR),u@05?1W/d/P6]AQfENlN2^x$_q6DA:FcIQHV3,Ku3Lsn*778F.Kns$91cgP(5[thQh$%r3Kx7nv3P4f]kCK20z)T4W0w5*;DS-4EL//FC0Afl2",
    "B?4.pP6+=#0H*]10f18ilmNgf(v$$-0KOzD2!Q_4s04vfAXEZC01+wxNL2[wkR^~jf;N:*2f,]0NCV)M[6L7K0%(w@P604XNE87mK@Cc%0wj.GAyE/YaF@(~",
    "2]23o8VN8;APs?*WRM2Q3Zg/zkOe?;Ku8jx1b]RN50XG1g,6LC0$:(IC4n#tj1s@=fI1R=5.n?:E]O[2U:5^yfiO#g5[fqxToQon6*DA&2:=Xdm-[@=AWQ-4",
    "01zetk?l&kR!A!PfFKe81i/sqL-@%l86p5MRSb],N&qlO2oL_)!2_6]0$@jyAOSK!h:)n606.6p6970&01Sc%B!C7%QIbFdkO5&KP(T2%1Ry8~0Rj*bfCz~I",
    "LPDfO0ihrRkPyItARrLH5&#SYO9/oLKnH^]!2koo5Wt[zAP~T;05l]32=0AL2!wzUKtuun0H7iPNB^HKJR^?k0O1i81c2_eJOV&;5FP-@02m+vMk.I%$[AoC",
    "0OSY(0)TP@905Q$SsVbN14Kks5Cfbd.O%[IfN%!=0m3)~h?XNlpo^8v1E3%V34zcPZ~(yQGB?Ze4WSWIfDX[rpdt:yfzTZT3rOGwBBi8o-Q$,r4&aa,C.kCz",
    "z!U;Z2-dqKID^z@5IjO40Vo~-2S7^7J^loUik_g]gaA.pGy(u.AQ_NcfFv9NBY+A/iV+n:0L2IZ0)S!!7y&:rU:O0RDu@k?5dj.[#t4Cqpkf6-0nji5i~#8v",
    "po~-d10*5.3IUK1WCZ_oLNEY-stPayL.G/;C;W._fshpg13.@QFa=Mw=exwe3DFn]Dh6OckQD.kNWcn#rlepE02E:(0T3D;24GYg9^Ishz#ox,ghfxtEJ7d]",
    "C:8+@fNU56BR~uWqY-1x03[?D0svBk6oEh~6bk?LfC=![5fw!urw9N~z*7W(0?lhEiU5!)C[ABJ0Hh)+2!T/&R0Tk&P$~kT02nF)L]xZ+tRMkg0aOwK2Y]#x",
    "C-[A!nkWL^1.;;yBn4.dSQY_XfT#,r2E.SW5mRC)5fBDJ1#n0P9s-l^pbr61#83~21Y#nmkP-yPfItf%0:Cf=1QB2eMN$Z$LLdT!BEk;MSP1_@Knw(c5da1v",
    "2MCIzAVY*ef:0rX2mp]FDntNO6%[=;2mliiL.E3^U;Kv*02m;yL-!S%Fd[~C0T:Vf1OSW(A@4$LF%SU&RG5eXAOLJc7!m;BfQ$.P2EarG5CULC@/u?21b9RM",
    "7XmmYh!24n.Uj^&S5!a-fB/FakVFX_0ze[J1c4wKKmtgRLISBI8o~e:Tn7M]z%B!Tkl+UaQOIBe05ik^f*/]f20)M*C.6dcz!V]Xhzg1jG/u.YU:X8I0PqZf",
    "LjZUN9wC4]fY%Te1i)(uH3Z,@Fbx4v0GNgVASz5l+7SV?z,$SC1mHFW3-.v=yoLdJ1AIVK69K#-Yzu(g-4_xo19BJxfT@6*kVFR]0mvc)41nMfa0).h=)!XC",
    "0?$).NCgmpKr8_)0H78D0f.lo0,=+&p%4+[1VE4oECL[]fEED&h(HSvB!mS-03.]pK)49O0swpjA0Yrf3XhP0gg]G(B;Mq4s0jf-02Bm(AplB3oDdZy08R)1",
    "0stoj2;6jDyo3OFDqcbW5dl6RP6:dX-7$p?0e_($gaN;@j6hW20YoAK3xJ:#Pzk@L=(/*Psrd*4Km!.nz$5]P0ALmX34kyQ5CNb,u:n+a0#JYiECC/$Ko$Uy",
    "h#(69sKgKj5ELW/V2_ji0U%fc9sqzmKo1Z/#05.d6+^Evs09H4KvV*NAb.)1l8[@pKrRRhf*/.J1p#mhJOY6DfL/iW5EU-VF9,l%-4TP&0gwv.f&j.[azOy(",
    "0LCCH34me^FbTjg-0gku0r3O=KvejGL;Qr-fFKh91-7vs3-?I5IRpT509b&kBmgKt2o;YkKoAoE0OSY.0aS7TaDV]u05C[Z9sm$503QGV!~hKd0zv^!hyfuG",
    "KvV#L03a#/5^97^1yIlc!XONY0YNYVd-oyB03HB9kN@@r5C]sFU/D~tfnWmy0D!OoY(M~56*eFM2!JCH5eUE$5Cj4M00-sBKmY[R#vUqyf#MGV1-OwK1Ong)",
    "IRXH1RUCi,9s;*m$PELO1Jn+K0OR,r[~Y$MaCoXX2RJ+i4F]MS$PS0dqwoZWQBn8-cnu)&Kr]_J51.+k0*_xI=CQfW0pg:h9f05)ARfSApa36WpP&#QNk[xc",
    "-4VkSfZ#hpKEQB2EI&XPfHoh12a2-FcZ0xk(0hTPfM^VyKLB)oJs*I2fTIr-0^3Mi[~e]ONd5qj03;3?9x9SQiVp!40hSJd0O9BZ[T%kC9DD#c0ysQX4Fen/",
    "j1Gg0qu:C80a5S*c&MoONH@$L2Ot-*0tb)[-0H&*(eMMK32?aII1I3GARG/*4.H?72;xLl-,rJ%px@f:9KdiH3;5)OAQm4WhrkjaC.Dbyz%&8C06-nbK7ar]",
    "03SdAin^]GgMb5%bOFF.FnR#sfEaxM9]:zKNe:l9z*Y_]0RY(p@5gtFAbS8nDv&(=4*-AVOb&rgVbTHt0Ws(RdH^U8L@AbX0,zoN1%prz&-vuH(dYxCsOa.o",
    "I0CqMs2l_YhNvC_0LQ2R/mcZXu./qc3ea![91UPNuoe!mhoAxurNht*=C(7:-Aj/#9bhyX9Uh.:pc$T?!?KU9EJ45+a5ezofEYUf9:5Geo]vBVz!r_R0iZ~O",
    "asbd^6nOwB017-S4-2eN3/e._z[@GS0AS$(cmS~QEIa?M03seL2Z0a^!UDmDvETt/0NC&WJXCCWEF1t:f+QRQ0K.p_,~eO981Moy0N8k[90X[MFdhal2Z#X%",
    "1%to;=lwIy=OS~:3~)3E9S$%WfC,K-!=v!P1YzQ)a1tQkfH)Zd9zYBn9*+P9g,/I,LEt!pE&$LR6gL29017*R4*&~1OOA=8z%m1XfS@3cb?s7-Bs%~^6.0d^",
    "2LRCyvjYHUz_W$S0O0HZI].KYtQ-yhfu.b+0)c1-+5kbc5bOXURETx~90P1PupR,lLudto0i(17:-lo)=NlVU19&(F90j,,XaNPd!:^R1Q(=Q!a1J2hfG[IT",
    "4Zs)+4i3,+unz_dLBgkl3Lx+lG!+1704f=Q4&VtJQ3qfG-37kXfbbCkG(cD/COQBNfEYSJ2MVH&BLl!jkWqo407z(nIsjyJEII%(04E(41As?e(g8rE5a^FQ",
    "0Elz^94bUQFdP9i0ZIk^0fD3g/m5deuyg=n0(dx7905EWOauWqgQNii13_ONaH*i?h&Tlh1wa=A00lrCpa%y;!O#bT1~B1MI0F!Hz#IvH4xk1M0S8b5!l-9w",
    "fba.c5.qAKA]ihgU:6xchadwE6GMej-0b_iKu]#WIRGd!D:(o(3W$zC1HdQ-N&%o02xS0_00eS;IRHXAuN)OSfGP(70YH=l.p7^]sB!:MDpWZD9RRu.EC+zL",
    "ftCXS0YS.Dasi-?gg8]t0Kgsr2LQYulmf#nvB(2sso3NLH~^oFKo^gsgn%3b0LL%[$N*!QfZ.dz06/g65C^YJAOH*y2M@[dsDpq3,~oZcU^-~i7$6[J2pAwR",
    "00.5MLxn?K0s+7TP$2,^KnO5?H~.7Vj1B,gz!r[QfuIEgVE~XqByfO808%&r4i!r]3.m%nK!yW/03gEwZ~&0uWH.oG074up2Y=~uh64c(!NLK70pQ:PG*s^#",
    "z#0RD0018Y0K*Um!~kQ67~lXg1~@P]90wRMs2&4^#@#_x0AqLn(Nr.GU^.Zu2QV,W7z:aP,~$Vg!*BzJ8UdoAU:yL!Kp+l)8/wFe3/O~lMMehTfuJ/*9YF9p",
    "EG~dpKo&PZ4ZsUGT8)a3z-*)wfS=_8Zh#P7WH$gv6.s#~4FKT]cLRXlfV%+z0KnY.Hvr&nLK,S;0iX-40^CGdyZ_LX5Z(YGRS0eX8Uh;NgbxD=g3t$n07Ga1",
    "*Z;84SZJyc1_HQH9^I5[zykvi.6r~EQ1P$.U.m,xKrjq^3m?~%3yTmCU.Jm&fuf=089/_iAPk?jAP?Qn8z2Z9NCv.JfF/V)fWR]WEWkh+AT~e%05BT:4T[KA",
    "X9EBqpfiEMfKXY0HUMaBIvW6V0ALLj1Au=Hv-jb95ZVAB00;aW8Y+Y~MhyUt!BP!=00CG7)&K#l0BQgL0W36C4+4_LNDqNX.4?&C0P&~+XsCG9I5Yxq0+.:F",
    "4uwb!Pz41=ai]^01wheJFbbexpb!O64NwRQ2S%U,qNAfwfY1v83czR-0u?8+pb-9N2A~X=F9wB5=GC)_z.3paH9#CHHyVI0inJPl2EY%7ECHY(5LN)7fCy?.",
    "8h[]f2MrZMz/H-W0l.j](E#wH]Ad99Dt.Ho4FD7xga&~M-XngG0P&y!XaIQ7JTz210vs3s4*;7gKmfrEQJ;~&sHo5ZGys=rARYurg%A$]0YwlCpaa7^fYDLm",
    "2*6+g5CmW@5C94/%=7C-q~kyZ&.A5ez.3d$6kt3E7aAZA02@;_0^i-l00TfcKoS7JfB,1~8bAOvpbY:3Kw_090iZF1P5?)$0A~OIfB,Xq3:82bWd-DtU_Oe:",
    "0MM8LW&mi+8Z!Vi0h^~r1?~@sW(NRfVVD3w0I.vfFjQD(q!.HC0MHHr1%hY;m-gd(-LHKR2Do6T90OP^&.+8phG+)@0)_V.ky2rp-9v[_18@732;;+gU.]1V",
    "/3ov+6aj*)a2Mf@U?E8c8K4:y9*n:p1y4p[!GIxy3IM.m1SJ4SKmsy/jDP@dMFt9:AR:c60FWXBWB@1D7%~7b6$_]w1?^u:BLe@O5F,PC0I0^SG5_O$Bp50x",
    "fRYUX13*XyBm$u%-K%;GRB&Vf8UkD_ln((c!bk?z0plbC$N=tn*vP3U0%$M+4goM6NCO0z!ypBQR#PAbzy.)pfG[LE2^y4601Ti2AOHqXp=OIb1VGRTECnFg",
    "zyJ^^3_65lPzE3XfD(fRfWQesA?:0n7BK)UKnoav1[36Y6N3OJzzKnX000SrF#u3v6c~UgfKm(.13)PTiUFV$2#Ntv0B~Xe7%Dh1Rtx~HfGP(70l?dliU8q;",
    "lwtsx0@0#+4FI$nECzsBqZ9![15t.qV5/F3@+$Y10Js@f2LxCS5C;[R-fM#r0ARsWU-r:+Fctuij1Uh955=owf~VsEpuhn?06.?:002O601Oxa1?=-O149Kv",
    "=Bx9KKv)34AV6#&6c@*/3W?K:gFp!e0s)[^C@w.wfD~YW7ytlZ77P?^Knn(d0iXo~!2r-Lv^s:eDoQW@3-/d83.rQ3-RXZ10dax/zyY^xd=NOv1N.xl2Y;(6",
    "1Ovhh=qh#4srbMHECwi8NG/Bu1K0=%2ZiVdcn8Apkg,$Y4nSB8CJ!Jizzz/(#oz?tp.;g;uo.CZU^1Z$4.IZa4i6wU-0cSs!o=@zIzd1*a6JH?Ko_l;FF*[0",
    "jf/nmfLM!)fgp8)Jpj-pG+uyc09r2q3l&o=+zWu,p!NcQ08o1YUI3[QYA*oP0X[Ng3jv,A@5#7a(Ru,(0qDE^EL8Mf2o;eqgM.qM0z-4qa09~R=VEov1V~t?",
    "76u;Jhzkc0gMbNx0b.^:u~4yaU^0yy4lpbX3kMJufDMa)V&Dsl1tQ^2NEslYKr^eH7a$4@5]rNZ#ZU[;0?lZsIY6K$G#r3v02(epi,0W[Plbw:-AeusfWT)0",
    "T!1J!YAyg&6*U(C1%O[**8-$/-NJq?0Qk88E&%*oiWVw.0YnM@0)e6h)B[_!@@P3!RQy?276BwINDBgx!K4L)0%Fhrv-or4a9F5N1vn=I3.j7Gpaug,g3t#A",
    "Qu5FPSPFq*Kp+Z[2A~)X0t,+C&.O:gVPd3$3jtsYG#a2,pc)N8i$Dz)OGTg,U:AbLflw:K8o*d9EG.A7KsFYDg?HUCM_oi)aASdBfM92VEdX:]Jr-m?fCUQ[",
    "0:FX/U-$vkP+^eF0Q?[07Ak%$2nzrb!Gr~Y0ARubU-!~-ELZ?X0DxFj2m%_yga!i)g1[d,0l]DcSgCnnpjZH~1^Sju0)r3=zyU:wQD6k30kE,BSP0NiU;d2=",
    "3lIVf3k84%Vx=w:-IISX7~ohDJ[7+y02K?ig=79iH?PNYpc_zJz-G;VD;m6FJuARGil2)B0)R(~Sb-z:P%HqT04P/fD*zNL&I%PsK+Fn&0f4dstN/h+P*wn,",
    "Dkv)e3IU[P&.X(3pt1r$0nu0iRsiU%SSVC.0jw4S3WC%Lv-acXL0ABSsUWNZEC$$6uoeSog4hoQ0Rq;ySOuc6=S#%C2Jl!79t&@R&.@Q$iqH:/rsA*,umr,Q",
    "07wb^3V.XP0Tn.3zyOM%f[vc^A@9OSU;=O.05B8)6#y72h6-cTfJX%i0)QieD1d+;P*eaQ04OQ^3KbL-Nd.tCpriso01%[CQ~/.pI4S?e0WK6O1%Q;dqyxc9",
    "K%=iU0Vt:eC]&bGG!z1C0+.Q[0f9?hqyoaEc&GwW005^^76N!Em/6Uw#YhK&2jZXyp-uC%FsKAj34kC40R+GjFaU~RB9H(=31LF0umqr:03,x_6o3]91&Tlm",
    "g+j$3!C([DB*2gfOeDalfF/;?3P2VVDTNA)U/)JD0PsoyQh+!m2vUF;6&)0S1pu/Yl:)#k=Ja#T0C/SUQUJVCz!WO1fVva@1Hmi:N&w)NxTFDbRNPVl765/K",
    "fE55h0WbuB00Ni*qyPa,I8dqp02nL)7X%0v5C8,yB8UJ*R1rV[Pyn!=ASeJ(1P~ku0)!A2fCI$.!9t.p0N_6zG!S4&02&A&lmHzRMTGzvKnn#00I&i.5P*0g",
    "4k$nz04Edx1qz_R4Fv!WkOqRFfCwRgC-&uIF%$q^fFKGL0zeQ2hXNpoz=Y$-0N@vn5,M-g-s?o60Pq9:0)Th_q5x2U1W*770~]n(3ImJ~-0FQ3!f*qC0U~q(",
    "n5rP0C;Evb1CSI40^Cema0P@mLU01Y4N#F%C/DQxpb!T=3D5uo2n65&BBTOvfPfnT9bkYR6b@(BzzP$fgy0nkHv&aUkUN1Oz(?gy4!~p%FcW^hikJz&0swG;",
    "JOMy:5FP,afCx@j6M%M3Diaks0MP?h0f1,%ngBpF5KRCeDhy5l5&-+z!~@8p0Ad0F0Rb/oOaOqGKqOQ?10WIt1cMwAU-+TdfiMFCsKA&3Bm_5PC:91#10WLv",
    "0^Af=Fa#oCkdaam48TAM6b4[=kOBiRNstK%rD9+QfCvI&-6NGR24FA=91^cIfF22ef.-=2Ac9~RU:X3BfDjD-6F:+iq6vTmKqQ2Uf;!et765/%6iWaofC;pm",
    "2?B:WrUU:=KvM#M0nkzcN&sjnCM5t&0HP8q1p!b9R04pgAu0es0pTbBNK^M@tP%pifm8@s13-(,C-@5Wc@-$W0[N$x5CY&xSPTNN1gHW527*upkyAk?5I@bn",
    "3jjz90tJ91pbiO8f/~^x1YshlSP~$RfIJBR1pqDt0^]UaMNx#H0U!cG5P+~D3.yA2Kqe#ri2xcT5D5yS07HU6fWRSvNC03EI3xgY6)z+J2:/%fiUhzEP$B@f",
    "04R^FBmk61HWDgI0U8JZ1%QkNA?;DlaF77uRJce15CDKAAP53L0FVR$0:F#_kON?LNRX+p1dt#A2m(kDkOToB1dsv*Q~=9XfDEvKkRT0!0l*Xk1qk2=fC7YY",
    "-R2#W4B(I%Gz[F)fD8j52*4H*MTB4rAT+[S0I(WC4FI;eJ^h4az#kES1PYIcHUa/@fExh,0DujEMu1!mClP/yfV~kF0sw9V8vy@_z:NTa0N@Rd5Gv3]#1H^.",
    "z-FeD0AM%*jsP(n3[PJL0+/9G5dlmR#0r6k0yqIc0D&9.K&n8DFeC(E0T:bj41kCUC-=.&(GUTm0#OlEBm]s!AQA#Vh:!sR4v2sN0-3[z-Q$js1fWO~5&_RZ",
    "fC&*Gh/3G[Cqe~MAQOQAz-F]mB0vxXG!XzO3YrLjf.RFO6agS8coTt80BA&j5dd=^rU(=_KvM*O0iY/Y6aml@NQwZEDvBZi2mx#$Gz0):02%=S0RapEhyZ^w",
    "L;Bdj0X!lB2Y]Rt5CZ=t!3YC@sNjSFAOf&Js1N~IfS;or0K@N.2n1pfuz?xB0;.eW9syu1uonQZ1Rw![rGgL(kQhP&-7^qN0bn/+9uS_$KpK#s!UbJO8A2c#",
    "cm=EVfE)t/5Wo&0qliEU02KrZ0ssnv2:~z;JVO8&fF2/$2o+Bd2Lyl*,~$4]0q@9.K:(Nos2~7P09GI:1%MI/1OvbbaRLC~05JjpAXI!nXdnP^fD]P-1HcFe",
    "00H6zu:b.[0RTX%A?;CS7z+S+ga[!y2SNY@fm5LXAV:mG0FW#J8~_hO5C#B1A?,qH1t9]cPy&E_peO,A5I@U~4v-@+#Ztrofxs?VK7c;s7(YNTz$@nt5C9er",
    "YXgdufOUa=0AO?1K7bH;L:~YM6(SFS1Ay5F@5r_[=bv*-0QmX.9]]jEybdZ=f!+rJ0YUBp[T;Q#fcgQ=RLnjB90Mpk,~.DdL+_EF0HOE+[~Xn/SU9K.2dEqe",
    "1@z)X=CS$B-rIi;RPgu#FbdFduow+s4/=xC3y0tV=CC#0K-o+586a:H6dZskU.w]Uk02i&R)fGF-0(jXfN&-3Jiq[sARa&f05A?#1B$ATXaT=b0B3/qfH,,8",
    "9spcCHxB=AfTRZ%0YK6N/m8+.Q1k$x00cb%4l05ks0RU3!PEnR0AcC;?Z@vRBs:7%0CYT62Ld/A)B*#nf#;GR0l=SFIH[E@P#6NJ1&AC42Zv^=*ayR~=aO~K",
    "1)y.N5DL&RP#6th4xkPV3WJ~z!lgmbz-GA/8sIn-79C&/pc=XL1E3d.8NtO(P#Hns05CQH9e=_+1[fasihz#5fxtBbS?/P1AZ,A?fIK;=4uBpVZwD1mz@$Z]",
    "0N~pJ;EvuYR678mDykg,2LO?Bm-wPZfy=B[06?vdbO0FYa2!.(0B9Zn1A[O.!~;?K=ZbUAsd#V#902$=cpe0J1~://21AGh-0GbVP-pa[2@P?61PqWEKne~(",
    "!+,:ir]Ta4a0/nVKp+yJ9H0-x6b;WLAP)]efyGCM3&Fq)I3:XFfGjyc4nQ?:t%m:[fO,Q8fPg&#VgP@%FmV8207x8w4HaY#Z3BR~ptb/(08rZiZUCrl&:H_B",
    "0mcj_0^CGcwgCZdz_f+U0pM%@7*)h.&.q2h0muvi0fOWQ+yKG2Fl+!^2Usww4g-th/m!PR#?;iv0s*)I(NzH0fG[eF3&0cy0S(]+,~fj318=!o7U06CU:d-C",
    "zyJ+k4d4.R6o%jlg.3-kfZ!)VDZp;OC=O$hKpq-vhJY?(P/gA$z$gKL03cKVX=C%FdNhD?6*~.81?[eEsR00_z^-VM0AOkWH2?R*UJNQ60ImiB0)VUs)Br(N",
    "plSg;RZuhl3.As-um%BSgIEIs0E1WoXaV5Vh,j+t0=xe=2L)&jSO.o%qgVsORZ*w]Xa(;LU@1uE4Dbd63I/clkPQPcfWoeU20(BOBoiPgfDjV?hCm1zPs1P^",
    "-5CB.fM5*(Ge8g~BpHARKpPo/g9=aEH,kVpFin8K09a-#8GvjvEg66^0Coly0]_Y%oB[lD7,s.R0E]yL3=XMMdItdZ!8[+i0O6hi&Hyo.urdJ]0e~/71pvSr",
    "907tnVT/O91F*ycFsqQrm:dB(0FWL40^p/khyjBTV88&u0:EKZ5CLE;pb!YKj8F#%1H%vlf~nzv0ALKk5r8NI0vNyqKmiP3Mj#xF4nc)Z&.(+WfG7sQ7]Dws",
    "D,1vu3blp+fq)+aM_UA2a7O?ZfH,4,3-.*p/nEBcfB*vk06:5NU-rS%@+bDLD).,x3jx#$/mmk$!FT^]0N_g.UI1[jycAVH1KbJ&2Z8JdcmV.IP[m/6s-FE6",
    "5C::j/n4nWh429b0tN5]xB&wA&]0+J53pDd2oKO8=Bs@(LhuNMt3vP$U-seE03ZM$58yBm8w/nb-2nkFg2i6KIDnuV031L,03a:?7l0Tqf(8H#z*ho@0KirP",
    "T7XbBR4o7~fGQS%1r/Qu*#ZEwVAukH05EI-Edc0Rx)uO*0O_Sh0s*)LZU6w:VQc?a0I-;J6jhik@!a]I0lWtS0)pHDv-#qGP@zS_1_G=26bBFxfC~o*Lf]31",
    "03mPyp,:RGKqwDj1^Sp+0SgcUpbd*aL2w4e4q&38Fb)8qpb!gS3cwf=4h3KwMO#H+z.;dWE[Xpe5EnpTzzh^=1wbYWegz7%fL]RsfB,LmSAalQOe/sG6:bWE",
    "1%QPGU-)5@0I&c6003A3D*ym25(+Bt0f+.v13[ubumPaLSXcnCR4gn23IX?iOaua$0-B)^0YbC@SOTF~xG1QQ0iY,W0^d^(m-!^[p,2HjSJ6lWC.Cxj-2a6i",
    "1mGS72L&(%KnsG9fkLgp6W~w~90_k!-2sp.3Sbr#UBZAHU/l$?z:pEaDgY/b6cqp]fC:tLf]KKSQvpCGuqlAxfN&[Q6#zI;6AFMPfCvf^0l.g;q5xn,7*PN)",
    "0Qgb:2r7Ij=(2O-0Qdv_0l@:0P5^JZxF!K[000zK1p)vH[~,mj-(P(X17Ms2P?+*?Ff0IQ0tgNO1cd+rfC55*p+Esb0MJoTEC?sIAQ_iz1po~M1cHDGqM^[S",
    "AW#B82!JRN3KT#TAOI9V!hiq=BmzZ7P%-4?fDjEp6F;];DhYrT3a5#]0YG2?FM%L1Ko=^3fLtYj2:=-qjtLca0Ad0F001!om-iv7BuoHEDgqM#2;3f2$@0Uz",
    "fieNW0YI1lOaP!vNDx$T0i+5827u57XaE4vu$TY:sMt&aAOny]s0anfgwO]81HxzrFam-T06^qj1OO,q90Xt@kOl%ULO/;HrlBAWPyxXrAUFs:5&#SY3/#kq",
    "Kn4i@fdxQ9BEcXdI1xaw00.-N2::J#j);#g07,%h0Kg/H5&+-5bR+-606G!;2?Ad)O9B8hz$F2I0N^1UNdTadOcDT40Kf.-1OWU9CIA3@fRX@L0l,KB5LK8+",
    "j0yo5fJ6lV13*v)i~*u307L))1i(P53IbpxNCW@o0w4ke1R=]:K~fPApdbZ60)QX@1pz/BAP$5-p%4c[7NG*8AO(OxU-qNZ5kLSD3.#hY1xf,S!2lRR3&4OE",
    "C;dchfHV.62!J]W69NjgfC+&B0Kf!*L-!FI1QCEZ6+#Gr1OOWd0s(*xV1WR=0I)y+AOMI#C.rRVfD]D)0zeW3f&m~106+i$RDd7:5&+yF7zY4s!VCd[1A+(u",
    "fC0e,5Fo1H0EiF)2mpW(2mk--fdB?rQ?0=+AOSFekQf0l2tW(~2;#(A00e]_AY!P28?B-12p!,szz[3h1K/13NrV6lKsA8HKma.xJpdp*93Fr-z#.2LgNl&=",
    "ZUKN;Kzjf]fFM199)M6DU/IL50OSJ^0RZv/@yEB0=I3%v0QepN4k~-P/mP.$0rUU;008-[d-x&;ARYj~0:lhe2Lm@?%mIU(Aov2q0g!wHIH?c]U.;762QUBz",
    "00Wo+&-)~?AaDXf3IH)y5DDNoFaQkjgOCRY4Z*+*Vyxl7Krj=b9UvGQ7##o%pbQRxLBIfm76HXj5Gw%SKp-AR4uB9H9_a*hijRjtfWTRSYyjYFAa(#ifOH)I",
    "2LL(@)&:.@0BZvP03hA~asUu,U?xK5DzF:;0^3MZU-/;+0k8l80kCQS8UffeNElS;0;Y-j0^R6NumgdxFxUcNswgx87z2nHxC#SshS&iG1-MZc*aG0#-9*iw",
    "3!o4V0u9gv-0Xrc!*B(LtU%BLU.bfrpg0R)4d5IV69(W0U:Sp8frVECB!EB=5Hdg=fEY6X20#oMz5=U_fENLZfWQ=jGJs%8NErYSfH)Zd0~H($nE[+=pv(Y3",
    "01(Uo82^[oxC]Vr0OkxT1AuY^%mKkT=MZzv0H9@73]@AvfCd2ogFpcS0z*6iWCJ0bz%T/V2Z$)E1P8zn00RaH!GHyW0fCSLAyB_[fEW(^2XGVz2n(.Pa0~?^",
    "-IIY39pIv:5FX$@zz7$h1:h751%//Wg-K)cz+gXsAAnFF1TVk]z#.pG0:Cr]1p?AYAOeBF08n567yu^R1Q,Am6#=(Z0RYSbbpZfofVuzx0Dv$63--kF)(R:h",
    "focT+00CM7umJ$909XJ3Q~)dh1Oo5~a0CH(!ngy00pP3wC.5;QKq#wt1^Sdw1O.QqxB:#efmjCuSHP$T7z~ghFdPOz3lI(l1@Hnjumb?LV4^Ub79daz7#3g]",
    "ARG%Ig=6$YOhUjIU:.-lz)%lBC@pd_JQM&pfGGt40*aJ?K:+])08jt[001Ze6Mz5^bqRoKfQbSX0l,87p#We**iZnl03Z^q3Mvo?9t8kCz:Wif0YIVwPywJ&",
    "v;u]+0$2!C0Rb!qlmdd3K_Z0C0#Hx@AgL%QfD]D)0YC_=1p,(BI0k@zaF@()2]1uc3.59?5Dp0t1b@w!0l?:(LZIM~z(5Kh1mGwM4hbLxfENUSf.O_lEI^cH",
    "5DLIR04OCu5[a7.4+%gX3XuXp0YEPS7XZL65KDj]08^oy2:=ydFa#B1KoS9f03e9~NC1#T7$g8NDtZY31OOle4gvri0R]j70f0aOAOOH1xDZu=09*(F00I-M",
    "2m%2JfP;[7sQ=4V2mtU9a0mc+1ULWy1px:EfChkopg~o=0#GOf3.!V(Kn4Urf*/6^pg^A,02n_GpdcRL5I@t73kV..00)8~07X-5HGp6;2s*$JKp+l)2Y;U.",
    "f&-(/0AK,%fM9n3I]+]]FdcwkfLIQI0TnR/.N*NZVDbRK05Ev~4*)1001p5Z0k]S#00G.rdI5m+Kzabc0U$g81XVZ/Yybk,1Ec?01A)*3JODs?z&rvV0r(iH",
    "1@byFm.I,U0jLH61pv;jF-akNFaQN029N]^00xi:&.F!SU^-~i762ls7!]x(pd1:&13(T25(7XN#Yq96z+fAI8$b](C:sC_z!VLD0e_hyKY)s[U^)bhfFNf8",
    "4S*0cW(I&v6.r2?0f5m0v-e;p&=2F80AMZv3ji.^$?.Hyfp7o-06=3?S?(g,uoeMuRagoD1Oey,:-VDXL39Fw0U%rhEC8Tf5E!aZ1PBNK1p=d0cm]!ZAh,lU",
    "S3oER2n3K3FboPn1&]-@4FbRlzyZL(phBR420$.j3/.$2U.3rff;xsyT^pokKpsGafFKV56F;vnIthR=038It0E)DMQ2+oUU]C,6fG]Wk1b_!6as+?UfRq9i",
    "06.CsDF7g)z$gF!0ALgV1S&8J6afGp0Ez$s03etECIApjWC]QX00aC[@yGg,K:PxM0?mFWAOmn5Xb[CQ05Avu0t6TY00V&lpnw5EP*6Ys2m$~hFaQW_1Rw^m",
    "2Z9g_Km=:m03xDb0,zuR6cIoOAPNYef*/I~P(c6y04Tsk03b9#2EZ?H8VA5Mz%2v7fQq((GJpU~P#FLq0B](90^0mo2;2l,007h!XaGRbP&5Fb0O$+/1?~zm",
    "Yyv7^0k!_E0RY+nGyotr$Ql8VRb&hR00Jxo,~a)]z_x_/1K;__3.K~q1c0H~1O(s!I06E2fKUMe0zfDP5m8@-a0mk61h51N3IQMrkOcuCKtKY32tXpK2oxX;",
    "-1~qp0$:6J7/a)WMNGgz000$06o3E~911[.KrRIUfj^cVKspKn0ANS_5&$qHXaxWmfK&wlyc8+^0A2t9000*N4FG=(ga!ZzC@)1OWB~!5fMNjv0YESS1?_QK",
    "00IC200F#F*aHEuz,$440,zWG3.2-M2Uwu?1@P)Ba0da.0B]2U0Dw3FaYR5E126yv00969umJ&ZKu[#Pjvx:WzyJ%P0)Pkt4go+MAO[=TfFK6^APq$mKmZKD",
    "0]^cf0sz1-Kso;[J&GLwKpubqfM5:*1AsUKL-,*Z6k,5;C-)&?-1B:n0ALUR1OPAy]r~@N0RR]%^Nedq,~a!/]$Kz9]r=lj03/a+0ss?M1OosFAOrz[0+0X!",
    "Frh:M03ZYa0RRvJ^M++azyJS#N9X@l,~a*90B]HZ2:/iT00RIJzyJw/01X0!KmY/O06+i%;%*IE^L/eQ4#gM0Fb@Z/z&Hnh0RS8W5CFgciYLH88Gt_Da14N8",
    "fM?2%0e_z#V_O820Dx2!6#zggunPbn0N4cp0RZd*0Qx9(0f2k~5&;h?U.d%f0I&oBgi$?K0OSAz0f5W[Fap42PzVEHqtpZgU-qYi0k8lA007tkI0OJ@7#ILR",
    "2nF#(01O5Y0e_tz1OQ+MFb4o&76OBC2nzrZU.3t#0bmLN8UUaaMO=%OKp+gj696zK90ve6zzzd^z(5B99)OCKKu,Vw000yK3IJdf7zF;=6/s3_0Dvd~O#ncY",
    "fF/L]06,G_1OT83Dgr9/0E@;t0YHucA@1UA7zhE,RYC]:00LkHNC5(nK%=YH0w7QT5CWhe2neZ62B,uD1p[n5Xaa$#0AK?aLijKSumB8?22czP4+9@$&-fy.",
    "P+$PS5MUyx7#JWB02~Ye0]]:M4FP__MMhx2fB,818o&TG5DUNnz$gX4!9X+u2Z0K;Km&k)fM7v=4_dryZU/x^6/H#a008:^egJ?^us]I709YUZ2mmY)&H?es",
    "0p.V!0RVadJ?&zm2p#^sRn[sx1?@$/+yej]fb0PQ13+]F90Q-=h!Co50l*9c2L!kVC.lUA-E)HwQRqMi5Cz~NkN?Vk1i%gn2ZCS?kORRmAVREA1b]FJ7!rUO",
    "pbQB:0U!nhPT;R7Kpa4Yz#t9)5x@VjJ@x[(KobOjfeML2G/RWq5Lf@U00/Aq34jC?VT6E0fWHD20Ki[XSpZ.Nm=EJ/0Gt*81S(AnssjO5fm#880YIz(DgdBX",
    "[V-~9155~20s*81Pyzy/fT#fh0dQ0R7?.[/&.Fvb20#D/0RtccumFLOSXczW0st]m1PK5bPzns7gCGS41A.=*Vyy7Mz%T)T7=!Cc8Vo/b01XBpA%GTx48X,u",
    "FeX4;02nX-3-+xm0^o#Fii^=50KiHCDFC2lAUFU(01zAih5!f,fCCj~0KfqN007@sH~:&@R2%=PDp3vq0^3^twg7/@fZPB.0KjemC-;zLObk[R10)0j0^Sr(",
    "*Z~2sKx@bjsvI,[2nR4I/l_/M1/s)w0KxD9cmQDdP%%?_4)7Qa4i9h)-136^!SD%#s!-F*Fc/@WKnNV54.HmC5DQ/m-1z;w!39d81Hj,9C@exYz!V:V2Y;C:",
    "fkVIp03,qm0Duw!MF3C/6e55q02mp71QmXW83F(?Ae8_t0KkU-Apqb*9_xiX06+*T0stTci~s,,AcO&,0FXif7*r_UI0?&AfSd&Z0zymxhyVc-]6qo(1lS-[",
    "2m[.vpaTI&!*~UR1HmW.K~:n0FdztU0zeo90SO/iKmdf0u?.hC6[+EqFbcpx-1CyJ2-dYE0^vkv#Y191fS=9Q5WqkoC@BIaz$O#GM*uSkc7h7E-97xzfB+u/",
    "JAeRB2owNZ6$6R=0sz;rI01lcV4MKJ05DDf698x=stPKz0aOG40YTmapa3C4fOY]8RK@L&2mlZuTn7TUzz79@0pVByfB?8U=F/Kc2ap?A0RoT/@yC1Sp,/)t",
    "Qb;!,AO/8D03Zt:3Sa?N1O+e%Knnxlfda3Q93VgwG!6hLU:pJ.g[fcoL*yV3ASi)Fz(5ayEkGC/Fd@gffG[U]f]M4rV_SriFbjb^fDl/LA%I9MM2i4402K)p",
    "0RRO983BNT-9CID0PrmU3=RZa5(xkfK!?l?06~NSk?nIz+AshZ1B=V42Ls:-cm-v*L3]y#1E9PEFsLk$P#?-s1TYE(00tNUcn1W4/(qvl32:2AAOlb?KpF-+",
    "25/1n4Me~M!l.#3fPe]L5_+U#6d6DWKo1iDWWXPWHUdRUfDQoQ05BN.82^@_5)!_!3W~,+f[DNIS%9DlXd!=*fOJrRlYnX(]0S8:fK~$l0l.O+YXD$D*iZm)",
    "Dr+bJ3IU7?N&?5C-iLh.0dYJ5GypJav;x?-0z;b~1p/T8!~lU%QAhxRsidR:EC3id7!(392M7WM28Bol-0HpWaG@HO1h7~M9t*G:U/0M&!*C9YuX2zKU.ILK",
    "06,Uj41gdR4i3NofE)@ILB&pEA-CZvATYpyKqNZ/763LZtjhp9fD8qSfPh8.E[XqDbXNdqfH)lh3l(~m.?zDNAm];X01$KmS?&s.%?d*f0QeRv1p$l-;f[+t",
    "k#Ybb0m!%k993dmC/:%6gOm#c0:QKe?aEnp#Iyil0Z;G85CEt!7zzMD#s~$32BPo/u~SKS&[/Ms03bLI1@%%w01Su#a]vtn3c,S/cmaTbKr]e/7r+V,3ya@v",
    "1zV%w!GI-h3P9i#I3)mZ04Op*%s=05GlmM4pdEt%0MHJBWB=.~8ZrPh6)l+n27na_Gy_kB(2)UP0O,g7F#vRA02(Trfe-M.0:Fp^qyS+?7_5YSRH^qI8UQ3T",
    "-12/7f@Mdh07E.g&-lWx&_gUx1~=PT3.DS#paca,15gGAQ7NDUXa.nc-4_,+1OO=p3Jrh,U.C%ifug2!17RQ,C/38@pad2G4L_qcRHmRB,~dB~0Pp^,Fo0ko",
    "7&rhBKnxrJ28y&&bOS(Wz)pf70FYh)H,KamVw,;QfKU;?0]_k.#]qz!sN(/o0K](q94g?AC/vj!fieey0pQLBGywt5K6C+50/zg:4gp*oGzNlf.B$VG0P)BH",
    "n5jiDus8.T2jC.F3.mfJxCKG*3D?W94iMp1JPvS_P$~,Gj/&8E0;FVDf~NDZ-P4S51R%H-G97:.AP)$DDgXly3xmZ*&.O&dz?F68JpeQ!CMdu.ik;qEg+L98",
    "8,n0Q@)URu04yZ]sDM-G,xL*6fY%2A0YE(kPyqn/1gQX?DuGl06#,x:0ttb1p,u$A0HOE*d-#%Jd@Yw80~9C#3xS*zYzM-3va^tVs^8pBSO7q.m;![s1-[Ww",
    "0s@bmr~^^R(P3740N_U*DhR+@KotyNjo/6dptX.&a0#P/0H6t:8Gu9+4Gcgc0348D#f3vF6=tJeuq**kKv*?aIRGLXlvcn6z%h%8gMdnfZvhY)L_Y+~09smr",
    "7Zok7ehvU7z^I9g0q~*&y8sw.(]unl0m;cm4gv5M:-%BrpzZ?~0Fl%IbW^p~h&Th@1F#hX213*h@yOZ?CENqj1318]J@0y+co@vChbRgF0:@94-ZYj?u/ovO",
    "3XpUL5e(omAPa~v*N@ZP0Au2-=DL&3-A^M+3cyGl8/oK?g+y.FL%.FRI^1N4crL*ZfI2.E,vAjt5)cZSz#a*J0ia2QeE?Vr6n@9r6.?E%5P-;-8VJB9z_?Ia",
    "0oZQ:fdG&-ZcZv$0l+5#2^*MV:-)m=&~gJHRF60TTmUG%C=KNS!~78d1flc@cmVM933#bi25[6rDFGl*C:8).gUAZRRo&nKfCobXK,dCt5AawF8h[*f=C[(e",
    "M*?vP5CZ=R%m(3*KxQ8x7l1SmOgKOc01Qq/#1IC?1-O9_bRs~^Ks@+PBnqGSRgeH(U;+$m0ss$$0s(9VdVqk^fPzsK6u@M*BMJaaxR(S#0R%^[)GBcX3~K.u",
    "K=Kng3@yApoCUxtZps6x0dA00g9EV?fI$PSz^bE,1!7nX7@b(o&I;FXMwbATfm3FKFvq_!kQW1J0KA"
  ]⟩
def prices : Array Nat := (pricesPayload.decode.getD #[]).map Int.toNat
def perTileChecks : Nat := 10328
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord
open Geometry.Basic (cross length length_sq sqDist_pos vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary

def top (i : Nat) := (prices[i/7]?.getD 0 >>> (25*(i%7))) % (2^25)
def checkTile (i : Fin 2048) := (slots (support (normBand i))).all fun k => decide (numerator (normBand i)≤(top k:Int))

theorem bank_checked : prices.size=1171 ∧ perTileChecks=10328 ∧ ∀ i : Fin 2048,checkTile i=true := by native_decide

theorem standard_of_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n} {label : Fin 29 ↪ Fin n}
    {w : List Int} {j : Nat} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (cap : r≤(Root.cap:ℝ))
    (ne : scaled d label (chord j).1≠scaled d label (chord j).2)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) (jm : j∈1::ordinary) : let p := scaled d label
    let a := p (chord j).1; let b := p (chord j).2; let z := sqDist a b
    (unit:ℝ)*(length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j)-
      (top (physSlot z):ℝ)≤(unit:ℝ)*net w p j := by
  let p := scaled d label
  let a := p (chord j).1
  let b := p (chord j).2
  let β := shellAngle w p j
  let v := length (vsub a b)
  have vp : 0<v := Real.sqrt_pos.mpr (sqDist_pos ne)
  have d2 : v^2=sqDist a b := length_sq _
  obtain ⟨R,rl,ru,sq,_,paid⟩ := face_charge_of_word good L freq cap real jm
  have br : β∈Set.Ioo (0:ℝ) Real.pi := apex_interior ne (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) sq
  have rp : 0≤2*R*Real.sin β := mul_nonneg (by linarith only [rl]) (Real.sin_pos_of_pos_of_lt_pi br.1 br.2).le
  have side : v=2*R*Real.sin β := (sq_eq_sq₀ vp.le rp).mp (by change sqDist a b=4*R^2*(Real.sin β)^2 at sq;nlinarith only [sq,d2])
  obtain ⟨i,mem,bd⟩ := transfer vp ⟨rl,ru⟩ br side
  have check : numerator (normBand i)≤(top (physSlot (v^2)):Int) :=
    of_decide_eq_true (List.all_eq_true.mp (bank_checked.2.2 i) _ mem)
  have endpt : (numerator (normBand i):ℝ)≤(top (physSlot (sqDist a b)):ℝ) := by rw [←d2];exact_mod_cast check
  have scaled := mul_le_mul_of_nonneg_left paid (show 0≤(unit:ℝ) by norm_num [unit])
  linarith only [scaled,bd,endpt]

theorem standard {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n} {label : Fin 29 ↪ Fin n}
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1) {j : Nat} (jm : j∈1::ordinary) : let p := scaled d label
    let a := p (chord j).1; let b := p (chord j).2; let z := sqDist a b
    (unit:ℝ)*(length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j)-
      (top (physSlot z):ℝ)≤(unit:ℝ)*net word p j := by
  have pos := shell_orientation L freq order real jm
  apply standard_of_word outerRows_checked L freq cap _ real jm
  intro eq
  change 0<cross (vsub (scaled d label (chord j).1) _) (vsub (scaled d label (chord j).2) _) at pos
  rw [eq] at pos;dsimp [cross] at pos;nlinarith only [pos]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord
