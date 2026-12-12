module

public import DiskCovering.N24.Lower.B16.ObtusePolygon
public import DiskCovering.N24.Lower.B14.Leaf.Tables
public import DiskCovering.N24.Lower.Energy.CircleTangentSeventh
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N24.Lower.B16.ObtusePolygon
meta import DiskCovering.N24.Lower.B14.Leaf.Tables
meta import DiskCovering.N24.Lower.Energy.CircleTangentSeventh

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CapIntervals
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.N24.Lower.B16.OriginalFacePrice DiskCovering.N24.Lower.B16.ChordSupport

def precision : ℚ := 10000000000
def down (x : ℚ) : ℚ := ((x*precision).floor:ℚ)/precision
def up (x : ℚ) : ℚ := -down (-x)

private theorem down_le (x : ℚ) : down x≤x :=
  (div_le_iff₀ (by norm_num [precision] : 0<precision)).mpr (Rat.floor_le _)
private theorem le_up (x : ℚ) : x≤up x := by dsimp [up];linarith only [down_le (-x)]

private theorem cast_upper {x : ℚ} {a b : ℕ} (h : x ≤ (a : ℚ) / b) :
    (x : ℝ) ≤ (a : ℝ) / b := by
  have hR : (x : ℝ) ≤ (((a : ℚ) / b : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at hR
  exact hR

def sp (x : ℚ) := x-x^3/6+x^5/120-x^7/5040
def cp (x : ℚ) := 1-x^2/2+x^4/24-x^6/720
def err (x : ℚ) := x^8/40320
def sl (x : ℚ) := max 0 (down (sp x-err x))
def cl (x : ℚ) := down (cp x-err x)
def ch (x : ℚ) := min 1 (up (cp x+err x))

theorem trig {x : ℚ} (xl : 0≤x) (xh : x≤2/3) :
    (sl x:ℝ)≤Real.sin x ∧ (cl x:ℝ)≤Real.cos x ∧ Real.cos x≤(ch x:ℝ) := by
  have x0 : 0≤(x:ℝ) := by exact_mod_cast xl
  have x1 : (x:ℝ)≤2/3 := cast_upper (a := 2) (b := 3) xh
  have hc:=DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error 0 (x:ℝ)
  simp only [zero_add,DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_zero,Real.sin_zero,
    one_mul,zero_mul,sub_zero,abs_of_nonneg x0] at hc
  have hs:=DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error (Real.pi/2) (-(x:ℝ))
  have eq : Real.cos (Real.pi/2+ -(x:ℝ))=Real.sin x := by rw [Real.cos_add];simp
  have ps : DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh (Real.pi/2) (-(x:ℝ))=(sp x:ℝ) := by
    simp [DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,sp]
    ring
  rw [eq,ps,abs_neg,abs_of_nonneg x0] at hs
  have s : (sp x:ℝ)-(err x:ℝ)≤Real.sin x := by
    push_cast [err];linarith only [(abs_le.mp hs).1]
  have c : (cp x:ℝ)-(err x:ℝ)≤Real.cos x ∧ Real.cos x≤(cp x:ℝ)+(err x:ℝ) := by
    push_cast [cp,err];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have L(p : ℚ) : (down p:ℝ)≤(p:ℝ) := by exact_mod_cast down_le p
  have U(p : ℚ) : (p:ℝ)≤(up p:ℝ) := by exact_mod_cast le_up p
  simp only [sl,cl,ch,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
  refine ⟨max_le (Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith only [x1,Real.pi_gt_three])) ?_,
    ?_,le_min (Real.cos_le_one _) ?_⟩
  · exact (L _).trans (by simpa only [Rat.cast_sub] using s)
  · exact (L _).trans (by simpa only [Rat.cast_sub] using c.1)
  · exact (by simpa only [Rat.cast_add] using c.2 : Real.cos x≤((cp x+err x:ℚ):ℝ)).trans (U _)

structure Ref where
  u : ℚ
  s : ℚ
  c : ℚ

def eps : ℚ := 1/precision
def Ref.valid (r : Ref) : Bool :=
  decide (0<r.u ∧ r.u≤3/2 ∧ 0<r.s ∧ 0<r.c) &&
    (DiskCovering.Exact.Interval.RationalTrig.checkSinRadian r.u r.s (r.s+eps) && DiskCovering.Exact.Interval.RationalTrig.checkCosRadian r.u r.c (r.c+eps))

def refs : List Ref := [
  ⟨523598776/10^9,5000000003/10^10,8660254035/10^10⟩,
  ⟨785398163/10^9,7071067809/10^10,7071067814/10^10⟩,
  ⟨1047197551/10^9,8660254036/10^10,5000000001/10^10⟩,
  ⟨1249045772/10^9,9486832979/10^10,3162277663/10^10⟩,
  ⟨1345282921/10^9,9746794345/10^10,2236067976/10^10⟩]

theorem refs_valid : refs.all Ref.valid=true := by native_decide

def Ref.lo (r : Ref) (h : ℚ) :=
  1/(8*(r.s+eps))+(1+h)/8*(r.c/(r.s+eps))-(1-h)/8*((r.s+eps)/r.c)
def Ref.hi (r : Ref) (h : ℚ) :=
  1/(8*r.s)+(1+h)/8*((r.c+eps)/r.s)-(1-h)/8*(r.s/(r.c+eps))
def Ref.b (r : Ref) (h : ℚ) := up (r.hi h)
def Ref.a (r : Ref) (h : ℚ) :=
  up ((r.s+eps)*(1+r.c+eps)+h*r.u-min (4*r.lo h*r.s^2) (4*r.lo h*(r.s+eps)^2))

theorem Ref.bounds (r : Ref) (vr : r.valid=true) {h : ℚ} (hp : -1≤h ∧ h≤1) :
    (r.u:ℝ)∈Set.Ioo (0:ℝ) (Real.pi/2) ∧
    DiskCovering.N24.Lower.B16.ChordSupport.slope h r.u≤(r.b h:ℝ) ∧ offset h r.u≤(r.a h:ℝ) := by
  obtain ⟨test,sc⟩:=Bool.and_eq_true_iff.mp vr
  obtain ⟨u0,u1,s0,c0⟩:=of_decide_eq_true test
  have U0 : 0<(r.u:ℝ) := by exact_mod_cast u0
  have U1 : (r.u:ℝ)≤3/2 := cast_upper (a := 3) (b := 2) u1
  have S0 : 0<(r.s:ℝ) := by exact_mod_cast s0
  have C0 : 0<(r.c:ℝ) := by exact_mod_cast c0
  have H1 : 0≤(1+(h:ℝ))/8 := by
    have h':(-1:ℝ)≤h:=by exact_mod_cast hp.1
    linarith only [h']
  have H2 : 0≤(1-(h:ℝ))/8 := by
    have h':(h:ℝ)≤1:=by exact_mod_cast hp.2
    linarith only [h']
  have S:=DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ (Bool.and_eq_true_iff.mp sc).1
  have C:=DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ (Bool.and_eq_true_iff.mp sc).2
  push_cast at S C
  have s:=S0.trans_le S.1
  have c:=C0.trans_le C.1
  have cotL := (div_le_div_of_nonneg_left C0.le s S.2).trans (div_le_div_of_nonneg_right C.1 s.le)
  have cotH := (div_le_div_of_nonneg_right C.2 s.le).trans
    (div_le_div_of_nonneg_left (c.le.trans C.2) S0 S.1)
  have tanL := (div_le_div_of_nonneg_left S0.le c C.2).trans (div_le_div_of_nonneg_right S.1 c.le)
  have tanH := (div_le_div_of_nonneg_right S.2 c.le).trans
    (div_le_div_of_nonneg_left (s.le.trans S.2) C0 C.1)
  have invL:=div_le_div_of_nonneg_left (zero_le_one: (0:ℝ)≤1) (show 0<8*Real.sin r.u by positivity)
    (mul_le_mul_of_nonneg_left S.2 (by norm_num : (0:ℝ)≤8))
  have invH:=div_le_div_of_nonneg_left (zero_le_one: (0:ℝ)≤1) (show 0<8*(r.s:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left S.1 (by norm_num : (0:ℝ)≤8))
  have lo : (r.lo h:ℝ)≤DiskCovering.N24.Lower.B16.ChordSupport.slope h r.u := by
    dsimp only [lo,DiskCovering.N24.Lower.B16.ChordSupport.slope];push_cast
    exact sub_le_sub (add_le_add invL (mul_le_mul_of_nonneg_left cotL H1)) (mul_le_mul_of_nonneg_left tanH H2)
  have hi : DiskCovering.N24.Lower.B16.ChordSupport.slope h r.u≤(r.hi h:ℝ) := by
    dsimp only [hi,DiskCovering.N24.Lower.B16.ChordSupport.slope];push_cast
    exact sub_le_sub (add_le_add invH (mul_le_mul_of_nonneg_left cotH H1)) (mul_le_mul_of_nonneg_left tanL H2)
  refine ⟨⟨U0,by linarith only [U1,Real.pi_gt_three]⟩,hi.trans (by exact_mod_cast le_up (r.hi h)),?_⟩
  have rounded : (((r.s+eps)*(1+r.c+eps)+h*r.u-
      min (4*r.lo h*r.s^2) (4*r.lo h*(r.s+eps)^2) : ℚ) : ℝ) ≤ (r.a h : ℝ) := by
    unfold a
    exact_mod_cast le_up _
  apply le_trans _ rounded
  unfold offset
  push_cast
  have area:=mul_le_mul S.2 (add_le_add_left C.2 1) (by positivity) (s.le.trans S.2)
  have l := mul_le_mul_of_nonneg_right lo (sq_nonneg (Real.sin r.u))
  have Sl := pow_le_pow_left₀ S0.le S.1 2
  have Sh := pow_le_pow_left₀ s.le S.2 2
  rcases le_total 0 (r.lo h:ℝ) with pos|neg
  · have pay:=mul_le_mul_of_nonneg_left Sl pos
    have m:=min_le_left (4*(r.lo h:ℝ)*(r.s:ℝ)^2) (4*(r.lo h:ℝ)*((r.s:ℝ)+eps)^2)
    linarith only [m,pay,l,area]
  · have pay:=mul_le_mul_of_nonpos_left Sh neg
    have m:=min_le_right (4*(r.lo h:ℝ)*(r.s:ℝ)^2) (4*(r.lo h:ℝ)*((r.s:ℝ)+eps)^2)
    linarith only [m,pay,l,area]


inductive Mode where
  | long
  | ear
  | ordinary

def foot {K : Type*} [Field K] [LinearOrder K] (mode : Mode) (x : K) : K :=
  match mode with
  | .long => 0
  | .ear => max 0 (x/2-31/125)
  | .ordinary => x/2

def rootOffer (x : ℚ) : ℚ :=
  ((Nat.sqrt ((x*precision^2).floor.toNat)+1:ℕ):ℚ)/precision
def radialOffer (mode : Mode) (l u : ℚ) :=
  down ((cl (foot mode u)-rootOffer (comparisonQ^2-(sl (foot mode l))^2))/comparisonQ)
def ql (l : ℚ) := 2*(1-ch l)
def qh (u : ℚ) := 2*(1-cl u)
def vMax (p q : ℚ) := min (4/5) ((4-p*q)/(1+9/4*q))
def piHi : ℚ := 314159265358979323847/10^20

def sinUpper (x : ℚ) := up (sp x+err x)

def angleSearch (z : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0,l,_ => l
  | n+1,l,u =>
    let t:=(l+u)/2
    if 4*(sinUpper t)^2≤z then angleSearch z n t u else angleSearch z n l t

def lowRoot (x : ℚ) := (Nat.sqrt ((x*precision^2).floor.toNat):ℚ)/precision

def feeUpper (h l u : ℚ) :=
  rootOffer u/2-lowRoot (l*(4-u))/4+h*(piHi-angleSearch l 19 0 (3/2))

def feeCheck (l u : ℚ) : Bool :=
  let m:=lowRoot (l*(4-u))
  let t:=angleSearch l 19 0 (3/2)
  decide (0≤l ∧ l≤u ∧ u≤4 ∧ 0≤rootOffer u ∧ u≤(rootOffer u)^2 ∧
    0≤m ∧ m^2≤l*(4-u) ∧ 0≤t ∧ t≤3/2 ∧ 0≤sinUpper t ∧ 4*(sinUpper t)^2≤l)

def bottomCheck (h line s lq uq p v : ℚ) : Bool :=
  let V:=p+9/4*v
  let a:=v+V*lq
  let b:=min 4 (v+V*uq)
  decide (4<a) || (feeCheck a b && decide (line≤V*s/2-feeUpper h a b))

def verticesCheck (h line s lq uq p u : ℚ) : Bool :=
  bottomCheck h line s lq uq p 0 && (bottomCheck h line s lq uq p (4/5) &&
    decide (0<sinUpper (u/2) ∧ 0≤cl (u/2) ∧
      line≤(4-vMax p lq)*cl (u/2)/(4*sinUpper (u/2))-(1+h*piHi/2)))

def pays (precise : Bool) (h line s lq uq p u : ℚ) (r : Ref) : Bool :=
  let b:=r.b h
  let a:=r.a h
  let m:=max 0 (s/2-max (b*lq) (b*uq))
  let start:=p*m-a
  decide (b≤11/16 ∧ line≤start ∧ line≤start+vMax p lq*(9/4*m-b) ∧
    (0<h → (precise=false ∧ line≤p*s/2-max (h*piHi) (1+h*piHi/2)) ∨
      (precise=true ∧ verticesCheck h line s lq uq p u=true)))

def leaf (bank : List Ref) (mode : Mode) (h C I l u : ℚ) : Bool :=
  let r:=radialOffer mode l u
  let c:=cl (foot mode u)
  let s:=sl (foot mode l)
  let p:=r^2
  decide (0≤l ∧ l≤u ∧ u≤2/3 ∧ -1≤h ∧ h≤1 ∧ 0≤C ∧ 0≤r ∧
    0≤c-comparisonQ*r ∧ comparisonQ^2-s^2≤(c-comparisonQ*r)^2) &&
    (decide (comparisonQ<s) || (decide (4<p*ql l) || bank.any (pays (match mode with | .ordinary => true | _ => false) h (I+C*u) (sl l) (ql l) (qh u) p u)))

def tree (bank : List Ref) (mode : Mode) (h C I : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,u => leaf bank mode h C I l u
  | fuel+1,l,u => leaf bank mode h C I l u ||
    (tree bank mode h C I fuel l ((l+u)/2) && tree bank mode h C I fuel ((l+u)/2) u)

private theorem trigOn {l u : ℚ} {x : ℝ} (l0 : 0≤l) (ord : l≤u) (u1 : u≤2/3)
    (box : x∈Set.Icc (l:ℝ) (u:ℝ)) :
    0≤(sl l:ℝ) ∧ (sl l:ℝ)≤Real.sin x ∧ (cl u:ℝ)≤Real.cos x ∧ Real.cos x≤(ch l:ℝ) := by
  have lR : (0:ℝ)≤l := by exact_mod_cast l0
  have uR : (u:ℝ)≤2/3 := cast_upper (a := 2) (b := 3) u1
  have xp:=lR.trans box.1
  have cap : (u:ℝ)≤Real.pi := by linarith only [uR,Real.pi_gt_three]
  have sin:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [lR,Real.pi_pos] : -(Real.pi/2)≤(l:ℝ))
    (by linarith only [box.2,uR,Real.pi_gt_three] : x≤Real.pi/2) box.1
  have L:=trig l0 (ord.trans u1)
  have U:=trig (l0.trans ord) u1
  exact ⟨by unfold sl;push_cast;exact le_max_left _ _,L.1.trans sin,
    U.2.1.trans (Real.cos_le_cos_of_nonneg_of_le_pi xp cap box.2),
    (Real.cos_le_cos_of_nonneg_of_le_pi lR (box.2.trans cap) box.1).trans L.2.2⟩

private theorem foot_box (mode : Mode) {l u : ℚ} {x : ℝ}
    (box : x∈Set.Icc (l:ℝ) (u:ℝ)) :
    foot mode x∈Set.Icc ((foot mode l:ℚ):ℝ) ((foot mode u:ℚ):ℝ) := by
  cases mode
  · simp [foot]
  · simp only [foot,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    exact ⟨max_le_max_left _ (by linarith only [box.1]),max_le_max_left _ (by linarith only [box.2])⟩
  · simp only [foot,Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith only [box.1],by linarith only [box.2]⟩

private theorem sine_upper (x : ℚ) (hx : 0≤x) : Real.sin x≤(sinUpper x:ℝ) := by
  have H:=DiskCovering.N24.Lower.Energy.CircleTangentSeventh.sine_le_upper (by exact_mod_cast hx : 0≤(x:ℝ))
  change _≤(up (sp x+err x):ℝ)
  have hUp : ((sp x + err x : ℚ) : ℝ) ≤ (up (sp x+err x) : ℝ) := by
    exact_mod_cast le_up (sp x+err x)
  apply le_trans _ hUp
  simpa [DiskCovering.N24.Lower.Energy.CircleTangentSeventh.sineUpper,sp,err] using H

private theorem fee_sound {h l u : ℚ} (ok : feeCheck l u=true) (h0 : 0≤(h:ℝ))
    {z : ℝ} (Z : z∈Set.Icc (l:ℝ) (u:ℝ)) :
    DiskCovering.N24.Lower.B16.ObtusePolygon.fee h z≤(feeUpper h l u:ℝ) := by
  obtain ⟨lo,_,hi,ru,ru2,ml,msq,ta,tb,su,sq⟩:=of_decide_eq_true ok
  let a:=angleSearch l 19 0 (3/2)
  let m:=lowRoot (l*(4-u))
  have L0 : (0:ℝ)≤l:=by exact_mod_cast lo
  have U4 : (u:ℝ)≤4:=by exact_mod_cast hi
  have z0:=L0.trans Z.1
  have z4:=Z.2.trans U4
  have rz:=Real.sq_sqrt z0
  have S0:=Real.sqrt_nonneg z
  have w0 : 0≤Real.sqrt z/2:=by positivity
  have w1 : Real.sqrt z/2≤1 := by nlinarith only [rz,z4,S0]
  have t0 : 0≤(a:ℝ):=by exact_mod_cast ta
  have t1 : (a:ℝ)≤3/2:=cast_upper (a := 3) (b := 2) tb
  have s0 : 0≤(sinUpper a:ℝ):=by exact_mod_cast su
  have ts : 4*(sinUpper a:ℝ)^2≤(l:ℝ):=by exact_mod_cast sq
  have sa := sine_upper a ta
  have A : (a:ℝ)≤Real.arcsin (Real.sqrt z/2) := by
    apply (Real.le_arcsin_iff_sin_le
      (show (a:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith only [Real.pi_pos,t0],by linarith only [Real.pi_gt_three,t1]⟩)
      ⟨by linarith only [w0],w1⟩).mpr
    apply sa.trans
    nlinarith only [ts,Z.1,rz,s0,S0]
  have cap0 : (0:ℝ)≤rootOffer u:=by exact_mod_cast ru
  have cap2 : (u:ℝ)≤(rootOffer u:ℝ)^2:=by exact_mod_cast ru2
  have upZ : Real.sqrt z≤(rootOffer u:ℝ) :=
    (sq_le_sq₀ S0 cap0).mp (by rw [rz];exact Z.2.trans cap2)
  have m0 : 0≤(m:ℝ):=by exact_mod_cast ml
  have m2 : (m:ℝ)^2≤(l:ℝ)*(4-(u:ℝ)):=by exact_mod_cast msq
  have zs:=mul_le_mul Z.1 (sub_le_sub_left Z.2 4) (sub_nonneg.mpr U4) z0
  have z4n:=sub_nonneg.mpr z4
  have rad:=Real.sq_sqrt z4n
  have wpos : 0≤1-(Real.sqrt z/2)^2:= by nlinarith only [rz,z4]
  have root : Real.sqrt (1-(Real.sqrt z/2)^2)=Real.sqrt (4-z)/2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt wpos]
    linarith only [rz,rad]
  have weight : (m:ℝ)≤Real.sqrt z*Real.sqrt (4-z) := by
    apply (sq_le_sq₀ m0 (mul_nonneg S0 (Real.sqrt_nonneg _))).mp
    rw [mul_pow,rz,rad]
    exact m2.trans zs
  have pi : Real.pi≤(piHi:ℝ) := by
    convert Real.pi_lt_d20.le using 1
    norm_num [piHi]
  have charge:=mul_le_mul_of_nonneg_left (sub_le_sub pi A) h0
  unfold DiskCovering.N24.Lower.B16.ObtusePolygon.fee obtuse feeUpper
  push_cast
  rw [root]
  change _≤(rootOffer u:ℝ)/2-(m:ℝ)/4+(h:ℝ)*((piHi:ℝ)-(a:ℝ))
  linarith only [charge,weight,upZ]

private theorem bottom_sound {h line s lq uq p v : ℚ}
    (ok : bottomCheck h line s lq uq p v=true) (h0 : 0≤(h:ℝ))
    (pos : 0≤(p:ℝ)+9/4*(v:ℝ)) {q S : ℝ}
    (qlb : (lq:ℝ)≤q) (qhb : q≤(uq:ℝ)) (sin : (s:ℝ)≤S)
    (existsZ : DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ p q v≤4) :
    (line:ℝ)≤((p:ℝ)+9/4*(v:ℝ))*S/2-DiskCovering.N24.Lower.B16.ObtusePolygon.fee h (DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ p q v) := by
  let V:=p+9/4*v
  let l:=v+V*lq
  let u:=min 4 (v+V*uq)
  have F : DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ p q v=(v:ℝ)+((p:ℝ)+9/4*(v:ℝ))*q := by unfold DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ;ring
  have lo : (l:ℝ)≤DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ p q v := by
    rw [F];dsimp only [l,V];push_cast;exact add_le_add_right (mul_le_mul_of_nonneg_left qlb pos) _
  have hi : DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ p q v≤(u:ℝ) := by
    dsimp only [u,V];push_cast
    apply le_min existsZ
    rw [F];exact add_le_add_right (mul_le_mul_of_nonneg_left qhb pos) _
  rcases Bool.or_eq_true_iff.mp ok with bad|good
  · have no : (4:ℝ)<l:=by exact_mod_cast of_decide_eq_true bad
    linarith only [no,lo,existsZ]
  obtain ⟨checked,threshold⟩:=Bool.and_eq_true_iff.mp good
  have bound:=fee_sound (h := h) checked h0 ⟨lo,hi⟩
  have lhs : (line:ℝ)≤((p:ℝ)+9/4*(v:ℝ))*(s:ℝ)/2-(feeUpper h l u:ℝ) := by
    have hr : line ≤ V * s / 2 - feeUpper h l u := of_decide_eq_true threshold
    have hR : (line : ℝ) ≤ ((V * s / 2 : ℚ) : ℝ) - (feeUpper h l u : ℝ) := by
      exact_mod_cast hr
    push_cast [V] at hR
    exact hR
  exact lhs.trans (sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sin pos) (by norm_num)) bound)

private theorem vertex_sound {h line s lq uq p u : ℚ} (good : verticesCheck h line s lq uq p u=true)
    {P v z δ γ w : ℝ} (dom : Domain P v z δ γ) (radial : (p:ℝ)≤(DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius γ/comparisonRadius)^2)
    (hp : (h:ℝ)∈Set.Icc (0:ℝ) 1) (hw : w∈Set.Icc (0:ℝ) 1) (square : 4*w^2=z)
    (pp : 0≤(p:ℝ)) (q0 : 0≤(lq:ℝ)) (qlb : (lq:ℝ)≤2*(1-Real.cos δ)) (qhb : 2*(1-Real.cos δ)≤(uq:ℝ))
    (s0 : 0≤(s:ℝ)) (sin : (s:ℝ)≤Real.sin δ) (δ0 : 0≤δ) (δu : δ≤(u:ℝ)) (u1 : u≤2/3) :
    (line:ℝ)≤P*Real.sin δ/2-obtuse w h := by
  obtain ⟨first,more⟩:=Bool.and_eq_true_iff.mp good
  obtain ⟨last,topTest⟩:=Bool.and_eq_true_iff.mp more
  obtain ⟨hiPos,loPos,paid⟩:=of_decide_eq_true topTest
  let q:=2*(1-Real.cos δ)
  have qp : 0≤q:=q0.trans qlb
  have chord : z=v+P*q := by rw [dom.chord];dsimp [q];ring
  have Pbound : (p:ℝ)+9/4*v≤P := by linarith only [dom.product_bound,radial]
  have pq4 : (p:ℝ)*q≤4 := (spread_clip dom radial pp qp le_rfl).1
  have zeroZ : DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ p q (0:ℝ)=(p:ℝ)*q:=by simp [DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ]
  have firstPay:=bottom_sound (v := 0) (q := q) first hp.1 (by push_cast;linarith only [pp])
    qlb qhb sin (by simpa only [Rat.cast_zero,zeroZ] using pq4)
  have wz : Real.sqrt z/2=w := by
    apply (sq_eq_sq₀ (by positivity) hw.1).mp
    linarith only [square,Real.sq_sqrt dom.chord_bounds.1]
  have fee : DiskCovering.N24.Lower.B16.ObtusePolygon.fee h z=obtuse w h := by rw [DiskCovering.N24.Lower.B16.ObtusePolygon.fee,wz]
  rw [←fee]
  apply DiskCovering.N24.Lower.B16.ObtusePolygon.bounds (q:=q) hp qp (s0.trans sin) pp dom.spread_bounds Pbound dom.chord_bounds.2 chord
  · simpa only [Rat.cast_zero,zeroZ,mul_zero,add_zero] using firstPay
  · intro cut
    have hcast : ((4 / 5 : ℚ) : ℝ) = 4 / 5 := by norm_num
    have cut' : DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ p q ((4 / 5 : ℚ) : ℝ) ≤ 4 := by
      rw [hcast]
      exact cut
    have paid := bottom_sound (v := 4 / 5) (q := q) last hp.1 (by push_cast; linarith only [pp])
      qlb qhb sin cut'
    simpa only [hcast] using paid
  · intro positive
    let T:=DiskCovering.N24.Lower.B16.ObtusePolygon.limit (p:ℝ) q
    have den : 0<1+9/4*q:=by positivity
    have T0 : 0≤T:=le_min (by norm_num) (div_nonneg (sub_nonneg.mpr pq4) den.le)
    have Tf : DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ (p:ℝ) q T≤4 := by
      have L:=(le_div_iff₀ den).mp (show T≤(4-(p:ℝ)*q)/(1+9/4*q) from min_le_right _ _)
      unfold DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ;linarith only [L]
    have Tl : T≤(vMax p lq:ℝ) := by
      unfold vMax;push_cast
      apply le_min (min_le_left _ _)
      apply (le_div_iff₀ (by positivity : 0<1+9/4*(lq:ℝ))).mpr
      have a:=mul_le_mul_of_nonneg_left qlb (show 0≤(p:ℝ)+9/4*T by positivity)
      have lower : (p : ℝ) * (lq : ℝ) + (1+9/4*(lq:ℝ))*T ≤ DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ p q T := by
        unfold DiskCovering.N24.Lower.B16.ObtusePolygon.floorZ
        linarith only [a]
      have h := lower.trans Tf
      change T * (1 + 9 / 4 * (lq : ℝ)) ≤ _
      linarith only [h]
    have Tu : (vMax p lq:ℝ)≤4/5:=by unfold vMax;push_cast;exact min_le_left _ _
    have δpos : 0<δ := by
      rcases eq_or_lt_of_le δ0 with e|hs
      · simp [q,←e] at positive
      · exact hs
    have uu : (u:ℝ)≤2/3:=cast_upper (a := 2) (b := 3) u1
    have r : 0<Real.sin (δ/2):=Real.sin_pos_of_pos_of_lt_pi (by linarith only [δpos]) (by linarith only [δu,uu,Real.pi_gt_three])
    have su : Real.sin (δ/2)≤(sinUpper (u/2):ℝ) := by
      have H:=sine_upper (u/2) (by exact_mod_cast (show (0:ℝ)≤(u:ℝ)/2 by linarith only [δu,δ0]))
      push_cast at H
      exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [δ0,Real.pi_pos]) (by linarith only [uu,Real.pi_gt_three])
        (by linarith only [δu])).trans H
    have cu : (cl (u/2):ℝ)≤Real.cos (δ/2) := by
      have low : (0:ℚ)≤u/2:=by exact_mod_cast (show (0:ℝ)≤(u:ℝ)/2 by linarith only [δu,δ0])
      have H:=(trig low (by linarith only [u1])).2.1
      push_cast at H
      exact H.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [δ0]) (by linarith only [uu,Real.pi_gt_three]) (by linarith only [δu]))
    have cpos : 0≤(cl (u/2):ℝ):=by exact_mod_cast loPos
    have actualCos : 0≤Real.cos (δ/2):=cpos.trans cu
    have ratio : (cl (u/2):ℝ)/(4*(sinUpper (u/2):ℝ))≤Real.cos (δ/2)/(4*Real.sin (δ/2)) :=
      (div_le_div_of_nonneg_left cpos (by positivity) (mul_le_mul_of_nonneg_left su (by norm_num))).trans
        (div_le_div_of_nonneg_right cu (by positivity))
    have alt : Real.sin δ/(2*q)=Real.cos (δ/2)/(4*Real.sin (δ/2)) := by
      have eq : δ=2*(δ/2):=by ring
      have co:=(Real.cos_two_mul (δ/2))
      have si:=(Real.sin_two_mul (δ/2))
      rw [←eq] at co si
      have half : q=4*Real.sin (δ/2)^2 := by
        dsimp only [q]
        linarith only [co,Real.sin_sq_add_cos_sq (δ/2)]
      rw [half,si]
      field_simp [r.ne']
    have hTop : (line:ℝ)≤(4-(vMax p lq:ℝ))*(cl (u/2):ℝ)/(4*(sinUpper (u/2):ℝ))-
        (1+(h:ℝ)*(piHi:ℝ)/2) := by exact_mod_cast paid
    have πhi : Real.pi≤(piHi:ℝ) := by
      convert Real.pi_lt_d20.le using 1
      norm_num [piHi]
    have productLower := mul_le_mul (sub_le_sub_left Tl 4) ratio (div_nonneg cpos (by positivity))
      (by linarith only [Tl,Tu] : 0≤4-T)
    have fee4 : DiskCovering.N24.Lower.B16.ObtusePolygon.fee h 4=1+(h:ℝ)*Real.pi/2 := by
      norm_num [DiskCovering.N24.Lower.B16.ObtusePolygon.fee,obtuse,Real.arcsin_one]
      ring
    rw [fee4,mul_div_assoc,alt]
    change _≤(4-T)*(Real.cos (δ/2)/(4*Real.sin (δ/2)))-(1+(h:ℝ)*Real.pi/2)
    rw [mul_div_assoc] at hTop
    linarith only [hTop,productLower,mul_le_mul_of_nonneg_left πhi hp.1]

private theorem leaf_sound {bank : List Ref} (bv : bank.all Ref.valid=true) {mode : Mode} {h C I l u : ℚ} (ok : leaf bank mode h C I l u=true)
    {P v z δ w : ℝ} (box : δ∈Set.Icc (l:ℝ) (u:ℝ))
    (dom : Domain P v z δ (foot mode δ)) (hw : w∈Set.Icc (0:ℝ) 1) (square : 4*w^2=z) :
    (I:ℝ)+C*δ≤P*Real.sin δ/2-max (acute w h) (obtuse w h) := by
  obtain ⟨valid,branch⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨l0,ord,u1,h0,h1,C0,r0,nn,rsq⟩:=of_decide_eq_true valid
  let r:=radialOffer mode l u
  let p:=r^2
  have Dq : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have xr : δ∈Set.Icc (0:ℝ) (2/3) :=
    ⟨(by exact_mod_cast l0 : (0:ℝ)≤l).trans box.1,box.2.trans (cast_upper (a := 2) (b := 3) u1)⟩
  obtain ⟨sp,sin,cosL,cosU⟩:=trigOn l0 ord u1 box
  have fs : 0≤foot mode l ∧ foot mode l≤foot mode u ∧ foot mode u≤2/3 := by
    cases mode
    · norm_num [foot]
    · simp only [foot]
      exact ⟨le_max_left _ _,max_le_max_left _ (by linarith only [ord]),max_le (by norm_num) (by linarith only [u1])⟩
    · dsimp only [foot];exact ⟨by linarith only [l0],by linarith only [ord],by linarith only [u1]⟩
  obtain ⟨fsp,fsin,fcos,_⟩:=trigOn fs.1 fs.2.1 fs.2.2 (foot_box mode box)
  have cap0 : 0≤(cl (foot mode u):ℝ)-comparisonRadius*(r:ℝ) := by
    dsimp only [r,comparisonRadius];exact_mod_cast nn
  have cap2 : comparisonRadius^2-(sl (foot mode l):ℝ)^2≤((cl (foot mode u):ℝ)-comparisonRadius*(r:ℝ))^2 := by
    dsimp only [r,comparisonRadius];exact_mod_cast rsq
  have rem:=Real.sq_sqrt dom.radial
  have rootCap:= (sq_le_sq₀ (Real.sqrt_nonneg _) cap0).mp (show
      (Real.sqrt (comparisonRadius^2-(Real.sin (foot mode δ))^2))^2≤_ by
    rw [rem]
    exact (sub_le_sub_left (pow_le_pow_left₀ fsp fsin 2) _).trans cap2)
  have radial : (p:ℝ)≤(DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius (foot mode δ)/comparisonRadius)^2 := by
    have R0 : 0≤(r:ℝ) := by exact_mod_cast r0
    have Rb : (r:ℝ)≤DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius (foot mode δ)/comparisonRadius := by
      apply (le_div_iff₀ Dq).mpr
      unfold DiskCovering.N24.Lower.B16.OriginalRadialProduct.root
      linarith only [rootCap,fcos]
    simpa only [p,Rat.cast_pow] using pow_le_pow_left₀ R0 Rb 2
  have pp : 0≤(p:ℝ) := by dsimp only [p];push_cast;positivity
  have q0 : 0≤(ql l:ℝ) := by unfold ql ch;push_cast;linarith only [min_le_left (1:ℝ) (up (cp l+err l):ℝ)]
  have qL : (ql l:ℝ)≤2*(1-Real.cos δ) := by unfold ql;push_cast;linarith only [cosU]
  have qH : 2*(1-Real.cos δ)≤(qh u:ℝ) := by unfold qh;push_cast;linarith only [cosL]
  rcases Bool.or_eq_true_iff.mp branch with outside|branch
  · have bad : comparisonRadius<(sl (foot mode l):ℝ) := by
      dsimp only [comparisonRadius];exact_mod_cast of_decide_eq_true outside
    have sq := (sq_lt_sq₀ Dq.le (fsp.trans fsin)).mpr (bad.trans_le fsin)
    linarith only [dom.radial,sq]
  rcases Bool.or_eq_true_iff.mp branch with empty|paid
  · have E : 4<(p:ℝ)*(ql l:ℝ) := by exact_mod_cast of_decide_eq_true empty
    exact False.elim ((not_lt_of_ge (spread_clip dom radial pp q0 qL).1) E)
  obtain ⟨ref,mem,replay⟩:=List.any_eq_true.mp paid
  have rvalid:=List.all_eq_true.mp bv ref mem
  obtain ⟨angle,hb,ha⟩:=ref.bounds rvalid ⟨h0,h1⟩
  obtain ⟨bmax,start,finish,supp⟩:=of_decide_eq_true replay
  have pprice : (h:ℝ)∈Set.Icc (-1:ℝ) 1 := ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
  have interior : (I:ℝ)+C*δ≤((I+C*u:ℚ):ℝ) := by
    push_cast
    have nonneg : 0 ≤ (C : ℝ) := by exact_mod_cast C0
    exact add_le_add_right (mul_le_mul_of_nonneg_left box.2 nonneg) _
  apply interior.trans
  apply cell_cost dom pprice angle hw square radial xr (cast_upper (a := 11) (b := 16) bmax) pp q0 qL qH sp sin hb ha
    (V:=(vMax p (ql l):ℝ))
  · unfold vMax;push_cast;rfl
  · dsimp only
    refine ⟨by exact_mod_cast start,?_,?_⟩
    · have castFinish : ((I+C*u : ℚ) : ℝ) ≤ ((p * max 0 (sl l / 2 - max (ref.b h * ql l) (ref.b h * qh u)) - ref.a h
          + vMax p (ql l) * (9 / 4 * max 0 (sl l / 2 -
            max (ref.b h * ql l) (ref.b h * qh u)) - ref.b h) : ℚ) : ℝ) := by
        exact_mod_cast finish
      push_cast at castFinish ⊢
      exact castFinish
    · intro hpos
      have hposQ : 0<h := by exact_mod_cast hpos
      rcases supp hposQ with ⟨_,coarse⟩|⟨_,vertices⟩
      · left
        have b : ((I+C*u:ℚ):ℝ)≤(p:ℝ)*(sl l:ℝ)/2-max ((h:ℝ)*(piHi:ℝ)) (1+(h:ℝ)*(piHi:ℝ)/2) := by
          exact_mod_cast coarse
        have P : Real.pi≤(piHi:ℝ) := by
          convert Real.pi_lt_d20.le using 1
          norm_num [piHi]
        have m:=mul_le_mul_of_nonneg_left P hpos.le
        exact b.trans (sub_le_sub_left (max_le_max m (by linarith only [m])) _)
      · right
        exact vertex_sound vertices dom radial ⟨hpos.le,pprice.2⟩ hw square pp q0 qL qH sp sin xr.1 box.2 u1

theorem tree_sound {bank : List Ref} (bv : bank.all Ref.valid=true) {mode : Mode} {h C I : ℚ} {fuel : ℕ} {l u : ℚ} (ok : tree bank mode h C I fuel l u=true)
    {P v z δ w : ℝ} (box : δ∈Set.Icc (l:ℝ) (u:ℝ))
    (dom : Domain P v z δ (foot mode δ)) (hw : w∈Set.Icc (0:ℝ) 1) (square : 4*w^2=z) :
    (I:ℝ)+C*δ≤P*Real.sin δ/2-max (acute w h) (obtuse w h) := by
  induction fuel generalizing l u with
  | zero => exact leaf_sound bv ok box dom hw square
  | succ f ih =>
    simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with direct|⟨left,right⟩
    · exact leaf_sound bv direct box dom hw square
    · rcases le_total δ (((l+u)/2:ℚ):ℝ) with below|above
      · exact ih left ⟨box.1,below⟩
      · exact ih right ⟨above,box.2⟩

def price (i : Fin 11) : ℚ := ((i.val:ℚ)-4)/8
def rate (i : Fin 6) : ℚ := (10+(i.val:ℚ))/2
def earIntercept (i : Fin 6) (j : Fin 11) : ℚ := (B14.Leaf.actual.cut i.val j.val:ℚ)/10^12

set_option maxRecDepth 8192 in
theorem checked_ears : ∀ (i : Fin 6) (j : Fin 11),
    tree refs .ear (price j) (rate i) (earIntercept i j) 18 0 (2/3)=true := by native_decide

theorem ear_line (i : Fin 6) (j : Fin 11) {P v z δ w : ℝ} (range : δ∈Set.Icc (0:ℝ) (2/3))
    (dom : Domain P v z δ (max 0 (δ/2-31/125))) (hw : w∈Set.Icc (0:ℝ) 1) (square : 4*w^2=z) :
    (earIntercept i j:ℝ)+(rate i:ℝ)*δ≤P*Real.sin δ/2-max (acute w (price j)) (obtuse w (price j)) := by
  exact tree_sound refs_valid (checked_ears i j) (by simpa using range) dom hw square

set_option maxHeartbeats 1500000 in
/-- Rational angles near the accepted owner-line tangencies. Each stored
sine and cosine enclosure is checked independently against the actual angle. -/
def ordinaryRefs : Array Ref := #[
  ⟨532363352/10^9,5075710443/10^10,8616099088/10^10⟩,⟨571663838/10^9,5410320879/10^10,8410019499/10^10⟩,
  ⟨611471254/10^9,5740727500/10^10,8188042975/10^10⟩,⟨645781210/10^9,6018225197/10^10,7986298609/10^10⟩,
  ⟨670227748/10^9,6211644847/10^10,7836802172/10^10⟩,⟨694643129/10^9,6401113026/10^10,7682821878/10^10⟩,
  ⟨719031736/10^9,6586564165/10^10,7524438350/10^10⟩,⟨743506610/10^9,6768732819/10^10,7360995586/10^10⟩,
  ⟨768091713/10^9,6947639923/10^10,7192377874/10^10⟩,⟨797227257/10^9,7154215471/10^10,6986930727/10^10⟩,
  ⟨846502352/10^9,7489674257/10^10,6626068179/10^10⟩,⟨613855987/10^9,5760237454/10^10,8174329603/10^10⟩,
  ⟨637118131/10^9,5948814297/10^10,8038134637/10^10⟩,⟨660167032/10^9,6132487974/10^10,7898898103/10^10⟩,
  ⟨683201427/10^9,6312791397/10^10,7755557025/10^10⟩,⟨706142914/10^9,6489038626/10^10,7608704075/10^10⟩,
  ⟨729174485/10^9,6662542551/10^10,7457246592/10^10⟩,⟨752216117/10^9,6832585930/10^10,7301764821/10^10⟩,
  ⟨775422867/10^9,7000181178/10^10,7141250833/10^10⟩,⟨798822234/10^9,7165350360/10^10,6975511035/10^10⟩,
  ⟨822443545/10^9,7328106834/10^10,6804325845/10^10⟩,⟨846367179/10^9,7488778523/10^10,6627080520/10^10⟩,
  ⟨651229771/10^9,6061649486/10^10,7953389560/10^10⟩,⟨672998524/10^9,6233334999/10^10,7819561035/10^10⟩,
  ⟨694722426/10^9,6401722231/10^10,7682314265/10^10⟩,⟨716422373/10^9,6566907773/10^10,7541599451/10^10⟩,
  ⟨738188883/10^9,6729493535/10^10,7396885612/10^10⟩,⟨759999394/10^9,6889210058/10^10,7248364282/10^10⟩,
  ⟨781946388/10^9,7046617997/10^10,7095433376/10^10⟩,⟨804032292/10^9,7201595763/10^10,6938084639/10^10⟩,
  ⟨826412235/10^9,7355053313/10^10,6775189352/10^10⟩,⟨849013102/10^9,7506287033/10^10,6607242614/10^10⟩,
  ⟨871944497/10^9,7655813545/10^10,6433390937/10^10⟩,⟨684469429/10^9,6322620381/10^10,7747546160/10^10⟩,
  ⟨705030365/10^9,6480569555/10^10,7615918738/10^10⟩,⟨725646571/10^9,6636192620/10^10,7480705013/10^10⟩,
  ⟨746262781/10^9,6788995246/10^10,7342311865/10^10⟩,⟨766974450/10^9,6939599811/10^10,7200135725/10^10⟩,
  ⟨787762300/10^9,7087765005/10^10,7054331096/10^10⟩,⟨808758894/10^9,7234308761/10^10,6903968188/10^10⟩,
  ⟨829921804/10^9,7378785962/10^10,6749334612/10^10⟩,⟨851328291/10^9,7521563917/10^10,6589846449/10^10⟩,
  ⟨873012001/10^9,7662676852/10^10,6425214662/10^10⟩,⟨895024808/10^9,7802245988/10^10,6254994607/10^10⟩,
  ⟨714359785/10^9,6551338603/10^10,7555128225/10^10⟩,⟨733915098/10^9,6697819474/10^10,7425578380/10^10⟩,
  ⟨753539102/10^9,6842240073/10^10,7292719025/10^10⟩,⟨773222453/10^9,6984450536/10^10,7156636829/10^10⟩,
  ⟨793007562/10^9,7124669149/10^10,7017057040/10^10⟩,⟨812962293/10^9,7263264898/10^10,6873498600/10^10⟩,
  ⟨833033049/10^9,7399749049/10^10,6726344772/10^10⟩,⟨853411229/10^9,7535273832/10^10,6574165214/10^10⟩,
  ⟨873928962/10^9,7668565301/10^10,6418185586/10^10⟩,⟨894853532/10^9,7801174543/10^10,6256330853/10^10⟩,
  ⟨916043362/10^9,7931983876/10^10,6089633139/10^10⟩,⟨741411909/10^9,6753298895/10^10,7375157898/10^10⟩,
  ⟨760153927/10^9,6890330087/10^10,7247299585/10^10⟩,⟨778895933/10^9,7024940945/10^10,7116895721/10^10⟩,
  ⟨797748189/10^9,7157854216/10^10,6983202919/10^10⟩,⟨816753115/10^9,7289268858/10^10,6845915534/10^10⟩,
  ⟨835893695/10^9,7418960437/10^10,6705149217/10^10⟩,⟨855288899/10^9,7547604655/10^10,6560004875/10^10⟩,
  ⟨874810928/10^9,7674222939/10^10,6411419676/10^10⟩,⟨894655415/10^9,7799934904/10^10,6257876275/10^10⟩,
  ⟨914775822/10^9,7924258653/10^10,6099682352/10^10⟩,⟨935226350/10^9,8047334683/10^10,5936362901/10^10⟩,
  ⟨745355373/10^9,6782329980/10^10,7348469230/10^10⟩]
attribute [irreducible] ordinaryRefs

def reference (i : Fin 6) (j : Fin 11) : Ref :=
  ordinaryRefs.getD (11*i.val+j.val) ⟨0,0,0⟩
def ordinaryIntercept (i : Fin 6) (j : Fin 11) : ℚ :=
  (B14.Leaf.actual.intercept i.val j.val:ℚ)/10^12

theorem references_valid : ∀ (i : Fin 6) (j : Fin 11),(reference i j).valid=true := by native_decide

set_option maxRecDepth 8192 in
theorem checked_ordinary : ∀ (i : Fin 6) (j : Fin 11),
    tree [reference i j] .ordinary (price j) (rate i) (ordinaryIntercept i j) 18 0 (2/3)=true := by native_decide

theorem ordinary_line (i : Fin 6) (j : Fin 11) {P v z δ w : ℝ}
    (range : δ∈Set.Icc (0:ℝ) (2/3)) (dom : Domain P v z δ (δ/2))
    (hw : w∈Set.Icc (0:ℝ) 1) (square : 4*w^2=z) :
    (ordinaryIntercept i j:ℝ)+(rate i:ℝ)*δ≤P*Real.sin δ/2-max (acute w (price j)) (obtuse w (price j)) := by
  exact tree_sound (by simp [references_valid]) (checked_ordinary i j) (by simpa using range) dom hw square

def uniformRef := ordinaryRefs.getD 66 ⟨0,0,0⟩

theorem checked_uniform :
    uniformRef.valid=true ∧ tree [uniformRef] .ordinary (19/50) (499/100) (-239/200) 18 0 (2/3)=true := by
  native_decide

theorem checked_caps :
    tree refs .ear (19/50) (499/100) (-203/100) 18 0 (2/3)=true ∧
    tree refs .long (19/50) (499/100) (-21/10) 18 0 (2/3)=true := by native_decide

end DiskCovering.N24.Lower.B16.CapIntervals
