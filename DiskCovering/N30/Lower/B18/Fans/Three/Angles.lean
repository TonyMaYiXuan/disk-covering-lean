module

public import DiskCovering.N30.Lower.B18.Fans.Three.Metric

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles
open K9.Shell.Ears.TwoEars.Fan TwoEars.Fan
open scoped Classical

structure Band where
  l : ℚ
  r : ℚ
  s : ℚ
  S : ℚ
  c : ℚ
  C : ℚ
  deriving Inhabited
def scale : ℕ:=1000000000
def down (a : ℚ) := (⌊a*(scale:ℚ)⌋:ℤ)/((scale:ℚ))
def up (a : ℚ) := (⌈a*(scale:ℚ)⌉:ℤ)/((scale:ℚ))
def band (l r : ℚ) : Band:=
  let m:=mid l r
  let e:=half l r
  let sin:=Exact.Interval.RationalTrig.sinRadianBounds m
  let cos:=Exact.Interval.RationalTrig.cosRadianBounds m
  ⟨l,r,down (max (-1) (sin.1-e)),up (min 1 (sin.2+e)),
    down (max (-1) (cos.1-e)),up (min 1 (cos.2+e))⟩

theorem down_le (a : ℚ) : down a≤a:=(div_le_iff₀ (by decide : 0<(scale:ℚ))).mpr (Int.floor_le _)
theorem le_up (a : ℚ) : a≤up a:=(le_div_iff₀ (by decide : 0<(scale:ℚ))).mpr (Int.le_ceil _)

structure Fits (b : Band) (θ : ℝ) : Prop where
  pl : (b.l:ℝ)≤θ
  ph : θ≤(b.r:ℝ)
  sl : (b.s:ℝ)≤Real.sin θ
  sh : Real.sin θ≤(b.S:ℝ)
  cl : (b.c:ℝ)≤Real.cos θ
  ch : Real.cos θ≤(b.C:ℝ)

theorem enclosed {l r : ℚ} {θ : ℝ} (valid : |mid l r|≤7) (lo : (l:ℝ)≤θ) (hi : θ≤(r:ℝ)) :
    Fits (band l r) θ:=by
  have d : |θ-(mid l r:ℝ)|≤(half l r:ℝ):=by
    dsimp only [mid,half];push_cast;rw [abs_le];constructor <;> linarith only [lo,hi]
  have sin:=abs_le.mp ((Real.abs_sin_sub_sin_le θ _).trans d)
  have cos:=abs_le.mp ((Real.abs_cos_sub_cos_le θ _).trans d)
  have ps:=Exact.Interval.RationalTrig.sinRadian_enclosed _ valid
  have pc:=Exact.Interval.RationalTrig.cosRadian_enclosed _ valid
  refine ⟨lo,hi,(Rat.cast_le.mpr (down_le _)).trans ?_,le_trans ?_ (Rat.cast_le.mpr (le_up _)),
    (Rat.cast_le.mpr (down_le _)).trans ?_,le_trans ?_ (Rat.cast_le.mpr (le_up _))⟩
  · push_cast;exact max_le (Real.neg_one_le_sin _) (by linarith only [sin.1,ps.1])
  · push_cast;exact le_min (Real.sin_le_one _) (by linarith only [sin.2,ps.2])
  · push_cast;exact max_le (Real.neg_one_le_cos _) (by linarith only [cos.1,pc.1])
  · push_cast;exact le_min (Real.cos_le_one _) (by linarith only [cos.2,pc.2])

def lowerZ (price : ℚ) (b : Band) (N : ℚ):=if 0<b.S then max 0 ((2*N-2*price*b.r)/b.S) else 0
def upperZ (price : ℚ) (b : Band) (a H N : ℚ):=
  min (if b.S<0 then min 4 ((2*price*b.r-2*N)/(-b.S)) else 4)
    (min (if b.C<1 then (2*a^2)/(1-b.C) else 4)
      (if 0<b.s then (2*a*H)/b.s else 4))
def pays (price : ℚ) (b : Band) (a A H N : ℚ) :=
  let L:=lowerZ price b N
  let U:=upperZ price b A H N
  decide (2*max 0 b.S+price*b.r≤N ∨ A*H+price*b.r≤N ∨ U<L ∨
    max (Four.B18Actual.FourFanPrice.curve b.c L) (Four.B18Actual.FourFanPrice.curve b.c U)<4*a^2)

noncomputable section

structure Geometry (a z h θ : ℝ) : Prop where
  pos : 0≤a
  nonneg : 0≤z
  four : z≤4
  height : 2*a*h=z*Real.sin θ
  low : 2*z*(1-Real.cos θ)≤4*a^2
  high : 4*a^2≤Four.B18Actual.FourFanPrice.curve (Real.cos θ) z

theorem paid {price : ℚ} (price0 : 0≤price) {b : Band} {a A H N : ℚ} {r z h θ : ℝ} (G : Geometry r z h θ)
    (B : Fits b θ) (al : 0≤a) (rl : (a:ℝ)≤r) (ru : r≤(A:ℝ)) (hh : h≤(H:ℝ)) (H0 : 0≤H)
    (ok : pays price b a A H N=true) : r*h+(price:ℝ)*θ≤(N:ℝ):=by
  by_contra! bad
  have cap : r*h≤(A:ℝ)*(H:ℝ):=(mul_le_mul_of_nonneg_left hh G.pos).trans
    (mul_le_mul_of_nonneg_right ru (Rat.cast_nonneg.mpr H0))
  have billAngle:=mul_le_mul_of_nonneg_left B.ph (Rat.cast_nonneg.mpr price0)
  have loss : 2*(N:ℝ)<z*(b.S:ℝ)+2*(price:ℝ)*(b.r:ℝ):=by
    linarith only [bad,G.height,mul_le_mul_of_nonneg_left B.sh G.nonneg,billAngle]
  have LL : (lowerZ price b N:ℝ)≤z:=by
    by_cases p:0<b.S
    · have pr : (0:ℝ)<(b.S:ℝ):=Rat.cast_pos.mpr p
      simp only [lowerZ,ite_eq_left p,Rat.cast_max,Rat.cast_zero,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
      exact max_le G.nonneg ((div_le_iff₀ pr).mpr (by linarith only [loss]))
    · simpa [lowerZ,p] using G.nonneg
  have UU : z≤(upperZ price b A H N:ℝ):=by
    unfold upperZ;push_cast
    apply le_min
    · by_cases p:b.S<0
      · simp only [ite_eq_left p,Rat.cast_min,Rat.cast_ofNat,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_neg]
        exact le_min G.four ((le_div_iff₀ (neg_pos.mpr (show (b.S:ℝ)<0 by exact_mod_cast p))).mpr (by linarith only [loss]))
      · simpa [p] using G.four
    apply le_min
    · by_cases p:b.C<1
      · have p' : (b.C:ℝ)<1:=by exact_mod_cast p
        simp only [ite_eq_left p,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]
        apply (le_div_iff₀ (sub_pos.mpr p')).mpr
        nlinarith only [G.low,mul_le_mul_of_nonneg_left B.ch G.nonneg,pow_le_pow_left₀ G.pos ru 2]
      · simpa [p] using G.four
    · by_cases p:0<b.s
      · simp only [ite_eq_left p,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
        apply (le_div_iff₀ (Rat.cast_pos.mpr p)).mpr
        nlinarith only [cap,G.height,mul_le_mul_of_nonneg_left B.sl G.nonneg]
      · simpa [p] using G.four
  rcases of_decide_eq_true ok with amount|short|empty|endpoints
  · have up1:=mul_le_mul_of_nonneg_left (le_max_right 0 (b.S:ℝ)) G.nonneg
    have up2:=mul_le_mul_of_nonneg_right G.four (le_max_left 0 (b.S:ℝ))
    have bill : 2*max 0 (b.S:ℝ)+(price:ℝ)*(b.r:ℝ)≤(N:ℝ):=by exact_mod_cast amount
    linarith only [up1,up2,bill,loss]
  · have bill : (A:ℝ)*H+(price:ℝ)*(b.r:ℝ)≤N:=by exact_mod_cast short
    linarith only [bill,bad,cap,billAngle]
  · exact (not_lt_of_ge (LL.trans UU)) (by exact_mod_cast empty)
  · have cut : max (Four.B18Actual.FourFanPrice.curve (b.c:ℝ) (lowerZ price b N:ℝ)) (Four.B18Actual.FourFanPrice.curve (b.c:ℝ) (upperZ price b A H N:ℝ))<4*(a:ℝ)^2:=by
      dsimp only [Four.B18Actual.FourFanPrice.curve] at endpoints ⊢;exact_mod_cast endpoints
    have need : 4*(a:ℝ)^2≤Four.B18Actual.FourFanPrice.curve (b.c:ℝ) z:=by
      have upper:=G.high
      dsimp only [Four.B18Actual.FourFanPrice.curve] at upper ⊢
      nlinarith only [upper,pow_le_pow_left₀ (Rat.cast_nonneg.mpr al) rl 2,mul_le_mul_of_nonneg_left B.cl G.nonneg]
    exact (not_lt_of_ge (need.trans (Four.B18Actual.FourFanPrice.ends LL UU))) cut

end

inductive Tree where
  | leaf (b : Band)
  | branch (b : Band) (left right : Tree)
def build : ℕ→ℚ→ℚ→Tree
  | 0,l,r=>.leaf (band l r)
  | k+1,l,r=>.branch (band l r) (build k l (mid l r)) (build k (mid l r) r)
def test (price a A H N : ℚ) : Tree→Bool
  | .leaf b=>pays price b a A H N
  | .branch b l r=>pays price b a A H N || (test price a A H N l && test price a A H N r)

theorem sound {price a A H N : ℚ} (price0 : 0≤price) {r z h θ : ℝ} (G : Geometry r z h θ) (al : 0≤a) (rl : (a:ℝ)≤r)
    (ru : r≤(A:ℝ)) (hh : h≤(H:ℝ)) (H0 : 0≤H) (t0 : 0≤θ) (tu : θ≤2*Real.pi)
    (k : ℕ) (ok : test price a A H N (build k 0 6.2832)=true) : r*h+(price:ℝ)*θ≤(N:ℝ):=by
  have domain (l u : ℚ) (l0 : 0≤l) (u7 : u≤7) (lo : (l:ℝ)≤θ) (hi : θ≤(u:ℝ)) :
      l≤mid l u ∧ mid l u≤u ∧ |mid l u|≤7:=by
    have le : l≤u:=Rat.cast_le.mp (lo.trans hi)
    have ml : l≤mid l u:=by dsimp [mid];linarith
    have mu : mid l u≤u:=by dsimp [mid];linarith
    exact ⟨ml,mu,by rw [abs_of_nonneg (l0.trans ml)];exact mu.trans u7⟩
  have visit (n : ℕ) (l u : ℚ) (l0 : 0≤l) (u7 : u≤7) (lo : (l:ℝ)≤θ) (hi : θ≤(u:ℝ))
      (accept : test price a A H N (build n l u)=true) : r*h+(price:ℝ)*θ≤(N:ℝ):=by
    induction n generalizing l u with
    | zero=>exact paid price0 G (enclosed (domain l u l0 u7 lo hi).2.2 lo hi) al rl ru hh H0 accept
    | succ n ih=>
      obtain ⟨ml,mu,dom⟩:=domain l u l0 u7 lo hi
      rcases Bool.or_eq_true_iff.mp accept with yes|both
      · exact paid price0 G (enclosed dom lo hi) al rl ru hh H0 yes
      obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp both
      rcases le_total θ (mid l u:ℝ) with z|z
      · exact ih l (mid l u) l0 (mu.trans u7) lo z left
      · exact ih (mid l u) u (l0.trans ml) u7 z hi right
  exact visit _ _ _ (by decide) (by norm_num) (by simpa using t0) (by norm_num; linarith only [tu,Real.pi_lt_d6]) ok

end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles
