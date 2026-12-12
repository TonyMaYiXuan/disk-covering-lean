module

public import DiskCovering.N28.Lower.Minimality.ThreeFanPrice
meta import DiskCovering.N28.Lower.Minimality.ThreeFanPrice

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Geometry.Basic (cross length vsub)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity DiskCovering.N28.Lower.Minimality.ThreeFan
open Classification.OwnerCycleRotation (shifted next_shift)
open scoped BigOperators

def rates (j : Fin 5) : ℚ × ℚ :=
  ![(139286/10000,267285/100000),(143735/10000,2858/1000),
    (25/2,26115/12500),(98943/10000,108662/100000),(11,14991/10000)] j
def t (j : Fin 5) := (rates j).1
def c (j : Fin 5) := (rates j).2
def u (j : Fin 11) : ℚ := ![577/1000,52/100,46/100,4/10,34/100,28/100,22/100,16/100,1/10,6/100,4/100] j
def b (j : Fin 11) := (1-3*(u j)^2)/(4*u j*(3-(u j)^2))
def capAngle : ℚ := 911/2000
def twoPi : ℚ := 6283184/1000000
def Aplus : ℚ := 3*(17320509/10000000)/4
def count (m : Fin 6) := m.val+1
def Pmin (m : Fin 6) (l : ℚ) := DiskCovering.N28.Lower.Minimality.ThreeFan.M^2+(129/10)*(max 0 (l-(m.val:ℚ)*capAngle))^2
def quarter (h : ℚ) := h/4-4*(h/12)^3
def cosHalf (h : ℚ) := 1-2*(quarter h)^2
def surround (m : Fin 6) (j : Fin 5) (h : ℚ) :=
  t j*(twoPi-h)-(16-(count m:ℚ))*c j
def inner (m : Fin 6) (j : Fin 11) (l h : ℚ) :=
  Pmin m l*(DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2)*cosHalf h+4*b j*(DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2))^2)-3/u j

def leaf (m : Fin 6) (l h : ℚ) : Bool := decide (
  (count m:ℚ)*capAngle<l ∨ (16-(count m:ℚ))*capAngle<twoPi-h ∨
  (0≤DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2) ∧ 36<4*Pmin m l*(DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2))^2) ∨
  (0≤DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2) ∧ 0≤cosHalf h ∧ ∃ i : Fin 5, ∃ j : Fin 11,
    (31-(count m:ℚ))*Aplus<surround m i h+inner m j l h))

def scan (m : Fin 6) : Nat → ℚ → ℚ → Bool
  | 0,l,h => leaf m l h
  | n+1,l,h => leaf m l h || (scan m n l ((l+h)/2) && scan m n ((l+h)/2) h)

private theorem valid : ∀ m,scan m 12 0 (213/100)=true := by native_decide

noncomputable section

theorem square_completion (j : Fin 11) (A P S D : Point) :
    faceArea A P S+faceArea A S D+(b j:ℝ)*sqDist A D≤
      (sqDist A P+sqDist P S+sqDist S D)/(4*(u j:ℝ)) := by
  let p := vsub P A
  let s := vsub S A
  let z := vsub D A
  let v : ℝ := u j
  let H := 3-v^2
  let B := (b j:ℝ)
  have v0 : 0<v := by fin_cases j <;> norm_num [u,v]
  have hh : 0<H := by fin_cases j <;> norm_num [H,v,u]
  have bEq : B = (1-3*v^2)/(4*v*H) := by
    dsimp only [B,b,v,H]
    push_cast
    rfl
  have bh : 4*v*H*B=1-3*v^2 := by
    rw [bEq]
    field_simp [v0.ne',hh.ne']
  let f := faceArea A P S+faceArea A S D
  let E := sqDist A P+sqDist P S+sqDist S D
  let x := sqDist A D
  have identity : 2*H*(E-4*v*f)-2*(1-3*v^2)*x =
      H*((2*p.1-s.1-v*s.2)^2+(2*p.2-s.2+v*s.1)^2)+
      ((H*s.1-2*(z.1+v*z.2))^2+(H*s.2-2*(z.2-v*z.1))^2) := by
    dsimp only [s,p,z,f,E,x,H,faceArea,cross,sqDist,vsub]; ring
  have nonneg : 0≤2*H*(E-4*v*f)-2*(1-3*v^2)*x := by
    rw [identity]
    positivity
  change f+B*x≤E/(4*v)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left (a:=2*H) _ (by positivity)
  nlinarith only [nonneg,congrArg (fun g : ℝ => 2*g*x) bh]

theorem local_area {A P S D : Point} (h1 : sqDist A P≤4) (h2 : sqDist P S≤4) (h3 : sqDist S D≤4)
    (j : Fin 11) :
    faceArea A P S+faceArea A S D≤3/(u j:ℝ)-(b j:ℝ)*sqDist A D := by
  have v0 : 0<(u j:ℝ) := by fin_cases j <;> norm_num [u]
  have q := square_completion j A P S D
  have H := (le_div_iff₀ (show 0<4*(u j:ℝ) by positivity)).mp q
  rw [le_sub_iff_add_le,le_div_iff₀ v0]
  linarith only [H,h1,h2,h3]

theorem quarter_upper {z : ℝ} (h0 : 0≤z) (h1 : z≤57/25) :
    Real.sin (z/4)≤z/4-4*(z/12)^3 := by
  let a := z/12
  have a0 : 0≤a := by dsimp [a]; positivity
  have a1 : a≤1/2 := by dsimp [a]; linarith only [h1]
  have s0 := Real.sin_nonneg_of_nonneg_of_le_pi a0 (by linarith [Real.pi_gt_three])
  have ss := Real.sin_le a0
  have lim : 0≤3-4*(a^2+a*Real.sin a+(Real.sin a)^2) := by
    have h := pow_le_pow_left₀ a0 a1 2
    have k := pow_le_pow_left₀ s0 (ss.trans a1) 2
    nlinarith only [h,k,sq_nonneg (a-Real.sin a)]
  have eq : z/4=3*a := by dsimp [a]; ring
  rw [eq,Real.sin_three_mul]
  change 3*Real.sin a-4*Real.sin a^3≤3*a-4*a^3
  nlinarith only [mul_nonneg (sub_nonneg.mpr ss) lim]

/-- The same two scaled endpoint norms, actual end chord, and signed
enclosed cut quadrilateral are retained in every interval row. -/
structure Actual (m : Fin 6) where
  gap : ℝ
  prod : ℝ
  chord : ℝ
  quad : ℝ
  rest : ℝ
  nonneg : 0≤gap
  short : gap≤213/100
  first : gap≤(count m:ℝ)*(capAngle:ℝ)
  last : 2*Real.pi-gap≤(16-(count m:ℝ))*(capAngle:ℝ)
  diameter : chord≤36
  length : (DiskCovering.N28.Lower.Minimality.ThreeFan.M:ℝ)^2+129/10*(max 0 (gap-(m.val:ℝ)*(capAngle:ℝ)))^2≤prod
  chordLower : 4*prod*Real.sin (gap/2)^2≤chord
  quadUpper (j : Fin 11) : quad≤3/(u j:ℝ)-(b j:ℝ)*chord
  outside (i : Fin 5) : (t i:ℝ)*(2*Real.pi-gap)-(16-(count m:ℝ))*(c i:ℝ)≤rest

private theorem actual_leaf {m : Fin 6} (D : Actual m) {l h : ℚ} (l0 : 0≤(l:ℝ)) (hh : (h:ℝ)≤213/100)
    (lo : (l:ℝ)≤D.gap) (hi : D.gap≤(h:ℝ)) (checked : leaf m l h=true) :
    (31-(count m:ℝ))*A < D.rest+D.prod*Real.sin D.gap/2-D.quad := by
  have m0 : (count m:ℝ)≤6 := by exact_mod_cast (show count m≤6 by unfold count; omega)
  have pi0 : (twoPi:ℝ)≤2*Real.pi := by norm_num [twoPi]; linarith only [Real.pi_gt_d6]
  have p : (Pmin m l:ℝ)≤D.prod := by
    apply le_trans _ D.length
    have castMax (x : ℚ) : ((max 0 x : ℚ):ℝ)=max 0 (x:ℝ) := by
      rcases le_total 0 x with h|h
      · simp only [max_eq_right h,max_eq_right (show (0:ℝ)≤x by exact_mod_cast h)]
      · simp only [max_eq_left h,Rat.cast_zero,max_eq_left (show (x:ℝ)≤0 by exact_mod_cast h)]
    simp only [Pmin,castMax,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,
      Rat.cast_sub,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat,add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left ..)
      (max_le_max_left _ (sub_le_sub_right lo _)) 2) (by norm_num)
  have p0 : 0≤(Pmin m l:ℝ) := by dsimp [Pmin]; push_cast; positivity
  have lower : (DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2):ℝ)≤Real.sin (D.gap/2) :=
    DiskCovering.N28.Lower.Minimality.ThreeFan.sine_at (by push_cast; linarith) (by push_cast; linarith) (by linarith only [D.short])
  have paid := of_decide_eq_true checked
  change _ ∨ _ ∨ _ ∨ _ at paid
  rcases paid with tooLong|tooShort|⟨positive,span⟩|⟨positive,cospos,i,j,ok⟩
  · have nq : (count m:ℝ)*(capAngle:ℝ)<l := by exact_mod_cast tooLong
    exact (not_lt_of_ge (lo.trans D.first) nq).elim
  · have nq : (16-(count m:ℝ))*(capAngle:ℝ)<(twoPi:ℝ)-h := by exact_mod_cast tooShort
    exfalso; linarith only [nq,pi0,hi,D.last]
  · have nonneg : (0:ℝ)≤(DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2):ℝ) := by exact_mod_cast positive
    have lhs := mul_le_mul p (pow_le_pow_left₀ nonneg lower 2) (sq_nonneg _) (p0.trans p)
    have nq : (36:ℝ)<4*(Pmin m l:ℝ)*(DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2):ℝ)^2 := by exact_mod_cast span
    exfalso; nlinarith only [nq,lhs,D.chordLower,D.diameter]
  · have nonneg : (0:ℝ)≤(DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2):ℝ) := by exact_mod_cast positive
    have cs0 : (0:ℝ)≤(cosHalf h:ℝ) := by exact_mod_cast cospos
    have hg0 : 0≤(h:ℝ) := D.nonneg.trans hi
    have ug : Real.sin (D.gap/4)≤(quarter h:ℝ) := by
      apply le_trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [D.nonneg,Real.pi_pos])
        (by linarith [Real.pi_gt_three,hh]) (show D.gap/4≤(h:ℝ)/4 by linarith only [hi]))
      simpa [quarter] using quarter_upper hg0 (by linarith only [hh])
    have sg0 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤D.gap/4 by linarith [D.nonneg])
      (by linarith [D.short,Real.pi_gt_three])
    have ch := Real.cos_two_mul (D.gap/4)
    rw [show 2*(D.gap/4)=D.gap/2 by ring] at ch
    have cLow : (cosHalf h:ℝ)≤Real.cos (D.gap/2) := by
      simp only [cosHalf,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_pow]
      nlinarith only [ch,Real.sin_sq_add_cos_sq (D.gap/4),pow_le_pow_left₀ sg0 ug 2]
    have both := mul_le_mul lower cLow cs0 (nonneg.trans lower)
    have sn := Real.sin_two_mul (D.gap/2)
    rw [show 2*(D.gap/2)=D.gap by ring] at sn
    have ss : (DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2):ℝ)*(cosHalf h:ℝ)≤Real.sin D.gap/2 := by linarith only [both,sn]
    have area := mul_le_mul p ss (mul_nonneg nonneg cs0) (p0.trans p)
    have lens := mul_le_mul p (pow_le_pow_left₀ nonneg lower 2) (sq_nonneg _) (p0.trans p)
    have lens' : 4*(Pmin m l:ℝ)*(DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2):ℝ)^2≤D.chord := by nlinarith only [lens,D.chordLower]
    have price := mul_le_mul_of_nonneg_left lens' (by fin_cases j <;> norm_num [b,u] : 0≤(b j:ℝ))
    have dt := mul_le_mul_of_nonneg_left (show (twoPi:ℝ)-h≤2*Real.pi-D.gap by linarith only [pi0,hi])
      (by fin_cases i <;> norm_num [t,rates] : 0≤(t i:ℝ))
    have cmp : ((31-(count m:ℚ))*Aplus:ℚ) < surround m i h+inner m j l h := ok
    have H : ((31-(count m:ℝ))*(Aplus:ℝ))<(t i:ℝ)*((twoPi:ℝ)-h)-(16-(count m:ℝ))*(c i:ℝ)+
        ((Pmin m l:ℝ)*((DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2):ℝ)*(cosHalf h:ℝ)+4*(b j:ℝ)*(DiskCovering.N28.Lower.Minimality.ThreeFan.L (l/2):ℝ)^2)-3/(u j:ℝ)) := by
      unfold surround inner at cmp
      exact_mod_cast cmp
    have ap : A≤(Aplus:ℝ) := by
      have h := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤17320509/10000000)).mpr
        (by norm_num : (3:ℝ)≤(17320509/10000000)^2)
      norm_num [A,Aplus]; linarith only [h]
    have top := mul_le_mul_of_nonneg_left ap (by linarith only [m0] : 0≤31-(count m:ℝ))
    nlinarith only [H,top,area,price,dt,D.quadUpper j,D.outside i]

theorem excluded {m : Fin 6} (D : Actual m) :
    (31-(count m:ℝ))*A < D.rest+D.prod*Real.sin D.gap/2-D.quad := by
  have aux (n : Nat) (l h : ℚ) (l0 : 0≤(l:ℝ)) (hh : (h:ℝ)≤213/100)
      (lo : (l:ℝ)≤D.gap) (hi : D.gap≤(h:ℝ)) (ok : scan m n l h=true) :
      (31-(count m:ℝ))*A < D.rest+D.prod*Real.sin D.gap/2-D.quad := by
    induction n generalizing l h with
    | zero => exact actual_leaf D l0 hh lo hi ok
    | succ n ih =>
      rcases Bool.or_eq_true_iff.mp ok with ok|both
      · exact actual_leaf D l0 hh lo hi ok
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
        have mid := le_total D.gap (((l+h)/2:ℚ):ℝ)
        rcases mid with hm|hm
        · exact ih _ _ l0 (by push_cast; linarith only [lo,hi,hh]) lo hm left
        · exact ih _ _ (by push_cast; linarith only [l0,lo,hi]) hh hm hi right
  exact aux 12 0 (213/100) (by norm_num) (by norm_num) (by simpa using D.nonneg)
    (by simpa using D.short) (valid m)

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
