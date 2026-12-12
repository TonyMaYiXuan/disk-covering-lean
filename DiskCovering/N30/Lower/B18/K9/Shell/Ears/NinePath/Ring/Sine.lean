module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ticks

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Sine

structure Sample where
  lo : ℤ
  hi : ℤ

def sample (j : ℕ) : Sample:=
  let r:=Exact.Interval.RationalTrig.sinRadianBounds ((j:ℚ)/512)
  ⟨⌊1000000*r.1⌋,⌈1000000*r.2⌉⟩

@[noinline] def table : Vector Sample 2050 :=Vector.ofFn (fun i=>sample i.val)

def read (i : ℕ) : Sample:=if h : i<2050 then table.get ⟨i,h⟩ else sample i

@[csimp] theorem read_sample : sample=read:=by
  funext i
  dsimp only [read];split
  · simp only [table,Exact.Certificate.FiniteTable.vector_get_ofFn]
  · rfl

def bounds (u : ℚ) : ℚ×ℚ:=
  if 0≤u ∧ u≤4 then
    let i:=⌊512*u⌋₊
    let p:=512*u-i
    let a:=sample i
    let b:=sample (i+1)
    (((1-p)*a.lo+p*b.lo-1)/1000000,((1-p)*a.hi+p*b.hi+1)/1000000)
  else (-1,1)

private theorem bary (l d p : ℝ) (p0 : 0≤p) (p1 : p≤1) :
    |Real.sin (l+p*d)-((1-p)*Real.sin l+p*Real.sin (l+d))|≤d^2/8:=by
  have upper (x : ℝ) : Real.sin (x+p*d)≤(1-p)*Real.sin x+p*Real.sin (x+d)+d^2/8:=by
    have I:=interpolate 0 0 (x/2) (d/2) p p0 p1
    simp only [part,zero_mul,zero_div,add_zero,abs_zero] at I
    rw [show 2*(x/2+p*(d/2))=x+p*d by ring,show 2*(x/2)=x by ring,
      show 2*(x/2+d/2)=x+d by ring] at I
    linarith only [I]
  have lower:=upper (l+Real.pi)
  rw [add_right_comm l Real.pi (p*d),add_right_comm l Real.pi d,Real.sin_add_pi,Real.sin_add_pi,Real.sin_add_pi] at lower
  rw [abs_le]
  constructor <;> linarith only [upper l,lower]

private theorem sound_sample (i : ℕ) (h : i≤2049) :
    ((sample i).lo:ℝ)≤1000000*Real.sin ((i:ℝ)/512) ∧
      1000000*Real.sin ((i:ℝ)/512)≤((sample i).hi:ℝ):=by
  let q : ℚ:=(i:ℚ)/512
  have hi : (i:ℚ)≤2049:=by exact_mod_cast h
  have hq : |q|≤7:=by dsimp only [q];rw [abs_of_nonneg (by positivity)];linarith only [hi]
  have S:=Exact.Interval.RationalTrig.sinRadian_enclosed q hq
  have lo:=Int.floor_le (1000000*(Exact.Interval.RationalTrig.sinRadianBounds q).1)
  have up:=Int.le_ceil (1000000*(Exact.Interval.RationalTrig.sinRadianBounds q).2)
  have L : ((sample i).lo:ℝ)≤(1000000:ℝ)*((Exact.Interval.RationalTrig.sinRadianBounds q).1:ℝ):=by exact_mod_cast lo
  have H : (1000000:ℝ)*((Exact.Interval.RationalTrig.sinRadianBounds q).2:ℝ)≤((sample i).hi:ℝ):=by exact_mod_cast up
  dsimp only [q] at S;push_cast at S
  exact ⟨L.trans (mul_le_mul_of_nonneg_left S.1 (by norm_num)),(mul_le_mul_of_nonneg_left S.2 (by norm_num : (0:ℝ)≤1000000)).trans H⟩

theorem sound (u : ℚ) : ((bounds u).1:ℝ)≤Real.sin u ∧ Real.sin u≤((bounds u).2:ℝ):=by
  by_cases h : 0≤u ∧ u≤4
  · let i:=⌊512*u⌋₊
    let p:=512*u-i
    have il : (i:ℚ)≤512*u:=Nat.floor_le (mul_nonneg (by norm_num) h.1)
    have iu : 512*u<(i:ℚ)+1:=Nat.lt_floor_add_one _
    have co : (i:ℚ)≤2048:=by linarith only [il,h.2]
    have hi : i≤2048:=by exact_mod_cast co
    have p0 : 0≤p:=sub_nonneg.mpr il
    have p1 : p≤1:=by dsimp only [p];linarith only [iu]
    have pa : (0:ℝ)≤(p:ℝ):=Rat.cast_nonneg.mpr p0
    have pb : 0≤1-(p:ℝ):=sub_nonneg.mpr (by exact_mod_cast p1)
    have interp:=abs_le.mp (bary ((i:ℝ)/512) (1/512) (p:ℝ) pa (by exact_mod_cast p1))
    have at_u : (i:ℝ)/512+(p:ℝ)*(1/512)=(u:ℝ):=by dsimp only [p];push_cast; ring
    rw [at_u,show (i:ℝ)/512+1/512=((i+1:ℕ):ℝ)/512 by push_cast; ring] at interp
    have a:=sound_sample i (by omega)
    have b:=sound_sample (i+1) (by omega)
    simp only [bounds,ite_eq_left h]
    change ((((1-p)*((sample i).lo:ℚ)+p*((sample (i+1)).lo:ℚ)-1)/1000000:ℚ):ℝ)≤Real.sin (u:ℝ) ∧
      Real.sin (u:ℝ)≤((((1-p)*((sample i).hi:ℚ)+p*((sample (i+1)).hi:ℚ)+1)/1000000:ℚ):ℝ)
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_left a.1 pb,mul_le_mul_of_nonneg_left b.1 pa,interp.1]
    · linarith only [mul_le_mul_of_nonneg_left a.2 pb,mul_le_mul_of_nonneg_left b.2 pa,interp.2]
  · simp only [bounds,ite_eq_right h,Rat.cast_neg,Rat.cast_one]
    exact ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Sine
