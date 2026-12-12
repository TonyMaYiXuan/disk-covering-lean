module

public import DiskCovering.N30.Lower.B18.K10.Ears.ArcPrice
public import DiskCovering.N30.Lower.B18.K10.Ears.Radius
public import DiskCovering.N30.Lower.B18.Fans.Three.WitnessCell

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox
open Root (upperRadiusQ)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath K9.Shell.Ears.TwoEars.Fan TwoEars.Fan DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius
open DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance K9.Shell.Ears.NinePath.Ring

def sqLow (u : ℚ) := (Classification.B17Profile.Switch.SeventeenProfile.q-1)^2+4*Classification.B17Profile.Switch.SeventeenProfile.q*(K9.Shell.Ears.NinePath.Ring.Boundary.lo (u/2))^2
def sqHigh (u : ℚ) := (Classification.B17Profile.Switch.SeventeenProfile.q-1)^2+4*Classification.B17Profile.Switch.SeventeenProfile.q*(K9.Shell.Ears.NinePath.Ring.Boundary.hi (u/2))^2
def low (u : ℚ) := max (Classification.B17Profile.Switch.SeventeenProfile.q-1) (Fans.Three.B18Actual.ThreeFanWitnessCell.lowerRoot (sqLow u))
def high (u : ℚ) := min Classification.B17Profile.Switch.SeventeenProfile.q (Fans.Three.B18Actual.ThreeFanBounds.root (sqHigh u))

def image (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) : K9.Shell.Ears.TwoEars.Fan.Double.Box := ⟨low r.x,high r.X,low r.y,high r.Y,r.t,r.T⟩
def curve : K9.Shell.Ears.NinePath.Ring.Boundary.Price:=⟨7.85,0,0,0,0⟩
def footCap (c : Bool) (b : K9.Shell.Ears.TwoEars.Fan.Double.Box) :=
  span b.x b.X 3+span b.y b.Y 3+(if c then 0.44 else 0)

noncomputable section
theorem lower_bound (v : ℚ) {r : ℝ} (pos : 0≤r) (v2 : (v:ℝ)≤r^2) :
    (Fans.Three.B18Actual.ThreeFanWitnessCell.lowerRoot v:ℝ)≤r:=by
  unfold Fans.Three.B18Actual.ThreeFanWitnessCell.lowerRoot
  dsimp only
  split
  next h=>
    apply (sq_le_sq₀ (by positivity) pos).mp
    apply LE.le.trans _ v2
    exact_mod_cast h
  next _=>simpa using pos

theorem radius {x : ℝ} {l u : ℚ} (r0:(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤x) (r1:x≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ))
    (l0 : 0≤l) (u1:u≤2) (lo:(l:ℝ)≤coordinate x) (hi:coordinate x≤(u:ℝ)) :
    (low l:ℝ)≤x ∧ x≤(high u:ℝ):=by
  have A:=original r0 r1
  let a:=coordinate x
  have lz : (0:ℝ)≤(l:ℝ):=Rat.cast_nonneg.mpr l0
  have uz:(u:ℝ)≤2:=by exact_mod_cast u1
  have a0 : 0≤a:=A.1
  have ap : a≤Real.pi/2:=A.2.1
  have q0 : 1≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have x0 : 0≤x:=by linarith only [q0,r0]
  have c : Real.cos a=1-2*(Real.sin (a/2))^2:=by
    calc
      Real.cos a=2*(Real.cos (a/2))^2-1:=by
        simpa only [show 2*(a/2)=a by ring] using Real.cos_two_mul (a/2)
      _=1-2*(Real.sin (a/2))^2:=by nlinarith only [Real.sin_sq_add_cos_sq (a/2)]
  have cs:=A.2.2
  change x^2=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2+1-2*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*Real.cos a at cs
  rw [c] at cs
  have lm:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [lz,Real.pi_pos] : -(Real.pi/2)≤(l:ℝ)/2)
    (by linarith only [ap,Real.pi_pos] : a/2≤Real.pi/2) (by linarith only [lo] : (l:ℝ)/2≤a/2)
  have um:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [a0,Real.pi_pos] : -(Real.pi/2)≤a/2)
    (by linarith only [uz,Real.pi_gt_d6] : (u:ℝ)/2≤Real.pi/2) (by linarith only [hi] : a/2≤(u:ℝ)/2)
  have lp:=K9.Shell.Ears.NinePath.Ring.Boundary.lower (l/2) (Real.sin_nonneg_of_nonneg_of_le_pi
    (by push_cast;linarith only [lz]) (by push_cast;linarith only [lo,ap,Real.pi_pos]))
  have hp:=K9.Shell.Ears.NinePath.Ring.Boundary.upper (u/2)
  push_cast at lp hp
  have Ll:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _) : 0≤(K9.Shell.Ears.NinePath.Ring.Boundary.lo (l/2):ℝ)) (lp.trans lm) 2
  have Hh:=pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [a0] : 0≤a/2)
    (by linarith only [ap,Real.pi_pos])) (um.trans hp) 2
  have bot : (sqLow l:ℝ)≤x^2:=by
    dsimp only [sqLow];push_cast
    nlinarith only [cs,mul_le_mul_of_nonneg_left Ll (by linarith only [q0] : 0≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ))]
  have top : x^2≤(sqHigh u:ℝ):=by
    dsimp only [sqHigh];push_cast
    nlinarith only [cs,mul_le_mul_of_nonneg_left Hh (by linarith only [q0] : 0≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ))]
  have h:=Fans.Three.B18Actual.ThreeFanBounds.root_upper top
  rw [Real.sqrt_sq x0] at h
  simp only [low,high,Rat.cast_max,Rat.cast_min,Rat.cast_sub,Rat.cast_one,max_le_iff,le_min_iff]
  exact ⟨⟨r0,lower_bound _ x0 bot⟩,r1,h⟩

theorem measured {cut : Bool} {g a b V d x y : ℝ} (e : Edge cut g a b V d x y) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box)
    (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r (coordinate x) (coordinate y) g)
    (lx : 0≤r.x) (ux : r.X≤2) (ly : 0≤r.y) (uy : r.Y≤2) : K9.Shell.Ears.TwoEars.Fan.Double.Fits (image r) x y g:=
  ⟨radius e.xrange.1 e.xrange.2 lx ux fit.1.1 fit.1.2,
   radius e.yrange.1 e.yrange.2 ly uy fit.2.1.1 fit.2.1.2,fit.2.2⟩

theorem foot_bound {cut : Bool} {g x y : ℝ} (r : K9.Shell.Ears.TwoEars.Fan.Double.Box)
    (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r x y g) (lx : 0<r.x) (hx : r.X≤Classification.B17Profile.Switch.SeventeenProfile.q) (ly : 0<r.y) (hy : r.Y≤Classification.B17Profile.Switch.SeventeenProfile.q)
    (F : ∃t u : ℝ,Foot x t ∧ Foot y u ∧ g≤t+u+(if cut then 0.44 else 0)) :
    g≤(footCap cut r:ℝ):=by
  obtain ⟨t,u,T,U,G⟩:=F
  have L:=physical_span T lx fit.1.1 fit.1.2 hx 3
  have H:=physical_span U ly fit.2.1.1 fit.2.1.2 hy 3
  cases cut
  · simp only [footCap, Bool.false_eq_true, ↓reduceIte, add_zero] at G ⊢
    push_cast; linarith only [L, H, G]
  · simp only [footCap, ↓reduceIte] at G ⊢
    push_cast; norm_num at G ⊢; linarith only [L, H, G]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox
