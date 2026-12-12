module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Interpolation
public import DiskCovering.N30.Lower.B16.StarAngleSupport
public import DiskCovering.N30.Lower.Classification.B17Profile.ChordCapacity

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarChord
open B16.StarAngleSupport Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile K9.Shell.Ears.NinePath
noncomputable section

def fee (p x : ℝ) := faceSupport x+p*x
private theorem formula (p x : ℝ) :
    fee p x=2*K9.Shell.Ears.NinePath.Ring.part 0 0 (x/2)+K9.Shell.Ears.NinePath.Ring.part p 0 x:=by
  unfold fee faceSupport K9.Shell.Ears.NinePath.Ring.part
  rw [show 2*(x/2)=x by ring,show 2*x=x+x by ring,Real.sin_add]
  ring

/-- The bound on the complete arc is quadratic in the interval width, including
both acute and obtuse endpoint prices. -/
theorem interpolate (p l d z : ℝ) (z0 : 0≤z) (z1 : z≤1) :
    fee p (l+z*d)≤(1-z)*fee p l+z*fee p (l+d)+3*d^2/8:=by
  have a:=K9.Shell.Ears.NinePath.Ring.interpolate p 0 l d z z0 z1
  have b:=K9.Shell.Ears.NinePath.Ring.interpolate 0 0 (l/2) (d/2) z z0 z1
  simp only [abs_zero,add_zero,one_mul] at a b
  rw [show l/2+z*(d/2)=(l+z*d)/2 by ring,show l/2+d/2=(l+d)/2 by ring] at b
  simp only [formula]
  linarith only [a,b]

theorem endpoints (d p : ℝ) (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity p d=max (fee p (Real.arcsin d)) (fee p (Real.pi-Real.arcsin d)):=by
  unfold chordCapacity fee faceSupport
  rw [Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_arcsin (by linarith only [d0]) d1,Real.cos_arcsin]; ring_nf

theorem ceiling (p l u a cap : ℝ) (hl : l≤a) (hu : a≤u)
    (left : fee p l≤cap) (right : fee p u≤cap) : fee p a≤cap+3*(u-l)^2/8:=by
  by_cases eq:l=u
  · have hit:a=l:=by linarith only [eq,hl,hu]
    subst a;simpa [eq] using right
  · have pos:0<u-l:=sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) eq)
    let z:=(a-l)/(u-l)
    have z0:0≤z:=div_nonneg (sub_nonneg.mpr hl) pos.le
    have z1:z≤1:=(div_le_one pos).mpr (sub_le_sub_right hu _)
    have t:=interpolate p l (u-l) z z0 z1
    have same:l+z*(u-l)=a:=by dsimp [z];field_simp [pos.ne'];ring
    rw [same,show l+(u-l)=u by ring] at t
    have x:=mul_le_mul_of_nonneg_left left (sub_nonneg.mpr z1)
    have y:=mul_le_mul_of_nonneg_left right z0
    linarith only [t,x,y]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarChord
