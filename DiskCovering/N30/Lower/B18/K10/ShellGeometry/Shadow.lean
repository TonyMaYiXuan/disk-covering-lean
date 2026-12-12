module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Projection
public import DiskCovering.N30.Lower.B18.K10.Ears.Box

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellShadow
open K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellProjection

def cosine (a : ℚ):=1-2*(K9.Shell.Ears.NinePath.Ring.Boundary.lo (a/2))^2
def limit (w l a : ℚ):=decide (0<w ∧ w≤l ∧ 0≤a ∧ a≤0.6 ∧ 2*l*w*cosine a≤l^2+w^2-1)
def bisect (w l : ℚ) : Nat→ℚ→ℚ→ℚ
  | 0,_,b=>b
  | n+1,a,b=>let m:=(a+b)/2
              if limit w l m then bisect w l n a m else bisect w l n m b
def upper (w l : ℚ) :=
  let a:=bisect w l 16 0 0.6
  if limit w l a then a else 3.141593

noncomputable section
theorem bound {w l : ℚ} {x : ℝ} (lo : (l:ℝ)≤x) :
    Proof.Obstruction.TwoCircleObstruction.halfAngle w x≤(upper w l:ℝ):=by
  unfold upper
  set b:=bisect w l 16 0 0.6
  by_cases accepted : limit w l b = true
  · rw [ite_eq_left accepted]
    obtain ⟨w0,pos,a0,a1,price⟩:=of_decide_eq_true accepted
    have wpos : (0:ℝ)<w:=Rat.cast_pos.mpr w0
    have hl : (w:ℝ)≤l:=Rat.cast_le.mpr pos
    have b0 : (0:ℝ)≤b:=Rat.cast_nonneg.mpr a0
    have b1 : (b:ℝ)≤0.6:=by
      have h := Rat.cast_le (K := ℝ).mpr a1
      push_cast at h
      norm_num at h ⊢
      exact h
    have low:=K9.Shell.Ears.NinePath.Ring.Boundary.lower (b/2) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by push_cast;linarith only [b0]) (by push_cast;linarith only [b1,Real.pi_gt_d6]))
    have sm:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _) : 0≤(K9.Shell.Ears.NinePath.Ring.Boundary.lo (b/2):ℝ)) low 2
    push_cast at sm
    have trig : Real.cos (b:ℝ)≤(cosine b:ℝ):=by
      have ct:=Real.cos_two_mul ((b:ℝ)/2)
      rw [show 2*((b:ℝ)/2)=b by ring] at ct
      unfold cosine;push_cast
      nlinarith only [sm,ct,Real.sin_sq_add_cos_sq ((b:ℝ)/2)]
    have ct : (cosine b:ℝ)≤1:=by unfold cosine;push_cast;nlinarith only [sq_nonneg (K9.Shell.Ears.NinePath.Ring.Boundary.lo (b/2):ℝ)]
    have value : 2*(l:ℝ)*(w:ℝ)*(cosine b:ℝ)≤(l:ℝ)^2+(w:ℝ)^2-1:=by exact_mod_cast price
    have inc:=mul_nonneg (sub_nonneg.mpr lo) (show 0≤x+(l:ℝ)-2*w*(cosine b:ℝ) by
      linarith only [hl,lo,mul_le_mul_of_nonneg_left ct wpos.le])
    have x0 : 0<x:=wpos.trans_le (hl.trans lo)
    have test : Real.cos (b:ℝ)≤(x^2+(w:ℝ)^2-1)/(2*x*w):=by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [value,inc,mul_le_mul_of_nonneg_left trig (by positivity : 0≤2*x*(w:ℝ))]
    have xπ : (b:ℝ)≤Real.pi:=by linarith only [b1,Real.pi_gt_d6]
    exact (Real.arccos_le_arccos test).trans_eq (Real.arccos_cos b0 xπ)
  · rw [ite_eq_right accepted]
    exact (Real.arccos_le_pi _).trans (by norm_num;linarith only [Real.pi_lt_d6])

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellShadow
