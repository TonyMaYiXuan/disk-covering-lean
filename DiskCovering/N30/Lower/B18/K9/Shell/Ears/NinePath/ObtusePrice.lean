module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.PairLimits
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.PairLimits

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
noncomputable section

def leaf (l u : ℚ):Bool:=
  let s:=hiSin l u
  decide (|mid l u|≤7 ∧ |DiskCovering.N30.Lower.B18.TwoEars.Fan.mid (2*l) (2*u)|≤7 ∧
    s+hiSin (2*l) (2*u)/2+s^2+3.141593/4-l/2≤2.35 ∧ 2*s+3.141593/2-l≤2.35)

def tree : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>leaf l u
  | n+1,l,u=>leaf l u || (tree n l (mid l u) && tree n (mid l u) u)

theorem checked : tree 20 0 1.571=true:=by native_decide

private theorem arcs {a : ℝ} (lo : 0≤a) (hi : a≤Real.pi/2) :
    Real.sin a*(1+Real.cos a)+(Real.sin a)^2+Real.pi/4-a/2≤2.35 ∧
      2*Real.sin a+Real.pi/2-a≤2.35:=by
  let good:=Real.sin a*(1+Real.cos a)+(Real.sin a)^2+Real.pi/4-a/2≤2.35 ∧
    2*Real.sin a+Real.pi/2-a≤2.35
  have valid (l u : ℚ) (xl : (l:ℝ)≤a) (xu : a≤(u:ℝ)) (yes : leaf l u=true) : good:=by
    obtain ⟨m,n,c,d⟩:=of_decide_eq_true yes
    have s0:=Real.sin_nonneg_of_nonneg_of_le_pi lo (by linarith only [hi,Real.pi_pos])
    have s:=(enclosure l u m xl xu s0).2
    have s₂:=(enclosure (2*l) (2*u) n (a:=2*a) (by push_cast;linarith only [xl]) (by push_cast;linarith only [xu])
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [lo]) (by linarith only [hi]))).2
    rw [Real.sin_two_mul] at s₂
    have e : (((hiSin l u+hiSin (2*l) (2*u)/2+hiSin l u^2+3.141593/4-l/2:ℚ):ℝ)≤((2.35:ℚ):ℝ)):=by exact_mod_cast c
    have f : (((2*hiSin l u+3.141593/2-l:ℚ):ℝ)≤((2.35:ℚ):ℝ)):=by exact_mod_cast d
    push_cast at e f
    norm_num at e f
    exact ⟨by linarith only [s,s₂,pow_le_pow_left₀ s0 s 2,e,xl,Real.pi_lt_d6],
      by linarith only [s,f,xl,Real.pi_lt_d6]⟩
  have visit (k : ℕ) (l u : ℚ) (xl : (l:ℝ)≤a) (xu : a≤(u:ℝ)) (ok : tree k l u=true) : good:=by
    induction k generalizing l u with
    | zero=>exact valid l u xl xu ok
    | succ k ih=>
      simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at ok
      rcases ok with done|⟨left,right⟩
      · exact valid l u xl xu done
      rcases le_total a (mid l u:ℝ) with l|r
      · exact ih _ _ xl l left
      · exact ih _ _ r xu right
  exact visit 20 0 1.571 (by simpa using lo) (by norm_num;linarith only [hi,Real.pi_lt_d6]) checked

theorem joint {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    max (d^2+Real.pi/4) (d*(1-Real.sqrt (1-d^2))+(Real.pi-Real.arcsin d)/2)+chordCapacity (-(1/2)) d≤2.35:=by
  let a:=Real.arcsin d;let c:=Real.sqrt (1-d^2)
  have lo : 0≤a:=Real.arcsin_nonneg.mpr d0
  have hi : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  obtain ⟨l,r⟩:=arcs lo hi
  rw [show Real.sin a=d from Real.sin_arcsin (by linarith) d1,show Real.cos a=c from Real.cos_arcsin d] at l
  rw [show Real.sin a=d from Real.sin_arcsin (by linarith) d1] at r
  change max (d^2+Real.pi/4) (d*(1-c)+(Real.pi-a)/2)+max (d*(1+c)+(-(1/2))*a) (d*(1-c)+(-(1/2))*(Real.pi-a))≤2.35
  rw [max_eq_left (by linarith only [hi,mul_nonneg d0 (Real.sqrt_nonneg (1-d^2))] :
    d*(1-c)+(-(1/2))*(Real.pi-a)≤d*(1+c)+(-(1/2))*a),←max_add_add_right]
  exact max_le (by linarith only [l]) (by linarith only [r])

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
