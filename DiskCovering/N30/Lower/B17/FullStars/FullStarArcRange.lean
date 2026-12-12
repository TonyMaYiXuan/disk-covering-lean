module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarArcRange
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch

/-- A radius box bounds the squared owner chord. Recover its angular interval by
bisecting two monotone comparisons on the existing 32768-tick sine grid.
Soundness only uses the two final endpoint comparisons. -/
def bisect (loSide : Bool) (z:ℚ) : ℕ→ℕ→ℕ→ℕ
  | 0,l,u=>if loSide then l else u
  | n+1,l,u=>
    let m:=(l+u)/2
    let right:=if loSide then 4*(Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true m)^2<z else ¬(z<4*(Classification.B17Profile.Switch.SeventeenProfile.Grid.sinLoAt true m)^2)
    if right then bisect loSide z n m u else bisect loSide z n l m

def box (z Z:ℚ):DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.Box:=
  ⟨bisect true z 15 0 32768,bisect false Z 15 0 32768,0,32768⟩
def contains (z Z:ℚ) (r:DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.Box):Prop:=
  r.a≤32768 ∧ r.A≤32768 ∧ (r.a=0 ∨ (0≤Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true r.a ∧ 4*(Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true r.a)^2<z)) ∧
    (r.A=32768 ∨ Z<4*(Classification.B17Profile.Switch.SeventeenProfile.Grid.sinLoAt true r.A)^2)
instance (z Z:ℚ) (r:DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.Box):Decidable (contains z Z r):=by unfold contains;infer_instance

noncomputable section

theorem bound_of_box (P:Price) (pw:0<P.w) (pb:0≤P.b) {z Z:ℚ} {d:ℝ}
    (h0:0≤d) (h1:d≤1) (low:(z:ℝ)≤4*d^2) (high:4*d^2≤(Z:ℝ))
    (r:DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.Box) (valid:contains z Z r):DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound P d≤(cap P r:ℝ):=by
  let a:=Real.arcsin d
  have pos:0≤a:=Real.arcsin_nonneg.mpr h0
  have small:a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have arc:d=Real.sin a:=(Real.sin_arcsin (by linarith only [h0] : -1≤d) h1).symm
  have big:a≤(Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true 32768:ℝ):=by
    norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt];linarith only [small,Real.pi_lt_d6]
  obtain ⟨l,u,b,c⟩:=valid
  have lowA:(Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true r.a:ℝ)≤a:=by
    rcases b with eq|⟨_,sep⟩
    · simpa only [eq,Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt,Nat.cast_zero,mul_zero,Rat.cast_zero] using pos
    by_contra! h
    have hsin: d≤(Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true r.a:ℝ):=by
      rw [arc];exact (Classification.B17Profile.Switch.SeventeenProfile.Grid.enclosesAt true (l:=0) (by decide) l ⟨pos,small⟩
        (by simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using pos) h.le).2.1
    have a2:=pow_le_pow_left₀ h0 hsin 2
    have z':4*(Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true r.a:ℝ)^2<(z:ℝ):=by exact_mod_cast sep
    linarith only [a2,low,z']
  have highA:a≤(Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true r.A:ℝ):=by
    rcases c with eq|sep
    · simpa only [eq] using big
    by_contra! h
    have hsin: (Classification.B17Profile.Switch.SeventeenProfile.Grid.sinLoAt true r.A:ℝ)≤d:=by
      rw [arc];exact (Classification.B17Profile.Switch.SeventeenProfile.Grid.enclosesAt true u (u:=32768) (by decide) ⟨pos,small⟩ h.le big).1
    have a2:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (Classification.B17Profile.Switch.SeventeenProfile.Grid.sinLoAt_nonneg true _)) hsin 2
    have z':(Z:ℝ)<4*(Classification.B17Profile.Switch.SeventeenProfile.Grid.sinLoAt true r.A:ℝ)^2:=by exact_mod_cast sep
    linarith only [a2,high,z']
  exact (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.capacity_at ⟨pos,small⟩ arc P pw pb r l u lowA highA).1

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarArcRange
