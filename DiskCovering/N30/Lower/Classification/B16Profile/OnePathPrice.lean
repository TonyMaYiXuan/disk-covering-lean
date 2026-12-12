module

public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Bills
meta import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Bills

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B16.StarAngleSupport
noncomputable section

def tariff : B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.79,2.59,0.664⟩

theorem accepted : B17Profile.Switch.SeventeenProfile.check (t:=tariff) 22 true ⟨0,2048,0,2048⟩=true := by native_decide

theorem single_owner (x : ℝ) (hx : x∈Set.Icc 0 Real.pi) : faceSupport x-0.664*x≤0.687 := by
  linarith only [B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.664) (C:=0.687) (s:=-0.664) (cap:=0.687)
    (by norm_num) (by norm_num) (by native_decide) hx]

theorem single_deep (x : ℝ) (hx : x∈Set.Icc 0 Real.pi) : faceSupport x+0.6*x≤2.003 :=
  B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.6) (C:=2.003) (by norm_num) (by norm_num) (by native_decide) hx

theorem opposite_shell (x : ℝ) (hx : x∈Set.Icc 0 Real.pi) : faceSupport x-0.6*x≤0.739 := by
  linarith only [B17Profile.Path.SeventeenProfile.negative_price hx]

private theorem mixed_obtuse {a : ℝ} (ha : 0≤a) (_hi : a≤Real.pi/2) :
    2*Real.sin a+0.6*Real.pi-1.264*a≤2.535 := by
  by_cases lo : a≤0.88
  · linarith only [lo,Real.sin_le ha,Real.pi_lt_d6]
  by_cases upper : 1.072≤a
  · linarith only [upper,Real.sin_le_one a,Real.pi_lt_d6]
  have inc:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤a by linarith only [ha,Real.pi_pos])
    (show 1.072≤Real.pi/2 by linarith only [Real.pi_gt_d2]) (le_of_not_ge upper)
  have checked : Exact.Interval.RationalTrig.checkSinRadian (1072/1000) (-1) (879/1000)=true:=by native_decide
  have q:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ checked).2
  norm_num only [Rat.cast_ofNat,Rat.cast_div] at q
  linarith only [inc,q,le_of_not_ge lo,Real.pi_lt_d6]

theorem joint_at {p w C d : ℝ} (hp : 0≤p) (d0 : 0≤d) (d1 : d≤1)
    (acute : ∀ a∈Set.Icc 0 Real.pi, faceSupport a+((w-p)/2)*a≤C/2)
    (obtuse : ∀ a : ℝ,0≤a → a≤Real.pi/2 → 2*Real.sin a+w*Real.pi-(w+p)*a≤C) :
    chordCapacity w d+chordCapacity (-p) d≤C := by
  let a:=Real.arcsin d
  let t:=Real.sqrt (1-d^2)
  have low : 0≤a:=Real.arcsin_nonneg.mpr d0
  have high : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sine : Real.sin a=d:=Real.sin_arcsin (by linarith only [d0]) d1
  have cosine : Real.cos a=t:=Real.cos_arcsin _
  have pay:=acute a ⟨low,by linarith only [high,Real.pi_pos]⟩
  simp only [faceSupport,sine,cosine] at pay
  have up:=obtuse a low high
  rw [sine] at up
  have dt : 0≤d*t:=mul_nonneg d0 (Real.sqrt_nonneg _)
  change max (d*(1+t)+w*a) (d*(1-t)+w*(Real.pi-a))+
    max (d*(1+t)+(-p)*a) (d*(1-t)+(-p)*(Real.pi-a))≤C
  rw [max_eq_left (by nlinarith only [dt,mul_nonneg hp (show 0≤Real.pi-2*a by linarith only [high])] :
    d*(1-t)+(-p)*(Real.pi-a)≤d*(1+t)+(-p)*a),←max_add_add_right]
  exact max_le (by linarith only [pay]) (by linarith only [up])

theorem joint {w C d : ℝ} (d0 : 0≤d) (d1 : d≤1)
    (acute : ∀ a∈Set.Icc 0 Real.pi, faceSupport a+((w-0.664)/2)*a≤C/2)
    (obtuse : ∀ a : ℝ,0≤a → a≤Real.pi/2 → 2*Real.sin a+w*Real.pi-(w+0.664)*a≤C) :
    chordCapacity w d+chordCapacity (-0.664) d≤C :=
  joint_at (by norm_num) d0 d1 acute obtuse

theorem deep_pair {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0.6 d+chordCapacity (-0.664) d≤2.535 := by
  apply joint d0 d1
  · intro x hx
    exact B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.032) (C:=1.2675) (by norm_num) (by norm_num) (by native_decide) hx
  · intro a ha hi
    linarith only [mixed_obtuse ha hi]

theorem ear_pair {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0 d+chordCapacity (-0.664) d≤1.946 := by
  apply joint d0 d1
  · intro x hx
    exact B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.332) (C:=0.973) (by norm_num) (by norm_num) (by native_decide) hx
  · intro a ha hi
    by_cases h : a≤1
    · linarith only [Real.sin_le ha,h]
    · linarith only [Real.sin_le_one a,le_of_not_ge h]

theorem strict :
    16*(2.59:ℝ)+8*2.535+1.946+0.687+2.003+4*(0.6*Real.pi+0.739) <
      2*Real.pi*(9.79+0.664+3*0.6) := by linarith only [Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath
