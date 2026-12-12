module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Footprint

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar

open TwoFan.Prices.Radial

structure Line where
  shift : ℚ
  half : ℚ
  slope : ℚ
  height : ℚ
deriving DecidableEq

def Line.atR (b : Line) (a : ℝ) := (b.height:ℝ)-(b.slope:ℝ)*a

def leaf (b : Line) (l r : ℚ) : Bool :=
  let h:=b.height-b.slope*r
  let t:=(Exact.Interval.RationalTrig.sinRadianBounds h).1
  let v:=Q*(Exact.Interval.RationalTrig.cosRadianBounds r).1-b.shift
  let z:=v*t-b.half
  let s:=max 0 (Exact.Interval.RationalTrig.sinRadianBounds l).1
  decide (0≤b.slope ∧ 0<b.half ∧ 0≤l ∧ r≤0.22 ∧
    0≤h ∧ b.height-b.slope*l≤1.57 ∧ 0<t ∧ 0≤s ∧ 0≤z ∧
    (1-(Q*s)^2)*t^2≤z^2)

def test (b : Line) : ℕ→ℚ→ℚ→Bool
  | 0,l,r=>leaf b l r
  | n+1,l,r=>leaf b l r || (test b n l ((l+r)/2) && test b n ((l+r)/2) r)

theorem leaf_sound {b : Line} {l r : ℚ} {a : ℝ} (yes : leaf b l r=true)
    (ha : (l:ℝ)≤a ∧ a≤(r:ℝ)) : halfChord b.shift b.half a≤b.atR a := by
  let H:=b.height-b.slope*r
  let t:=(Exact.Interval.RationalTrig.sinRadianBounds H).1
  let v:=Q*(Exact.Interval.RationalTrig.cosRadianBounds r).1-b.shift
  let z:=v*t-b.half
  let s:=max 0 (Exact.Interval.RationalTrig.sinRadianBounds l).1
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ 0≤H ∧ _ ∧ 0<t ∧ 0≤s ∧ 0≤z ∧ (1-(Q*s)^2)*t^2≤z^2)=true at yes
  obtain ⟨p0,k0,l0,r1,h0,h1,t0,s0,z0,paid⟩:=of_decide_eq_true yes
  have q0 : 0<(Q:ℝ):=by norm_num [Q]
  have kr : 0<(b.half:ℝ):=by exact_mod_cast k0
  have tr : 0<(t:ℝ):=by exact_mod_cast t0
  have sr : 0≤(s:ℝ):=by exact_mod_cast s0
  have zr : 0≤(z:ℝ):=by exact_mod_cast z0
  have hR : 0≤(H:ℝ):=by exact_mod_cast h0
  have lo : 0≤(l:ℝ):=by exact_mod_cast l0
  have hi : (r : ℝ) ≤ 0.22 := by
    have lift := (Rat.cast_le (K := ℝ)).mpr r1
    norm_num at lift ⊢
    exact lift
  have pm : 0≤(b.slope:ℝ):=by exact_mod_cast p0
  have atlo : (H:ℝ)≤b.atR a:=by
    dsimp [H,Line.atR]; push_cast
    linarith only [mul_le_mul_of_nonneg_left ha.2 pm]
  have athi : b.atR a≤1.57:=by
    have e : (b.height : ℝ) - (b.slope : ℝ) * (l : ℝ) ≤ 1.57 := by
      have lift := (Rat.cast_le (K := ℝ)).mpr h1
      push_cast at lift
      norm_num at lift ⊢
      exact lift
    dsimp [Line.atR]; linarith only [mul_le_mul_of_nonneg_left ha.1 pm,e]
  have trig : (t:ℝ)≤Real.sin (b.atR a):=by
    have bound : |H|≤7:=by
      have hr : |(H:ℝ)|≤7:=by rw [abs_of_nonneg hR]; linarith only [atlo,athi]
      exact_mod_cast hr
    exact (Exact.Interval.RationalTrig.sinRadian_enclosed H bound).1.trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hR,Real.pi_pos])
        (by linarith only [athi,Real.pi_gt_d6]) atlo)
  have sL : (s:ℝ)≤Real.sin a:=by
    have bound : |l|≤7:=by
      have z : |(l:ℝ)|≤7:=by rw [abs_of_nonneg lo]; linarith only [ha.1,ha.2,hi]
      exact_mod_cast z
    have sl:=(Exact.Interval.RationalTrig.sinRadian_enclosed l bound).1
    have inc:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤(l:ℝ) by linarith only [lo,Real.pi_pos])
      (show a≤Real.pi/2 by linarith only [ha.2,hi,Real.pi_gt_d6]) ha.1
    dsimp only [s]
    rw [Rat.cast_max,Rat.cast_zero]
    exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi (lo.trans ha.1) (by linarith only [ha.2,hi,Real.pi_gt_d6]))
      (sl.trans inc)
  have sq:=pow_le_pow_left₀ (mul_nonneg q0.le sr) (mul_le_mul_of_nonneg_left sL q0.le) 2
  have cL : (v:ℝ)≤(Q:ℝ)*Real.cos a-(b.shift:ℝ):=by
    have bound : |r|≤7:=by
      have t : |(r:ℝ)|≤7:=by rw [abs_of_nonneg ((lo.trans ha.1).trans ha.2)]; linarith only [hi]
      exact_mod_cast t
    have low:=(Exact.Interval.RationalTrig.cosRadian_enclosed r bound).1
    have mono:=Real.cos_le_cos_of_nonneg_of_le_pi (lo.trans ha.1) (by linarith only [hi,Real.pi_gt_d6]) ha.2
    dsimp only [v]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (low.trans mono) q0.le]
  have pe : (1-((Q:ℝ)*(s:ℝ))^2)*(t:ℝ)^2≤(z:ℝ)^2:=by exact_mod_cast paid
  have rad : Real.sqrt (1-((Q:ℝ)*Real.sin a)^2)≤(z:ℝ)/(t:ℝ):=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg zr tr.le,?_⟩
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos tr)]
    linarith only [pe,mul_le_mul_of_nonneg_right sq (sq_nonneg (t:ℝ))]
  have rT:=(le_div_iff₀ tr).mp rad
  have zz : (z:ℝ)=(v:ℝ)*(t:ℝ)-(b.half:ℝ):=by simp only [z,Rat.cast_sub,Rat.cast_mul]
  have bound : (b.half:ℝ)≤(radial a-(b.shift:ℝ))*(t:ℝ):=by
    unfold radial
    linarith only [rT,zz,mul_le_mul_of_nonneg_right cL tr.le]
  have rp : 0<radial a-(b.shift:ℝ):=pos_of_mul_pos_left (kr.trans_le bound) tr.le
  have sine : (b.half:ℝ)/(radial a-(b.shift:ℝ))≤Real.sin (b.atR a):=by
    exact ((div_le_iff₀ rp).mpr (by linarith only [bound])).trans trig
  apply (Real.arcsin_le_iff_le_sin
    (show (b.half:ℝ)/(radial a-(b.shift:ℝ))∈Set.Icc (-1:ℝ) 1 from
      ⟨by linarith only [div_nonneg kr.le rp.le],sine.trans (Real.sin_le_one _)⟩)
    ⟨by linarith only [atlo,hR,Real.pi_pos],by linarith only [athi,Real.pi_gt_d6]⟩).mpr
  exact sine

theorem sound (b : Line) (n : ℕ) {l r : ℚ} {a : ℝ} (h : test b n l r=true)
    (ha : (l:ℝ)≤a ∧ a≤(r:ℝ)) : halfChord b.shift b.half a≤b.atR a := by
  induction n generalizing l r with
  | zero=>exact leaf_sound h ha
  | succ n ih=>
    simp only [test,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨left,right⟩
    · exact leaf_sound h ha
    · by_cases w : a≤(((l+r)/2:ℚ):ℝ)
      · exact ih left ⟨ha.1,w⟩
      · exact ih right ⟨le_of_not_ge w,ha.2⟩

end DiskCovering.N30.Lower.Classification.EighteenEar
