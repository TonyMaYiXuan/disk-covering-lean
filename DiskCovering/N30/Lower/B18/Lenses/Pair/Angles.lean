module

public import DiskCovering.N30.Lower.B18.Lenses.Pair.Geometry
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Lenses.Pair.B18Actual.PairLens
open Root (radius)

structure Quote where
  aperture : ℚ
  direction : ℚ
  probe : Probe

def Quote.check (a : Quote) :=
  let t:=a.aperture
  let d:=a.direction
  checked a.probe && decide (0≤t ∧ t≤1/4 ∧ 0≤d ∧ d≤1/4 ∧
    a.probe.sLo≤max 0 (Exact.Interval.RationalTrig.sinTurnBounds t).1 ∧ a.probe.cLo≤max 0 (Exact.Interval.RationalTrig.cosTurnBounds t).1 ∧
    a.probe.qLo≤max 0 (Exact.Interval.RationalTrig.sinTurnBounds d).1 ∧ min 1 (Exact.Interval.RationalTrig.cosTurnBounds d).2≤a.probe.bHi ∧
    a.probe.sumLo≤max 0 (Exact.Interval.RationalTrig.sinTurnBounds (t+d)).1)

structure Ready where
  value : Quote
  paid : value.check=true

noncomputable section
private theorem quadrant {u v : ℝ} (lo : 0≤u) (order : u≤v) (hi : v≤1/4) :
    0≤sine u ∧ 0≤cosine v ∧ sine u≤sine v ∧ cosine v≤cosine u := by
  have raw : 0≤2*Real.pi*u:=mul_nonneg (by positivity) lo
  have ord:=mul_le_mul_of_nonneg_left order (show 0≤2*Real.pi by positivity)
  have bound : 2*Real.pi*v≤Real.pi/2:=by nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hi)]
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi raw (by linarith [Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],bound⟩,
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) bound ord,
    Real.cos_le_cos_of_nonneg_of_le_pi raw (by linarith [Real.pi_pos]) ord⟩

theorem Quote.sound (a : Quote) (ok : a.check=true) {x y t d : ℝ}
    (tlo : (a.aperture:ℝ)≤t) (thi : t≤1/4)
    (dlo : (a.direction:ℝ)≤d) (dhi : d≤1/4)
    (I : Inside x y (cosine t) (sine t) a.probe.radius) : (a.probe.lower:ℝ)≤sine d*x+cosine d*y := by
  obtain ⟨verified,data⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨t0,t1,d0,d1,sl,cl,ql,bu,joined⟩:=of_decide_eq_true data
  have at0: (0:ℝ)≤a.aperture:=by exact_mod_cast t0
  have ad0: (0:ℝ)≤a.direction:=by exact_mod_cast d0
  have A:=quadrant at0 tlo thi
  have B:=quadrant ad0 dlo dhi
  have T:=quadrant at0 (le_refl _) (tlo.trans thi)
  have D:=quadrant ad0 (le_refl _) (dlo.trans dhi)
  have s:=Exact.Interval.RationalTrig.sinTurn_enclosed a.aperture ⟨t0,by linarith⟩
  have c:=Exact.Interval.RationalTrig.cosTurn_enclosed a.aperture ⟨t0,by linarith⟩
  have q:=Exact.Interval.RationalTrig.sinTurn_enclosed a.direction ⟨d0,by linarith⟩
  have b:=Exact.Interval.RationalTrig.cosTurn_enclosed a.direction ⟨d0,by linarith⟩
  have both:=Exact.Interval.RationalTrig.sinTurn_enclosed (a.aperture+a.direction) ⟨by linarith,by linarith⟩
  have sp : 0≤Real.sin (2*Real.pi*((a.aperture+a.direction:ℚ):ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · rw [Rat.cast_add]
      exact mul_nonneg (by positivity) (add_nonneg at0 ad0)
    · push_cast
      have ra : (a.aperture:ℝ)≤1/4:=tlo.trans thi
      have rd : (a.direction:ℝ)≤1/4:=dlo.trans dhi
      nlinarith only [mul_nonneg Real.pi_pos.le (show 0≤1/2-((a.aperture:ℝ)+a.direction) by linarith)]
  have sum : (a.probe.sumLo:ℝ)≤cosine a.aperture*sine a.direction+sine a.aperture*cosine a.direction:=by
    have low : (a.probe.sumLo:ℝ)≤Real.sin (2*Real.pi*((a.aperture+a.direction:ℚ):ℝ)) :=
      (show (a.probe.sumLo:ℝ)≤max 0 ((Exact.Interval.RationalTrig.sinTurnBounds (a.aperture+a.direction)).1:ℝ) by exact_mod_cast joined).trans (max_le sp both.1)
    rw [Rat.cast_add,mul_add,Real.sin_add] at low
    dsimp only [sine,cosine]
    linarith only [low]
  exact on_box a.probe verified I A.2.1 (Real.cos_sq_add_sin_sq _)
    A.2.2.2 A.2.2.1 B.2.2.1 B.2.2.2 B.2.1 T.2.1 T.1 D.1 D.2.1
    (Real.cos_sq_add_sin_sq _) (Real.sin_sq_add_cos_sq _)
    ((show (a.probe.sLo:ℝ)≤max 0 ((Exact.Interval.RationalTrig.sinTurnBounds a.aperture).1:ℝ) by exact_mod_cast sl).trans (max_le T.1 s.1))
    ((show (a.probe.cLo:ℝ)≤max 0 ((Exact.Interval.RationalTrig.cosTurnBounds a.aperture).1:ℝ) by exact_mod_cast cl).trans (max_le T.2.1 c.1))
    ((show (a.probe.qLo:ℝ)≤max 0 ((Exact.Interval.RationalTrig.sinTurnBounds a.direction).1:ℝ) by exact_mod_cast ql).trans (max_le D.1 q.1))
    ((le_min (Real.cos_le_one _) b.2).trans (show min 1 ((Exact.Interval.RationalTrig.cosTurnBounds a.direction).2:ℝ)≤a.probe.bHi by exact_mod_cast bu)) sum

end
end DiskCovering.N30.Lower.B18.Lenses.Pair.B18Actual.PairLens
