module

public import DiskCovering.N29.Lower.B18.SharedData
public import DiskCovering.N29.Lower.B18.MarkedArea
public import DiskCovering.N29.Lower.Classification.TenInnerMass

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical

def ramp {K : Type*} [Field K] [LinearOrder K] (t : K) (i : Fin 42) : K :=
  max 0 (min 1 (50*(t-151/100)-i.val))
def drop (i : Fin 42) := knot i.castSucc-knot i.succ
def priceCurve (t : ℚ) := knot 0-∑ i,drop i*ramp t i
noncomputable def moving (t : ℝ) := (knot 0:ℝ)-∑ i,(drop i:ℝ)*ramp t i
noncomputable def mass (P : Prices) (t : ℝ) := ∑ k,(P.weight k:ℝ)*beta (radii k) t
noncomputable def markedMass (P : Prices) (flag : Prop) [Decidable flag] (t : ℝ) :=
  mass P t + (if flag then (P.lam:ℝ)*moving t else 0)

noncomputable section
theorem curve_cast (t : ℚ) : (priceCurve t:ℝ)=moving (t:ℝ) := by
  simp only [priceCurve,moving,ramp,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,Rat.cast_max,Rat.cast_min,
    Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]

theorem curve_antitone : Antitone moving := by
  intro s t h
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (valid.2.1 i))
  unfold ramp
  exact max_le_max le_rfl (min_le_min le_rfl (by gcongr))

theorem area_upper (j : Fin 6) : areaCost (rows j).k≤(areaBound (rows j):ℝ) := by
  let p := rows j
  obtain ⟨k0,k1,_,_,_,_,_,_,_,_,am,bm,_⟩ := valid.2.2 j
  have kp : (7:ℝ)≤p.k := by exact_mod_cast k0
  have pk : 0<(p.k:ℝ) := by linarith
  let x := 2*Real.pi/(p.k:ℝ)
  let m := (angle p:ℝ)
  have dm : |x-m|≤1/1000000 := by
    dsimp [x,m,angle]; push_cast
    rw [←sub_div,abs_div,abs_of_pos pk]
    apply (div_le_iff₀ pk).mpr
    rw [_root_.abs_le]
    constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6,kp]
  have d2 : |2*x-2*m|≤2/1000000 := by rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  have a := (Exact.Interval.RationalTrig.sinRadian_enclosed (angle p) am).2
  have b := (Exact.Interval.RationalTrig.sinRadian_enclosed (2*angle p) bm).2
  have mid : ((2*angle p:ℚ):ℝ)=2*m := by dsimp [m]; push_cast; rfl
  rw [mid] at b
  have G := (Real.abs_sin_sub_sin_le x m).trans dm
  have H := (Real.abs_sin_sub_sin_le (2*x) (2*m)).trans d2
  have tr : triangleValue x≤((Exact.Interval.RationalTrig.sinRadianBounds (angle p)).2:ℝ)+
      ((Exact.Interval.RationalTrig.sinRadianBounds (2*angle p)).2:ℝ)/2+2/1000000 := by
    have z := Real.sin_two_mul x
    dsimp [triangleValue]
    nlinarith only [a,b,(_root_.abs_le.mp G).2,(_root_.abs_le.mp H).2,z]
  have sqrt : Real.sqrt 3≤1732051/1000000 := by
    apply Real.sqrt_le_iff.mpr; constructor <;> norm_num
  have base : 3*Real.sqrt 3/4≤3*(1732051/1000000)/4 := by linarith
  change (p.k:ℝ)*triangleValue x+((10-p.k:ℕ):ℝ)*(3*Real.sqrt 3/4)≤(areaBound p:ℝ)
  unfold areaBound; push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left tr pk.le) (mul_le_mul_of_nonneg_left base (Nat.cast_nonneg _))

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
