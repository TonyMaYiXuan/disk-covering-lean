module

public import DiskCovering.N29.Lower.B15.Star
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.N29.Lower.B15.Star

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan

def ceiling : ℚ := 9/25

def leaf (l u : ℚ) : Bool :=
  let m := (l+u)/2
  decide (|m| ≤ 7 ∧ |2*m| ≤ 7 ∧
    (Exact.Interval.RationalTrig.sinRadianBounds m).2 + (Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2/2 -
    28*l/25 + (u-l) ≤ ceiling)

def replay : ℕ → ℚ → ℚ → Bool
  | 0,l,u => leaf l u
  | depth+1,l,u => if leaf l u then true else
      let m := (l+u)/2
      replay depth l m && replay depth m u

theorem leaf_sound {l u : ℚ} (ok : leaf l u=true) {y:ℝ} (hy : (l:ℝ)≤y ∧ y≤u) :
    Real.sin y + Real.sin (2*y)/2-28*y/25 ≤ (ceiling:ℝ) := by
  let m := (l+u)/2
  obtain ⟨h1,h2,price⟩ := of_decide_eq_true ok
  have A := (Exact.Interval.RationalTrig.sinRadian_enclosed m h1).2
  have B := (Exact.Interval.RationalTrig.sinRadian_enclosed (2*m) h2).2
  push_cast at A B
  have P : ((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+
      ((Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2:ℝ)/2-28*(l:ℝ)/25+((u:ℝ)-l)≤(ceiling:ℝ) := by
    exact_mod_cast price
  have M : (m:ℝ)=((l:ℝ)+u)/2 := by dsimp [m]; push_cast; rfl
  have H : |y-(m:ℝ)|≤((u:ℝ)-l)/2 := by rw [abs_le,M]; constructor <;> linarith [hy.1,hy.2]
  have H' : |2*y-2*(m:ℝ)|≤(u:ℝ)-l := by rw [abs_le,M]; constructor <;> linarith [hy.1,hy.2]
  have step := (le_abs_self _).trans (Real.abs_sin_sub_sin_le y m)
  have step' := (le_abs_self _).trans (Real.abs_sin_sub_sin_le (2*y) (2*m))
  linarith [step.trans H,step'.trans H',hy.1]

theorem replay_sound {k:ℕ} {l u : ℚ} (ok : replay k l u=true) {y:ℝ}
    (hy : (l:ℝ)≤y ∧ y≤u) : Real.sin y+Real.sin (2*y)/2-28*y/25≤(ceiling:ℝ) := by
  induction k generalizing l u with
  | zero => exact leaf_sound ok hy
  | succ k ih =>
    by_cases test : leaf l u=true
    · exact leaf_sound test hy
    · have hh : replay k l ((l+u)/2)=true ∧ replay k ((l+u)/2) u=true := by
        rw [replay, ite_eq_right test] at ok
        exact Bool.and_eq_true_iff.mp ok
      by_cases pos : y ≤ (((l+u)/2:ℚ):ℝ)
      · exact ih hh.1 ⟨hy.1,pos⟩
      · exact ih hh.2 ⟨le_of_not_ge pos,hy.2⟩

theorem all_angles {y:ℝ} (hy : y∈Set.Icc (0:ℝ) Real.pi) :
    Real.sin y*(1+Real.cos y)-28*y/25 ≤ (ceiling:ℝ) := by
  have hp := replay_sound (k:=16) (l:=0) (u:=22/7) (by native_decide)
    (y:=y) (by
      constructor
      · simpa using hy.1
      · push_cast; linarith [hy.2,Real.pi_lt_d4])
  rw [Real.sin_two_mul] at hp
  linarith

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

/-- The original ten-star area bound, with the full angle domain certified
by a rational linear majorant for sin(y)(1+cos(y)). The same physical star
supplies the angles and radii on both sides. -/
theorem ten_face_area {n : ℕ} {d : Fin n→Point} {r : ℝ} (h : NormalizedCover d r)
    {z : Fin n} (size : Fintype.card (IncidentFace d z)=10) :
    (∑ f : IncidentFace d z,DiskCovering.N29.Lower.Classification.FifteenStar.flux d f.val) ≤ 2*(266/25)*r^2 := by
  have pay (f : IncidentFace d z) : DiskCovering.N29.Lower.Classification.FifteenStar.flux d f.val ≤
      2*r^2*((ceiling:ℝ)+(28/25)*faceAngle f) := by
    apply (B15.Classification.FifteenStar.face_bound h f).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have lim := all_angles (Geometry.Basic.VectorAngle.angle_mem_Icc (ray₀ f) (ray₁ f))
    change Real.sin (faceAngle f)*(1+Real.cos (faceAngle f))-28*faceAngle f/25 ≤ _ at lim
    linarith
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => pay f)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,size,
    nsmul_eq_mul,Nat.cast_ofNat] at sum
  have ang := angle_budget h z
  have cap : 10*(ceiling:ℝ)+(28/25)*(∑ f : IncidentFace d z,faceAngle f) ≤ 266/25 := by
    norm_num [ceiling]; linarith [Real.pi_lt_d4]
  calc _ ≤ _ := sum
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left cap (show 0≤2*r^2 by positivity)]
end

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
