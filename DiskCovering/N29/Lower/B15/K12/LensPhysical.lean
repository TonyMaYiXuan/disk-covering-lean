module

public import DiskCovering.N29.Lower.B15.K12.LensTip
public import DiskCovering.N29.Lower.B15.TwoStepBoxPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab (Encloses flux marked marked_bound q roof roof_bound unitWave)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep (StripAt baseAngle chart common_circle correction fee markedRoof radialAngle radialFloor tip_bound)
open Geometry.Rod (orient)
open Geometry.Basic (cross length length_sq length_vsub_swap vsub)
open Geometry.Basic.VectorAngle B16.Ear.Classification.SixteenSingleEar.Ten.Quiet DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle Exact.Interval
noncomputable section

theorem physical_price {a b s : Point} (sgn : 0<orient a b s) (chart : Chart a b s) :
    let α:=baseAngle a b s;let β:=baseAngle b a s;let ω:=baseAngle s a b;let L:=length (vsub a b)
    orient a b s/2+(77/100)*ω+(7/20)*α≤price L ∧ orient a b s/2+(77/100)*ω+(7/20)*β≤price L := by
  let L:=length (vsub a b)
  let α:=baseAngle a b s;let β:=baseAngle b a s;let ω:=baseAngle s a b
  have fields := chart
  obtain ⟨sum,R,r0,r1,_,_,sq,area⟩ := fields
  have symm : corner b s a=β:=angle_symm _ _
  rw [symm] at sum area
  change α+β+ω=Real.pi at sum
  change sqDist a b=4*R^2*(Real.sin ω)^2 at sq
  have dp : 0<L:=by
    have z:=(lengths_pos_of_cross_pos sgn).1
    change 0<length (vsub b a) at z
    rwa [length_vsub_swap b a] at z
  have oo : 0<cross (vsub a s) (vsub b s):=by dsimp [orient,cross,vsub] at sgn ⊢;nlinarith only [sgn]
  have wr : ω∈Set.Ioo 0 Real.pi:=angle_pos_lt_pi_of_cross_pos oo
  have chord : L=2*R*Real.sin ω:= (sq_eq_sq₀ dp.le (mul_nonneg (by linarith only [r0])
      (Real.sin_pos_of_pos_of_lt_pi wr.1 wr.2).le)).mp (by
        have ds : L^2=sqDist a b:=length_sq _;nlinarith only [sq,ds])
  change Geometry.Wheel.WheelTriangleGeometry.triangleArea a b s=R^2*(Real.sin (2*α)+Real.sin (2*β)+Real.sin (2*ω))/2 at area
  have law : orient a b s/2=2*R^2*Real.sin α*Real.sin β*Real.sin ω:=by
    change |orient a b s|/2=_ at area
    rw [abs_of_pos sgn,sine_identity sum] at area
    linarith only [area]
  obtain ⟨_,_,_,support⟩ := common_circle sgn chart
  have old := tip_bound sum (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).1 wr.1.le dp support
  exact tip sum (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).1 wr dp r0 r1 chord law old

def lower (a b : Point) :=
  length a*length b*Real.sin (angle a b)/2+(7/20)*radialFloor a b-(99/8)*angle a b-price (length (vsub a b))

theorem measured {a b s : Point} (ray : 0<cross a b) (sgn : 0<orient a b s) (chart : Chart a b s) (ep : Bool) :
    lower a b≤fee a b s ep := by
  let α:=baseAngle a b s;let β:=baseAngle b a s;let ω:=baseAngle s a b
  have bill:=physical_price sgn chart
  have ends:=DiskCovering.N29.Lower.Classification.TriangleRadialAngles.endpoints ray
  change radialFloor a b≤radialAngle a b ∧ radialFloor a b≤radialAngle b a at ends
  have flux:=cross_eq_of_nonneg ray.le
  change _≤fee a b s ep
  cases ep <;> simp only [fee,correction,ite_false,ite_true,Bool.false_eq_true,lower]
  · change _≤cross a b/2-orient a b s/2-(77/100)*ω-(99/8)*angle a b+(7/20)*(radialAngle a b-α)
    linarith only [ends.1,bill.1,flux]
  · change _≤cross a b/2-orient a b s/2-(77/100)*ω-(99/8)*angle a b+(7/20)*(radialAngle b a-β)
    linarith only [ends.2,bill.2,flux]

end
def mass (F : Bounds) : ℚ := 4*((unitWave false F).lo)^2
def bonus (F : Bounds) : ℚ := (288/529)*(7/20)^2/mass F
def reduced (F : Bounds) : ℚ := if 2 ≤ mass F then min (marked F)
  (roof (77/100-7/40) F + 7/40*(3141593/1000000) + bonus F*(unitWave false F).hi) else marked F

noncomputable section
theorem ceiling {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L)
    (sf : Contains F φ) (E : Encloses T F t φ) (dp : 0<L) : price L ≤ (reduced F:ℝ) := by
  have old := marked_bound H sf E dp
  have base : price L ≤ markedRoof L := by
    unfold price;split <;> first | exact min_le_left _ _ | exact le_rfl
  by_cases pass : 2 ≤ mass F
  · have sl : 0≤(unitWave false F).lo:=le_max_left _ _
    have fl : (0:ℝ)≤(unitWave false F).lo:=by exact_mod_cast sl
    have z : (mass F:ℝ)≤L^2 := by
      unfold mass;push_cast;rw [H.chord];nlinarith only [pow_le_pow_left₀ fl E.sf.1 2]
    have two : 2≤(mass F:ℝ) := by exact_mod_cast pass
    have bp : 0≤(bonus F:ℝ) := by unfold bonus; push_cast; exact div_nonneg (by norm_num) (by linarith only [two])
    have orig : 2≤L^2 := two.trans z
    have le : aux (L^2)≤(bonus F:ℝ) := by
      unfold aux bonus;push_cast;apply div_le_div_of_nonneg_left (by positivity) (by linarith only [two]) z
    have chord : L/2 ≤ ((unitWave false F).hi : ℝ) := by rw [H.chord];linarith only [E.sf.2]
    have reducedFee := mul_le_mul le chord (by linarith only [dp]) bp
    have top := roof_bound (77/100-7/40) (by norm_num) H.phase.1 H.phase.2 sf E.sf E.cf H.chord
    simp only [reduced,ite_eq_left pass,Rat.cast_min]
    apply le_min (base.trans old)
    rw [price,ite_eq_left orig]
    apply (min_le_right _ _).trans
    push_cast at top ⊢
    linarith only [top,reducedFee,Real.pi_lt_d6]
  · simpa only [reduced,ite_eq_right pass] using base.trans old

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens
