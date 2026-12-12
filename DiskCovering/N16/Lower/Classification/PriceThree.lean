module

public import DiskCovering.N16.Lower.Classification.SmallCyclePriceGeometry
meta import DiskCovering.N16.Lower.Classification.SmallCyclePriceGeometry
public import DiskCovering.N16.Lower.Classification.TwoCoreArc
meta import DiskCovering.N16.Lower.Classification.TwoCoreArc
public import DiskCovering.N16.Lower.Classification.CommonAnchor
meta import DiskCovering.N16.Lower.Classification.CommonAnchor

@[expose] public section

/-! Certified affine price F(a)+3a < 19/40 on actual boundary arcs. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

def priceThreeCheck (c : PriceCell) : Bool :=
  decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 9974/100000 ∧
    0 ≤ c.sinLower ∧ 2*(37/120 : ℚ) < c.radial ∧ c.radial ≤ c.cosUpper ∧
    (37/120 : ℚ)^2 < 1+c.radial^2-2*c.cosUpper*c.radial ∧
    (37/120 : ℚ)^2 < (c.radial-37/120)^2*c.sinLower^2) &&
  Exact.Interval.RationalTrig.checkCosTurn (c.lo/2) (-2) c.cosUpper &&
  Exact.Interval.RationalTrig.checkSinTurn ((19/40-3*c.hi)/2) c.sinLower 2

def priceThreeCells (i : Fin 18) : PriceCell :=
  match i.val with
  | 0 => ⟨0/100000, 5916/100000, 691651145/1000000000, 1000000001/1000000000, 804412963/1000000000⟩
  | 1 => ⟨5916/100000, 7288/100000, 735939035/1000000000, 982778318/1000000000, 721093067/1000000000⟩
  | 2 => ⟨7288/100000, 7972/100000, 765174876/1000000000, 973903131/1000000000, 674962008/1000000000⟩
  | 3 => ⟨7972/100000, 8376/100000, 785359309/1000000000, 968801546/1000000000, 646385031/1000000000⟩
  | 4 => ⟨8376/100000, 8641/100000, 800004662/1000000000, 965578035/1000000000, 627128706/1000000000⟩
  | 5 => ⟨8641/100000, 8829/100000, 811151002/1000000000, 963379096/1000000000, 613229707/1000000000⟩
  | 6 => ⟨8829/100000, 8971/100000, 820025018/1000000000, 961778597/1000000000, 602603666/1000000000⟩
  | 7 => ⟨8971/100000, 9085/100000, 827422661/1000000000, 960547466/1000000000, 593994704/1000000000⟩
  | 8 => ⟨9085/100000, 9180/100000, 833835782/1000000000, 959545258/1000000000, 586768147/1000000000⟩
  | 9 => ⟨9180/100000, 9263/100000, 839598707/1000000000, 958700683/1000000000, 580415897/1000000000⟩
  | 10 => ⟨9263/100000, 9339/100000, 845006785/1000000000, 957955802/1000000000, 574568220/1000000000⟩
  | 11 => ⟨9339/100000, 9412/100000, 850321088/1000000000, 957268028/1000000000, 568923611/1000000000⟩
  | 12 => ⟨9412/100000, 9485/100000, 855784107/1000000000, 956602266/1000000000, 563252073/1000000000⟩
  | 13 => ⟨9485/100000, 9562/100000, 861691046/1000000000, 955931473/1000000000, 557240877/1000000000⟩
  | 14 => ⟨9562/100000, 9649/100000, 868532987/1000000000, 955218475/1000000000, 550413712/1000000000⟩
  | 15 => ⟨9649/100000, 9755/100000, 877183861/1000000000, 954406154/1000000000, 542045591/1000000000⟩
  | 16 => ⟨9755/100000, 9902/100000, 889722471/1000000000, 953406796/1000000000, 530351391/1000000000⟩
  | _ => ⟨9902/100000, 9974/100000, 905477131/1000000000, 952003397/1000000000, 524586339/1000000000⟩

theorem priceThree_representative : priceThreeCheck (priceThreeCells 0) = true := by
  native_decide

theorem priceThreeCells_checked : ∀ i, priceThreeCheck (priceThreeCells i) = true := by
  native_decide

theorem priceThreeCell_sound (c : PriceCell) (h : priceThreeCheck c = true) :
    (0 : ℝ) ≤ c.lo ∧ (c.lo : ℝ) ≤ c.hi ∧ (c.hi : ℝ) ≤ 9974/100000 ∧
    (0 : ℝ) ≤ c.sinLower ∧ 2*(37/120 : ℝ) < c.radial ∧
    (c.radial : ℝ) ≤ c.cosUpper ∧
    (37/120 : ℝ)^2 < 1+(c.radial : ℝ)^2-2*(c.cosUpper : ℝ)*c.radial ∧
    (37/120 : ℝ)^2 < ((c.radial : ℝ)-37/120)^2*(c.sinLower : ℝ)^2 ∧
    Real.cos (2*Real.pi*((c.lo/2 : ℚ) : ℝ)) ≤ c.cosUpper ∧
    (c.sinLower : ℝ) ≤ Real.sin (2*Real.pi*(((19/40-3*c.hi)/2 : ℚ) : ℝ)) := by
  simp only [priceThreeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlo, horder, hhi, hs, hr, hc, hrad, hang⟩, hcos⟩, hsin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hlo
  · exact_mod_cast horder
  · have h' : (c.hi : ℝ) ≤ ((9974/100000 : ℚ) : ℝ) := by exact_mod_cast hhi
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hs
  · have h' : ((2*(37/120 : ℚ) : ℚ) : ℝ) < c.radial := by exact_mod_cast hr
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hc
  · have h' : (((37/120 : ℚ)^2 : ℚ) : ℝ) <
        ((1+c.radial^2-2*c.cosUpper*c.radial : ℚ) : ℝ) := by exact_mod_cast hrad
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · have h' : (((37/120 : ℚ)^2 : ℚ) : ℝ) <
        (((c.radial-37/120)^2*c.sinLower^2 : ℚ) : ℝ) := by exact_mod_cast hang
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · exact (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos).2
  · exact (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin).1

theorem priceThree_cover (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 9974/100000) :
    ∃ i : Fin 18, ((priceThreeCells i).lo : ℝ) ≤ a ∧ a ≤ ((priceThreeCells i).hi : ℝ) := by
  by_cases h1 : a ≤ 5916/100000
  · refine ⟨0, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h2 : a ≤ 7288/100000
  · refine ⟨1, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h3 : a ≤ 7972/100000
  · refine ⟨2, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h4 : a ≤ 8376/100000
  · refine ⟨3, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h5 : a ≤ 8641/100000
  · refine ⟨4, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h6 : a ≤ 8829/100000
  · refine ⟨5, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h7 : a ≤ 8971/100000
  · refine ⟨6, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h8 : a ≤ 9085/100000
  · refine ⟨7, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h9 : a ≤ 9180/100000
  · refine ⟨8, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h10 : a ≤ 9263/100000
  · refine ⟨9, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h11 : a ≤ 9339/100000
  · refine ⟨10, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h12 : a ≤ 9412/100000
  · refine ⟨11, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h13 : a ≤ 9485/100000
  · refine ⟨12, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h14 : a ≤ 9562/100000
  · refine ⟨13, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h15 : a ≤ 9649/100000
  · refine ⟨14, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h16 : a ≤ 9755/100000
  · refine ⟨15, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  by_cases h17 : a ≤ 9902/100000
  · refine ⟨16, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith
  · refine ⟨17, ?_, ?_⟩ <;> norm_num [priceThreeCells] <;> linarith

/-- Continuous soundness of one cell, using actual anchors, owner and
    face-witness rods.  The entry bounds hold throughout the entire cell. -/
theorem priceThree_cell_edge (c : PriceCell) (hc : priceThreeCheck c = true)
    (r θ₀ θ₁ a : ℝ) (b p x y : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha : 0 ≤ a) (haCap : a ≤ 9974/100000)
    (hlo : (c.lo : ℝ) ≤ a) (hhi : a ≤ (c.hi : ℝ))
    (hθ : θ₁-θ₀ = 2*Real.pi*a)
    (h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ r)
    (hpb : ‖p-b‖ ≤ r) (hxp : ‖x-p‖ ≤ r) (hyp : ‖y-p‖ ≤ r)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    |Complex.arg (y/x)| < 2*Real.pi*(19/40-3*a) := by
  rcases priceThreeCell_sound c hc with
    ⟨hc0, hcOrder, hcHi, hs, hcR, hcC, hRad, hMargin, hCos, hSin⟩
  have hgap0 : 0 ≤ θ₁-θ₀ := by rw [hθ]; positivity
  have hgapPi : θ₁-θ₀ ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hcosArg : 2*Real.pi*((c.lo/2 : ℚ) : ℝ) = Real.pi*(c.lo : ℝ) := by
    push_cast
    ring
  rw [hcosArg] at hCos
  have hloPi : Real.pi*(c.lo : ℝ) ≤ Real.pi*a :=
    mul_le_mul_of_nonneg_left hlo (le_of_lt Real.pi_pos)
  have hcosMono : Real.cos (Real.pi*a) ≤ Real.cos (Real.pi*(c.lo : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
      (show Real.pi*(c.lo : ℝ) ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos])
      (show Real.pi*a ∈ Set.Icc 0 Real.pi by
        constructor
        · exact mul_nonneg (le_of_lt Real.pi_pos) ha
        · nlinarith [Real.pi_pos]) hloPi
  have hsum : ‖pointComplex (circlePoint θ₀)+pointComplex (circlePoint θ₁)‖ ≤
      2*(c.cosUpper : ℝ) := by
    rw [circle_sum_norm θ₀ θ₁ hgap0 hgapPi]
    have he : (θ₁-θ₀)/2 = Real.pi*a := by nlinarith [hθ]
    rw [he]
    linarith
  have hstrict : r^2 < 1+(c.radial : ℝ)^2-2*(c.cosUpper : ℝ)*c.radial := by
    nlinarith
  have hb := owner_norm_of_anchor_sum _ _ b r _ _ hr0 hcC
    (pointComplex_circle_norm θ₀) (pointComplex_circle_norm θ₁) h₀ h₁ hsum hstrict
  have hnorm : ‖b‖ ≤ ‖p‖+r := by
    have h := norm_add_le p (b-p)
    have he : p+(b-p) = b := by ring
    rw [he, norm_sub_rev] at h
    linarith
  have hpr : r < ‖p‖ := by nlinarith
  have hpLower : (c.radial : ℝ)-37/120 ≤ ‖p‖ := by linarith
  let β : ℝ := Real.pi*(19/40-3*(c.hi : ℝ))
  have hβ0 : 0 ≤ β := by
    apply mul_nonneg (le_of_lt Real.pi_pos)
    linarith
  have hβhalf : β ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left (show 19/40-3*(c.hi : ℝ) ≤ 1/2 by linarith)
      (le_of_lt Real.pi_pos)
    dsimp [β]
    nlinarith
  have hsinArg : 2*Real.pi*(((19/40-3*c.hi)/2 : ℚ) : ℝ) = β := by
    dsimp [β]
    push_cast
    ring
  rw [hsinArg] at hSin
  have hp2 : ((c.radial : ℝ)-37/120)^2 ≤ ‖p‖^2 := by
    nlinarith [norm_nonneg p]
  have hs2 : (c.sinLower : ℝ)^2 ≤ (Real.sin β)^2 := by nlinarith
  have hprod := mul_le_mul hp2 hs2 (sq_nonneg (c.sinLower : ℝ)) (sq_nonneg ‖p‖)
  have hmargin : r^2 < ‖p‖^2*(Real.sin β)^2 := by nlinarith
  have hax := angle_lt_of_close_sine x p r β hr0 hpr hxp hβ0 hβhalf hmargin
  have hay := angle_lt_of_close_sine y p r β hr0 hpr hyp hβ0 hβhalf hmargin
  have ht := angle_le_angle_add_angle y p x
  have hang : angle y x < 2*β := by
    rw [angle_comm p x] at ht
    linarith
  rw [Complex.angle_eq_abs_arg hy0 hx0] at hang
  have hHiPi : 0 ≤ 6*Real.pi*((c.hi : ℝ)-a) :=
    mul_nonneg (by positivity) (by linarith)
  dsimp [β] at hang
  nlinarith

/-- The certified F+3a price for a genuine `TwoCoreInput` face, with
    signed increments and the actual owner's responsibility arc. -/
theorem twoCore_face_price_three (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (v w : Fin 16) (h : Fin s.faces.length)
    (hi : i.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h))
    (hw : w.val ∈ faceVertices (s.faces.get h))
    (hv0 : s.centers v ≠ (0,0)) (hw0 : s.centers w ≠ (0,0)) :
    |signedIncrement (s.centers v) (s.centers w)| <
      2*Real.pi*(19/40-3*twoCoreArc ρ s i) := by
  let a := twoCoreArc ρ s i
  have ha := twoCoreArc_bounds ρ s i
  obtain ⟨ci, hlo, hhi⟩ := priceThree_cover a ha.1 ha.2
  let owner : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  let b := pointComplex (s.centers owner)
  let p := pointComplex (s.witness h)
  let x := pointComplex (s.centers v)
  let y := pointComplex (s.centers w)
  let θ₀ := s.boundary.angle ⟨i.val, by omega⟩
  let θ₁ := s.boundary.angle ⟨i.val+1, by omega⟩
  have hθ : θ₁-θ₀ = 2*Real.pi*a := by
    dsimp [θ₀, θ₁, a, twoCoreArc]
    field_simp
  have h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ ρ := by
    dsimp [θ₀, b, owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod i
  have h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ ρ := by
    dsimp [θ₁, b, owner]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.right_rod i
  have hpb : ‖p-b‖ ≤ ρ := by
    dsimp [p,b]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.witness_rods h owner hi
  have hxp : ‖x-p‖ ≤ ρ := by
    dsimp [x,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_rods h v hv
  have hyp : ‖y-p‖ ≤ ρ := by
    dsimp [y,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_rods h w hw
  have hr := twoCore_radius_le_sharp ρ s
  have hbound := priceThree_cell_edge (priceThreeCells ci) (priceThreeCells_checked ci)
    ρ θ₀ θ₁ a b p x y s.radius_nonneg hr ha.1 ha.2 hlo hhi hθ h₀ h₁ hpb hxp hyp
    (pointComplex_ne_zero hv0) (pointComplex_ne_zero hw0)
  exact hbound

end
end DiskCovering.N16.Lower.Classification
