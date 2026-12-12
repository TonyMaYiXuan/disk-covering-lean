module

public import DiskCovering.N16.Lower.Classification.PriceWGates
meta import DiskCovering.N16.Lower.Classification.PriceWGates
public import DiskCovering.N16.Lower.Classification.PriceLGeometry
meta import DiskCovering.N16.Lower.Classification.PriceLGeometry
public import DiskCovering.N16.Lower.Classification.WeightedAnchor
meta import DiskCovering.N16.Lower.Classification.WeightedAnchor

@[expose] public section

/-! Exact two-cone prices from a real near/far anchor pair. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

/-- All rows of the same actual W table are covered by the bounded gates. -/
theorem wCells_checked : ∀ i : Fin 95, wCellCheck (wCells i) = true := by
  intro i
  by_cases h0 : i.val < 16
  · let j : Fin 16 := ⟨i.val-0, by omega⟩
    have he : (⟨0+j.val, by omega⟩ : Fin 95) = i := by
      apply Fin.ext
      dsimp [j]
      omega
    simpa only [he] using wCells_gate00 j
  by_cases h1 : i.val < 32
  · let j : Fin 16 := ⟨i.val-16, by omega⟩
    have he : (⟨16+j.val, by omega⟩ : Fin 95) = i := by
      apply Fin.ext
      dsimp [j]
      omega
    simpa only [he] using wCells_gate01 j
  by_cases h2 : i.val < 48
  · let j : Fin 16 := ⟨i.val-32, by omega⟩
    have he : (⟨32+j.val, by omega⟩ : Fin 95) = i := by
      apply Fin.ext
      dsimp [j]
      omega
    simpa only [he] using wCells_gate02 j
  by_cases h3 : i.val < 64
  · let j : Fin 16 := ⟨i.val-48, by omega⟩
    have he : (⟨48+j.val, by omega⟩ : Fin 95) = i := by
      apply Fin.ext
      dsimp [j]
      omega
    simpa only [he] using wCells_gate03 j
  by_cases h4 : i.val < 80
  · let j : Fin 16 := ⟨i.val-64, by omega⟩
    have he : (⟨64+j.val, by omega⟩ : Fin 95) = i := by
      apply Fin.ext
      dsimp [j]
      omega
    simpa only [he] using wCells_gate04 j
  let j : Fin 15 := ⟨i.val-80, by omega⟩
  have he : (⟨80+j.val, by omega⟩ : Fin 95) = i := by
    apply Fin.ext
    dsimp [j]
    omega
  simpa only [he] using wCells_gate05 j

def wAsPrice (c : WCell) : PriceCell := ⟨c.lo, c.hi, c.radial, c.cosUpper, 0⟩

theorem wCells_structure :
    (wCells 0).lo = 1884/10000 ∧ (wCells (Fin.last 94)).hi = 21143/100000 ∧
    ∀ i : Fin 94, (wCells i.succ).lo = (wCells i.castSucc).hi := by
  native_decide

theorem wCells_cover (a : ℝ) (ha : 1884/10000 ≤ a) (hb : a ≤ 21143/100000) :
    ∃ i : Fin 95, ((wCells i).lo : ℝ) ≤ a ∧ a ≤ ((wCells i).hi : ℝ) := by
  have h := wCells_structure
  obtain ⟨i, hlo, hhi⟩ := rationalCells_cover 94 (fun i => wAsPrice (wCells i))
    (1884/10000) (21143/100000) h.1 h.2.1
    (fun i => le_of_eq (h.2.2 i)) a
    (by norm_num at ha ⊢; exact ha) (by norm_num at hb ⊢; exact hb)
  exact ⟨i, hlo, hhi⟩

/-- Exact check soundness for the weighted near/far anchor and two cones. -/
theorem wCell_sound (c : WCell) (h : wCellCheck c = true) :
    (1884/10000 : ℝ) ≤ c.lo ∧ (c.lo : ℝ) ≤ c.hi ∧ (c.hi : ℝ) ≤ 21143/100000 ∧
    (0 : ℝ) ≤ c.weight ∧ (c.weight : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ c.normUpper ∧
    2*(37/120 : ℝ) < c.radial ∧ (c.radial : ℝ) ≤ c.normUpper ∧
    (c.weight : ℝ)^2+(1-(c.weight : ℝ))^2+
      2*(c.weight : ℝ)*(1-(c.weight : ℝ))*(c.cosUpper : ℝ) ≤ (c.normUpper : ℝ)^2 ∧
    (9-8*(c.weight : ℝ))*(37/120 : ℝ)^2 <
      1+(c.radial : ℝ)^2-2*(c.normUpper : ℝ)*c.radial ∧
    (0 : ℝ) ≤ c.angleG ∧ (c.angleG : ℝ) ≤ 1/2 ∧ (0 : ℝ) ≤ c.sinG ∧
    (0 : ℝ) ≤ c.angleD ∧ (c.angleD : ℝ) ≤ 1/2 ∧ (0 : ℝ) ≤ c.sinD ∧
    (2*(37/120 : ℝ))^2 < (c.radial : ℝ)^2*(c.sinG : ℝ)^2 ∧
    (37/120 : ℝ)^2 < (c.radial : ℝ)^2*(c.sinD : ℝ)^2 ∧
    (c.angleG : ℝ)+(c.angleD : ℝ)+3*(c.hi : ℝ) < 10628/10000 ∧
    Real.cos (2*Real.pi*(c.lo : ℝ)) ≤ c.cosUpper ∧
    (c.sinG : ℝ) ≤ Real.sin (2*Real.pi*((c.angleG/2 : ℚ) : ℝ)) ∧
    (c.sinD : ℝ) ≤ Real.sin (2*Real.pi*((c.angleD/2 : ℚ) : ℝ)) := by
  simp only [wCellCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hlo,horder,hhi,hw0,hw1,hC0,hr,hTC,hnorm,hrad,
    hg0,hg2,hsg0,hd0,hd2,hsd0,hmg,hmd,hprice⟩, hcos⟩, hsinG⟩, hsinD⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h' : (((1884/10000 : ℚ)) : ℝ) ≤ c.lo := by exact_mod_cast hlo
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast horder
  · have h' : (c.hi : ℝ) ≤ ((21143/100000 : ℚ) : ℝ) := by exact_mod_cast hhi
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hw0
  · have h' : (c.weight : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hw1
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hC0
  · have h' : ((2*(37/120 : ℚ) : ℚ) : ℝ) < c.radial := by exact_mod_cast hr
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hTC
  · have h' : ((c.weight^2+(1-c.weight)^2+2*c.weight*(1-c.weight)*c.cosUpper : ℚ) : ℝ) ≤
        ((c.normUpper^2 : ℚ) : ℝ) := by exact_mod_cast hnorm
    push_cast at h'
    exact h'
  · have h' : (((9-8*c.weight)*(37/120 : ℚ)^2 : ℚ) : ℝ) <
        ((1+c.radial^2-2*c.normUpper*c.radial : ℚ) : ℝ) := by exact_mod_cast hrad
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hg0
  · have h' : (c.angleG : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hg2
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hsg0
  · exact_mod_cast hd0
  · have h' : (c.angleD : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hd2
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hsd0
  · have h' : (((2*(37/120 : ℚ))^2 : ℚ) : ℝ) <
        ((c.radial^2*c.sinG^2 : ℚ) : ℝ) := by exact_mod_cast hmg
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · have h' : (((37/120 : ℚ)^2 : ℚ) : ℝ) <
        ((c.radial^2*c.sinD^2 : ℚ) : ℝ) := by exact_mod_cast hmd
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · have h' : ((c.angleG+c.angleD+3*c.hi : ℚ) : ℝ) < ((10628/10000 : ℚ) : ℝ) := by
      exact_mod_cast hprice
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · exact (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos).2
  · exact (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsinG).1
  · exact (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsinD).1

/-- The checked weighted anchor cell supplies the actual two-cone W price. -/
theorem wCell_cones (c : WCell) (hc : wCellCheck c = true)
    (r θ₀ θ₁ a : ℝ) (b x y : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha0 : 0 ≤ a) (haCap : a ≤ 21143/100000)
    (hlo : (c.lo : ℝ) ≤ a) (hhi : a ≤ (c.hi : ℝ))
    (hθ : Real.cos (θ₁-θ₀) = Real.cos (2*Real.pi*a))
    (hnear : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (hfar : ‖pointComplex (circlePoint θ₁)-b‖ ≤ 3*r)
    (hxb : ‖x-b‖ ≤ 2*r) (hyb : ‖y-b‖ ≤ r) :
    angle x b + angle y b < Real.pi*(10628/10000-3*a) := by
  rcases wCell_sound c hc with
    ⟨hcLo,hcOrder,hcHi,hw0,hw1,hC0,hRad0,hTC,hNorm,hRad,
      hg0,hg2,hsg0,hd0,hd2,hsd0,hmarginG,hmarginD,hPrice,hCos,hSinG,hSinD⟩
  let lam : ℝ := c.weight
  let q₀ := pointComplex (circlePoint θ₀)
  let q₁ := pointComplex (circlePoint θ₁)
  have hloPi : 2*Real.pi*(c.lo : ℝ) ≤ 2*Real.pi*a :=
    mul_le_mul_of_nonneg_left hlo (by positivity)
  have hcosMono : Real.cos (2*Real.pi*a) ≤ Real.cos (2*Real.pi*(c.lo : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
      (show 2*Real.pi*(c.lo : ℝ) ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos])
      (show 2*Real.pi*a ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos]) hloPi
  have hcosBound : Real.cos (θ₁-θ₀) ≤ (c.cosUpper : ℝ) := by
    rw [hθ]
    linarith
  have hfactor : 0 ≤ 2*lam*(1-lam) := by
    dsimp [lam]
    exact mul_nonneg (mul_nonneg (by norm_num) hw0) (sub_nonneg.mpr hw1)
  have hmul := mul_le_mul_of_nonneg_left hcosBound hfactor
  have hnormSq : ‖lam • q₀+(1-lam) • q₁‖^2 ≤ (c.normUpper : ℝ)^2 := by
    have hs := weighted_circle_norm_sq θ₀ θ₁ lam
    change ‖lam • q₀+(1-lam) • q₁‖^2 =
      lam^2+(1-lam)^2+2*lam*(1-lam)*Real.cos (θ₁-θ₀) at hs
    rw [hs]
    dsimp [lam] at *
    nlinarith
  have hsum : ‖lam • q₀+(1-lam) • q₁‖ ≤ (c.normUpper : ℝ) := by
    nlinarith [norm_nonneg (lam • q₀+(1-lam) • q₁)]
  have hfactorR : 0 ≤ 9-8*lam := by dsimp [lam]; linarith
  have hr2 : r^2 ≤ (37/120 : ℝ)^2 := by nlinarith
  have hmulR := mul_le_mul_of_nonneg_left hr2 hfactorR
  have hstrict : (9-8*lam)*r^2 <
      1+(c.radial : ℝ)^2-2*(c.normUpper : ℝ)*c.radial := by
    dsimp [lam] at *
    linarith
  have hb := owner_norm_of_weighted_anchors q₀ q₁ b r lam _ _ hr0 hw0 hw1 hTC
    (pointComplex_circle_norm θ₀) (pointComplex_circle_norm θ₁) hnear hfar hsum hstrict
  have hprG : 2*r < ‖b‖ := by linarith
  have hprD : r < ‖b‖ := by linarith
  let βG : ℝ := Real.pi*(c.angleG : ℝ)
  let βD : ℝ := Real.pi*(c.angleD : ℝ)
  have hβG0 : 0 ≤ βG := mul_nonneg (le_of_lt Real.pi_pos) hg0
  have hβD0 : 0 ≤ βD := mul_nonneg (le_of_lt Real.pi_pos) hd0
  have hβG2 : βG ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left hg2 (le_of_lt Real.pi_pos)
    dsimp [βG]
    nlinarith
  have hβD2 : βD ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left hd2 (le_of_lt Real.pi_pos)
    dsimp [βD]
    nlinarith
  have hsGarg : 2*Real.pi*((c.angleG/2 : ℚ) : ℝ) = βG := by
    dsimp [βG]
    push_cast
    ring
  have hsDarg : 2*Real.pi*((c.angleD/2 : ℚ) : ℝ) = βD := by
    dsimp [βD]
    push_cast
    ring
  rw [hsGarg] at hSinG
  rw [hsDarg] at hSinD
  have hrad2 : (c.radial : ℝ)^2 ≤ ‖b‖^2 := by nlinarith [norm_nonneg b]
  have hsG2 : (c.sinG : ℝ)^2 ≤ (Real.sin βG)^2 := by nlinarith
  have hsD2 : (c.sinD : ℝ)^2 ≤ (Real.sin βD)^2 := by nlinarith
  have hpG := mul_le_mul hrad2 hsG2 (sq_nonneg (c.sinG : ℝ)) (sq_nonneg ‖b‖)
  have hpD := mul_le_mul hrad2 hsD2 (sq_nonneg (c.sinD : ℝ)) (sq_nonneg ‖b‖)
  have hmg : (2*r)^2 < ‖b‖^2*(Real.sin βG)^2 := by nlinarith
  have hmd : r^2 < ‖b‖^2*(Real.sin βD)^2 := by nlinarith
  have haG := angle_lt_of_close_sine x b (2*r) βG (by linarith) hprG hxb
    hβG0 hβG2 hmg
  have haD := angle_lt_of_close_sine y b r βD hr0 hprD hyb hβD0 hβD2 hmd
  have hremaining : 0 < 10628/10000-3*a-((c.angleG : ℝ)+(c.angleD : ℝ)) := by
    linarith
  have hpositive := mul_pos Real.pi_pos hremaining
  dsimp [βG,βD] at haG haD
  nlinarith

/-- W price for the entire relevant ear-width interval. For small widths
one actual anchor already yields the required strict bound. -/
theorem near_far_cones_W (r θ₀ θ₁ a : ℝ) (b x y : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha0 : 0 ≤ a) (haCap : a ≤ 21143/100000)
    (hθ : Real.cos (θ₁-θ₀) = Real.cos (2*Real.pi*a))
    (hnear : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (hfar : ‖pointComplex (circlePoint θ₁)-b‖ ≤ 3*r)
    (hxb : ‖x-b‖ ≤ 2*r) (hyb : ‖y-b‖ ≤ r) :
    angle x b + angle y b < Real.pi*(10628/10000-3*a) := by
  by_cases ha : a ≤ 1884/10000
  · have hprecise := lCell_cones_precise (lCells 0) (lCells_checked 0)
      r θ₀ θ₀ 0 b x y hr0 hr (by norm_num) (by norm_num)
      (by norm_num [lCells]) (by norm_num [lCells]) (by ring)
      hnear hnear hxb hyb
    have hnum : ((lCells 0).angleG : ℝ)+((lCells 0).angleD : ℝ) < 4975/10000 := by
      norm_num [lCells]
    have hmargin : 0 < 10628/10000-3*a -
      (((lCells 0).angleG : ℝ)+((lCells 0).angleD : ℝ)) := by linarith
    have hm := mul_pos Real.pi_pos hmargin
    nlinarith
  · obtain ⟨i, hlo, hhi⟩ := wCells_cover a (le_of_not_ge ha) haCap
    exact wCell_cones (wCells i) (wCells_checked i) r θ₀ θ₁ a b x y
      hr0 hr ha0 haCap hlo hhi hθ hnear hfar hxb hyb

end
end DiskCovering.N16.Lower.Classification
