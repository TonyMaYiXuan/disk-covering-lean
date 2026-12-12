module

public import DiskCovering.N30.Lower.Classification.ShortCapsMaximalTax
meta import DiskCovering.N30.Lower.Classification.ShortCapsMaximalTax

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps.LeafEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqDist_eq)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.BoundaryFacePrices
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def leafPrice (k : ℕ) : RodPrice := ⟨k,1.584,if k=2 then 0.9256 else 1.265⟩
def rate : ℚ := -2*coefficient 1.978 6.656
def allowance : ℚ := 0.2964

theorem valid :
    (leafPrice 2).accepted=true ∧ (leafPrice 3).accepted=true ∧
    DiskCovering.N30.Lower.Classification.AngleSupport.check 1.584 0.3261 18 0 (1/2)=true := by native_decide

def kernel (l : ℚ) := DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor l+2*rate*max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds l).2)
def test (l u : ℚ) : Bool :=
  let c := (leafPrice 2).cosUpper l
  let k := DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
  decide (c^2<1-upperRadiusQ^2 ∨ (0≤k ∧ k≤c ∧ 2*c*k<k^2+1-upperRadiusQ^2 ∧
    1.584*u<k^2*kernel l+allowance))
def check : ℕ → ℚ → ℚ → Bool
  | 0,l,u => test l u
  | n+1,l,u => test l u || (check n l ((l+u)/2) && check n ((l+u)/2) u)
private theorem checked : check 18 0 0.5654=true := by native_decide

private theorem payment {d z : ℝ} (h : z^2+1-upperRadius^2≤2*z*Real.cos (max 0 (d/2-0.22)))
    (zp : 0≤z) (dk : d≤0.5654) {l u : ℚ} (depth : ℕ) (hc : check depth l u=true)
    (l0 : 0≤l) (lg : (l:ℝ)≤d) (gu : d≤(u:ℝ)) :
    1.584*d < z^2*(Real.sin d+2*(rate:ℝ)*(1-Real.cos d))+(allowance:ℝ) := by
  have leaf {l u : ℚ} (ok : test l u=true) (hl : 0≤l) (lo : (l:ℝ)≤d) (hi : d≤(u:ℝ)) :
      1.584*d < z^2*(Real.sin d+2*(rate:ℝ)*(1-Real.cos d))+(allowance:ℝ) := by
    let t : ℚ := max 0 (l/2-0.22)
    let T : ℝ := max 0 (d/2-0.22)
    let c := (leafPrice 2).cosUpper l
    let k := DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
    have t0 : 0≤t := le_max_left _ _
    have tl : (t:ℝ)≤T := by dsimp [t,T]; push_cast; exact max_le_max_left _ (by linarith)
    have tu : T≤1 := max_le (by norm_num) (by linarith)
    have t7 : |t|≤7 := by rw [abs_of_nonneg t0]; exact_mod_cast (show (t:ℝ)≤7 by linarith)
    have l7 : |l|≤7 := by rw [abs_of_nonneg hl]; exact_mod_cast (show (l:ℝ)≤7 by linarith)
    have eq : c=(Exact.Interval.RationalTrig.cosRadianBounds t).2 := by norm_num [c,DiskCovering.N30.Lower.Classification.ShortCaps.RodPrice.cosUpper,leafPrice,t]
    have cos := (Real.cos_le_cos_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr t0) (by linarith [Real.pi_gt_three]) tl).trans
      (Exact.Interval.RationalTrig.cosRadian_enclosed t t7).2
    rw [←eq] at cos
    have geo := h.trans (mul_le_mul_of_nonneg_left cos (show 0≤2*z by linarith))
    change z^2+1-(upperRadiusQ:ℝ)^2 ≤ 2*z*(c:ℝ) at geo
    have H : c^2<1-upperRadiusQ^2 ∨ (0≤k ∧ k≤c ∧ 2*c*k<k^2+1-upperRadiusQ^2 ∧
      1.584*u<k^2*kernel l+allowance) := of_decide_eq_true ok
    rcases H with impossible|⟨k0,kc,kr,price⟩
    · have hn : (c:ℝ)^2<1-(upperRadiusQ:ℝ)^2 := by exact_mod_cast impossible
      nlinarith only [hn,geo,sq_nonneg (z-(c:ℝ))]
    have kr' : 2*(c:ℝ)*(k:ℝ)<(k:ℝ)^2+1-(upperRadiusQ:ℝ)^2 := by exact_mod_cast kr
    have kz : (k:ℝ)≤z := by
      by_contra! bad
      have kc' : (k : ℝ) ≤ (c : ℝ) := Rat.cast_le.mpr kc
      nlinarith only [geo,kr',mul_nonneg (sub_nonneg.mpr bad.le) (show 0≤2*(c:ℝ)-z-(k:ℝ) by linarith)]
    have d0 := (Rat.cast_nonneg.mpr hl).trans lo
    have s := (Exact.Interval.RationalTrig.sinRadian_enclosed l l7).1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by have : (0 : ℝ) ≤ (l : ℝ) := Rat.cast_nonneg.mpr hl; linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) lo)
    have c₁ := (Real.cos_le_cos_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr hl)
      (by linarith [Real.pi_gt_three]) lo).trans (Exact.Interval.RationalTrig.cosRadian_enclosed l l7).2
    have ls : (DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor l:ℝ)≤Real.sin d := by
      dsimp [DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor]; push_cast; exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi d0 (by linarith [Real.pi_gt_three])) s
    have lc : ((max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds l).2):ℚ):ℝ)≤1-Real.cos d := by
      push_cast; exact max_le (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith only [c₁])
    have rt : 0≤rate := by norm_num [rate,coefficient]
    have K : (kernel l:ℝ)≤Real.sin d+2*(rate:ℝ)*(1-Real.cos d) := by
      simpa [kernel] using add_le_add ls (mul_le_mul_of_nonneg_left lc
        (show 0≤2*(rate:ℝ) by have : (0 : ℝ) ≤ (rate : ℝ) := Rat.cast_nonneg.mpr rt; positivity))
    have h0 : 0≤kernel l := add_nonneg (le_max_left _ _) (mul_nonneg (mul_nonneg (by decide) rt) (le_max_left _ _))
    have paid := mul_le_mul (pow_le_pow_left₀ (Rat.cast_nonneg.mpr k0) kz 2) K (Rat.cast_nonneg.mpr h0) (sq_nonneg z)
    have pr : 1.584*(u:ℝ)<(k:ℝ)^2*(kernel l:ℝ)+(allowance:ℝ) := by
      have hq : ((1.584 * u : ℚ) : ℝ) < ((k ^ 2 * kernel l + allowance : ℚ) : ℝ) := Rat.cast_lt.mpr price
      push_cast at hq; norm_num at hq ⊢; exact hq
    linarith only [pr,hi,paid]
  induction depth generalizing l u with
  | zero => exact leaf hc l0 lg gu
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp hc with ok|split
    · exact leaf ok l0 lg gu
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp split
    by_cases mid : d≤(((l+u)/2:ℚ):ℝ)
    · exact ih h₁ l0 lg mid
    · have le := Rat.cast_le.mp (lg.trans gu)
      exact ih h₂ (by linarith) (le_of_not_ge mid) gu

theorem ear_price {j : Fin D.B} (Q : Bridge D j (path D j 2)) (hU : D.rho<upperRadius)
    (he : VoronoiAdjacent D.center (D.boundary.owner j) (D.boundary.owner (path D j 2))) :
    let a:=point D j 0
    let b:=point D j 2
    1.584*DiskCovering.Geometry.Basic.SignedAngle.value a b<cross a b+(rate:ℝ)*sqDist a b+(allowance:ℝ) := by
  let a:=point D j 0
  let b:=point D j 2
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let z:=Real.sqrt (length a*length b)
  have H := footprint D Q (Or.inl rfl) hU
  change z^2+1-upperRadius^2≤2*z*Real.cos (max 0 (d/2-((2-1:ℕ):ℝ)*(11/50))) at H
  rw [show ((2-1:ℕ):ℝ)*(11/50)=0.22 by norm_num] at H
  have dt := steps_turn D Q (by have : 7 ≤ D.B := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) (by decide) hU
  have l0 : 0≤d := by
    rw [←show _=d from dt]
    exact Finset.sum_nonneg (fun t _=>(DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.edge_bounds D hU t).1)
  have du := (le_abs_self d).trans (outer_chord_gap D hU he).le
  have P := payment H (Real.sqrt_nonneg _) du 18 checked (by norm_num) (by norm_num; linarith only [l0]) (by norm_num; linarith only [du])
  have zs : z^2=length a*length b := Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))
  have ds := sqDist_eq a b
  rw [DiskCovering.Geometry.Basic.SignedAngle.gram_value,←length_sq,←length_sq] at ds
  have K : 2*z^2*(1-Real.cos d)≤sqDist a b := by rw [zs]; dsimp [d]; nlinarith only [ds,sq_nonneg (length a-length b)]
  have rt : 0≤(rate:ℝ) := by norm_num [rate,coefficient]
  have eq : cross a b=z^2*Real.sin d := by rw [zs,DiskCovering.Geometry.Basic.SignedAngle.cross_value]
  change 1.584*d<cross a b+(rate:ℝ)*sqDist a b+(allowance:ℝ)
  linarith only [eq,P,mul_le_mul_of_nonneg_left K rt]

end
end DiskCovering.N30.Lower.Classification.ShortCaps.LeafEar
