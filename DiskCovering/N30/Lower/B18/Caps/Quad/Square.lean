module

public import DiskCovering.N30.Lower.Classification.BoundaryFacePrices
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSquare
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (cross sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Rod (orient orient_reverse)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry B16.TwoFiveStars
open Classification.BoundaryFacePrices Classification.OwnerAreaBudget
noncomputable section

def chordPrice (t : ℝ) := (1-3*t^2)/(4*t*(3-t^2))

/-- Signed area of a three-edge cut, with the chord joining its endpoints.
Completing the two vector squares retains the actual lengths of all three rods. -/
theorem chain (a p s b : Point) {t : ℝ} (pos : 0<t) (small : t^2<3) :
    Classification.ThreeEdge.cutArea a p s b≤(sqDist a p+sqDist p s+sqDist s b)/(4*t)-
      chordPrice t*sqDist a b := by
  let u := vsub p a
  let v := vsub s a
  let w := vsub b a
  let c := 3-t^2
  have positive : 0<c := sub_pos.mpr small
  let P : Point := (u.1-(v.1+t*v.2)/2,u.2-(v.2-t*v.1)/2)
  let S : Point := (v.1-2*(w.1+t*w.2)/c,v.2-2*(w.2-t*w.1)/c)
  have identity : sqDist a p+sqDist p s+sqDist s b-4*t*Classification.ThreeEdge.cutArea a p s b-
      (1-3*t^2)/c*sqDist a b = 2*sqNorm P+(c/2)*sqNorm S := by
    dsimp only [u,v,w,P,S,sqDist,sqNorm,Classification.ThreeEdge.cutArea,vsub,cross]
    field_simp [positive.ne']
    dsimp only [c]
    ring
  have nonneg := add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sqNorm_nonneg P))
    (mul_nonneg (half_pos positive).le (sqNorm_nonneg S))
  have eq : (1-3*t^2)/c=4*t*chordPrice t := by
    dsimp only [chordPrice,c] at positive ⊢
    field_simp [pos.ne',positive.ne']
  apply (mul_le_mul_iff_right₀ (show 0<4*t by positivity)).mp
  rw [←identity,eq] at nonneg
  rw [mul_sub,mul_div_cancel₀ _ (show 4*t≠0 by positivity)]
  linarith only [nonneg]

theorem chain_abs (a p s b : Point) {t : ℝ} (pos : 0<t) (small : t^2<3) :
    |Classification.ThreeEdge.cutArea a p s b|≤(sqDist a p+sqDist p s+sqDist s b)/(4*t)-chordPrice t*sqDist a b := by
  apply abs_le.mpr
  refine ⟨?_,chain a p s b pos small⟩
  have reverse := chain b s p a pos small
  have flipped : Classification.ThreeEdge.cutArea b s p a= -Classification.ThreeEdge.cutArea a p s b := by
    dsimp [Classification.ThreeEdge.cutArea,cross];ring
  rw [flipped,sqDist_swap b s,sqDist_swap s p,sqDist_swap p a,sqDist_swap b a] at reverse
  rw [show sqDist s b + sqDist p s + sqDist a p =
    sqDist a p + sqDist p s + sqDist s b by ring] at reverse
  linarith only [reverse]

/-- A triangle sharing the priced physical edge can pay its whole tax or a
fraction of it. The two witness tangents use the same actual edge length. -/
theorem face_charge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val)
    {t e : ℚ} (positive : 0<t) (weight : 0<e) :
    sqDist (D.center a) (D.center b)/(4*(t:ℝ))+(e:ℝ)*D.rho^2*area f D.rho ≤
      (1/(t:ℝ)+(e:ℝ)+(e:ℝ)^2*t/(4+2*(e:ℝ)*t))*D.rho^2 := by
  let v : ℚ := 1+2/(e*t)
  let u : ℚ := v+1/v
  have vp : 0<v := by dsimp [v];positivity
  have up : 0<u := by dsimp [u];positivity
  have inv : 1/u≤1/v := one_div_le_one_div_of_le vp (le_add_of_nonneg_right (by positivity : 0≤1/v))
  have slope : 1/(4*t)+e*coefficient 2 u≤0 := by
    have c : 8*coefficient 2 u=1+1/u-u := by unfold coefficient; ring
    have unit : 1+1/v-u= -2/(e*t) := by rw [show 1+1/v-u=1-v by dsimp only [u];ring];dsimp only [v];ring
    have hs : 8*coefficient 2 u ≤ -2/(e*t) := by linarith only [c,inv,unit]
    have scaled := mul_le_mul_of_nonneg_left hs weight.le
    have cancel : e*(-2/(e*t))= -2/t := by field_simp [weight.ne',positive.ne']
    rw [cancel] at scaled
    rw [show 1/(4*t)=(1/t)/4 by field_simp [positive.ne']]
    simp only [div_eq_mul_inv] at scaled ⊢
    nlinarith only [scaled]
  have offset : e*intercept 2 u=1/t+e+e^2*t/(4+2*e*t) := by
    dsimp [intercept,u,v]
    field_simp [positive.ne',weight.ne',vp.ne',show 4+2*e*t≠0 by positivity,
      show e*t+2≠0 by positivity]; ring
  obtain ⟨c,hc,ca,cb⟩ := face_exists_third_label f a b
  let z:=sqDist (D.center a) (D.center b)
  have both {i j : Fin D.m} (hi : i∈f.val) (hj : j∈f.val) :
      orient (D.center i) (D.center j) (D.center c)≤
        2*(intercept 2 u:ℝ)*D.rho^2+2*(coefficient 2 u:ℝ)*sqDist (D.center i) (D.center j) :=
    cap (D.witness f) _ _ _ (by decide : (0:ℚ)<2) up (D.witness_rods f hi) (D.witness_rods f hj) (D.witness_rods f hc)
  have bound : |orient (D.center a) (D.center b) (D.center c)|≤2*(intercept 2 u:ℝ)*D.rho^2+
      2*(coefficient 2 u:ℝ)*z := by
    apply abs_le.mpr
    refine ⟨?_,both ha hb⟩
    have neg := both hb ha
    rw [orient_reverse,sqDist_swap] at neg
    linarith only [neg]
  have hr := positive_radius D
  have fixed : (2*D.rho^2)*area f D.rho=|orient (D.center a) (D.center b) (D.center c)| := by
    rw [named_area ha hb hc ne ca.symm cb.symm,mul_div_cancel₀ _ (by positivity : 2*D.rho^2≠0)]
  have realSlope : 1/(4*(t:ℝ))+(e:ℝ)*(coefficient 2 u:ℝ)≤0 := by exact_mod_cast slope
  have realOff : (e:ℝ)*(intercept 2 u:ℝ)=1/(t:ℝ)+(e:ℝ)+(e:ℝ)^2*t/(4+2*(e:ℝ)*t) := by exact_mod_cast offset
  have drop := mul_nonpos_of_nonpos_of_nonneg realSlope (show 0≤z by dsimp [z,sqDist];positivity)
  have total := mul_le_mul_of_nonneg_left bound (Rat.cast_nonneg.mpr weight.le)
  rw [←fixed] at total
  rw [←realOff]
  change z/(4*(t:ℝ))+(e:ℝ)*D.rho^2*area f D.rho≤_
  simp only [div_eq_mul_inv, one_mul] at drop
  rw [div_eq_mul_inv]
  nlinarith only [total,drop]

end
end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSquare
