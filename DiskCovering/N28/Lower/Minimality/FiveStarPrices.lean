module

public import DiskCovering.N28.Lower.Minimality.FiveStarInterval
public import DiskCovering.N28.Lower.Minimality.FiveStarFacePrices
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FiveStar
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)

open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax OwnerEdgeTax.Scalar Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

private theorem parameter_ratio {s u : ℝ} (hs : s∈Set.Icc 0 1) (hu : u∈Set.Icc (-1) 1) :
    |(siteXY s u).2/(siteXY s u).1| ≤ 6/25 := by
  let x := (siteXY s u).1
  let y := (siteXY s u).2
  have hx : 0 < x := by have := (site_window hs hu).1; dsimp [x]; linarith
  have hcircle : ((q:ℝ)-x)^2+y^2=s^2 := by
    dsimp [x,y]; rw [site_x,site_y]
    field_simp [show (1+u^2)≠0 by positivity] ; ring
  have hr : s^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1] : 0≤1+s)]
  have hq : 625/36≤(q:ℝ)^2-1 := by norm_num [q,upperRadiusQ]
  have hq' : 0≤(q:ℝ)^2-1 := by linarith
  have hbound : (625/36)*y^2 ≤ x^2 := by
    calc
      _ ≤ ((q:ℝ)^2-1)*y^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg y)
      _ ≤ x^2 := by
        nlinarith only [sq_nonneg ((q:ℝ)*x-((q:ℝ)^2-1)),
          mul_nonneg hq' (sub_nonneg.mpr (hcircle.trans_le hr))]
  have hh : (25*y)^2 ≤ (6*x)^2 := by nlinarith only [hbound]
  obtain ⟨hl,hu'⟩ := abs_le_of_sq_le_sq' hh (by positivity)
  change |y/x| ≤ _
  rw [abs_div,abs_of_pos hx]
  exact (div_le_iff₀ hx).mpr (abs_le.mpr ⟨by linarith only [hl],by linarith only [hu']⟩)

theorem price_row (k : Fin 4) {n : ℕ} {d : Fin n → Point} (C : BoundaryCycle d)
    (hn : Geometry.Radial.RadialNormalization.NormalizedCover d upperRadius) (i : Fin C.count) :
    ((Secant.row k).1:ℝ)*delta C i ≤ ((Secant.row k).2.1:ℝ) +
      cross (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next i))))/2 -
      ((Secant.row k).2.2:ℝ)*sqDist (scaled upperRadius (d (C.owner i)))
        (scaled upperRadius (d (C.owner (C.next i)))) := by
  obtain ⟨K⟩ := chart_of_owner C hn i
  let a := siteXY K.s K.u
  let b := siteXY K.s K.v
  have hx : 0 < a.1 := by have := (site_window K.radius K.left).1; dsimp [a]; linarith
  have hy : 0 < b.1 := by have := (site_window K.radius K.right).1; dsimp [b]; linarith
  have h₁ := abs_le.mp (arctan_error (parameter_ratio K.radius K.left))
  have h₂ := abs_le.mp (arctan_error (parameter_ratio K.radius K.right))
  have hp := Secant.positive_all k K.radius K.left K.right K.order
  unfold Secant.expression at hp
  rw [priced_value _ _ _ _ _ _ hx.ne' hy.ne'] at hp
  rw [←K.turn,←K.area,←K.chord,Geometry.Basic.SignedAngle.value_eq_axisPhase_sub hx hy]
  change ((Secant.row k).1:ℝ)*(Real.arctan (b.2/b.1)-Real.arctan (a.2/a.1)) ≤
    ((Secant.row k).2.1:ℝ)+cross a b/2-((Secant.row k).2.2:ℝ)*sqDist a b
  change 0 < (((Secant.row k).2.1-1/5000:ℚ):ℝ)+cross a b/2-
    ((Secant.row k).1:ℝ)*(P (b.2/b.1)-P (a.2/a.1))-((Secant.row k).2.2:ℝ)*sqDist a b at hp
  have hlower : -((6/25:ℝ)^7/7)≤Real.arctan (a.2/a.1)-P (a.2/a.1) := h₁.1
  have hupper : Real.arctan (b.2/b.1)-P (b.2/b.1)≤(6/25:ℝ)^7/7 := h₂.2
  fin_cases k <;> norm_num [Secant.row] at hp ⊢ <;> linarith only [hp,hlower,hupper]

end
end DiskCovering.N28.Lower.Minimality.FiveStar
