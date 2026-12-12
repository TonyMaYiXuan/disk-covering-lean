module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialGrid
public import DiskCovering.N28.Lower.Minimality.FanArea16

@[expose] public section

namespace DiskCovering.N28.Lower.B16.OwnerCaps.Radial
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length length_le_of_sq_le)
open DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Grid Minimality.FiveStar Minimality.OwnerEdgeTax Minimality.TwoSideCapacity
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped BigOperators
noncomputable section

theorem A_hi : A≤(upperA:ℝ) := by
  have h := Real.sqrt_le_iff.mpr (show 0≤(1732051/1000000:ℝ) ∧ (3:ℝ)≤(1732051/1000000)^2 by norm_num)
  unfold A upperA; push_cast; linarith only [h]

theorem side_cap (k : Tangent) {x y w : ℝ} (h0 : 0≤w) (hx : x^2≤w) (hy : y^2≤4*w-w^2) :
    x/2+y/4≤(c k:ℝ)+(b k:ℝ)*w := by
  obtain ⟨hu,hv,_,hc,hb⟩ := tangent_ok k
  have u0 : (0:ℝ)<(u k:ℝ) := by exact_mod_cast hu
  have v0 : (0:ℝ)<(v k:ℝ) := by exact_mod_cast hv
  have ct : (u k:ℝ)/4+((z k:ℝ)^2+(v k:ℝ)^2)/(8*(v k:ℝ))≤(c k:ℝ) := by exact_mod_cast hc
  have bt : (1:ℝ)/(4*(u k:ℝ))+(4-2*(z k:ℝ))/(8*(v k:ℝ))≤(b k:ℝ) := by exact_mod_cast hb
  have hx' : x/2≤(u k:ℝ)/4+w/(4*(u k:ℝ)) := by
    field_simp [u0.ne']; nlinarith only [hx,sq_nonneg (x-(u k:ℝ))]
  have hy' : y/4≤((z k:ℝ)^2+(v k:ℝ)^2)/(8*(v k:ℝ))+
      (4-2*(z k:ℝ))/(8*(v k:ℝ))*w := by
    field_simp [v0.ne']; nlinarith only [hy,sq_nonneg (y-(v k:ℝ)),sq_nonneg (w-(z k:ℝ))]
  have rate := mul_le_mul_of_nonneg_right bt h0
  simp only [div_eq_mul_inv, one_mul] at hx' hy' ct rate
  nlinarith only [hx', hy', ct, rate]

theorem cell_for {d : Fin 28 → Point} (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    ∃ i : Cell,(r i:ℝ)≤length (d (C.owner j))/upperRadius ∧ length (d (C.owner j))/upperRadius≤(R i:ℝ) ∧
      Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner j))≤(ang i:ℝ) := by
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hlen:=Classification.OwnerJensen.owner_bounds C hn hu hh j
  have lo := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary j)
  have hi : length (d (C.owner j))≤1 := length_le_of_sq_le (by norm_num)
    (by nlinarith [hn.radial_wall (C.owner j),sq_nonneg upperRadius])
  obtain ⟨a,ha,hb⟩:=Classification.SupportPrice.in_cell lo hi
  obtain ⟨l,h,k⟩:=cells a
  exact ⟨fine a,(le_div_iff₀ hu).mpr (le_trans (by unfold upperRadius; exact_mod_cast l) ha),
    (div_le_iff₀ hu).mpr (hb.trans (by unfold upperRadius; exact_mod_cast h)),
    Classification.SupportPrice.angle_in_box _ _ _ _ ha hb hlen.1 (radii_ok _).2.2.2.1
      ((radii_ok _).2.2.2.2.le.trans (by norm_num)) k⟩

theorem slice (x : ℝ) (hx : 0≤x) (h1 : x≤5/4) :
    ∃ a : Angle,(t a:ℝ)≤x ∧ x≤(T a:ℝ) := by
  by_cases high : x=5/4
  · exact ⟨511,by rw [high]; norm_num [t],by rw [high]; norm_num [T]⟩
  let j:=⌊(2048/5:ℝ)*x⌋₊
  have h0 : 0≤(2048/5:ℝ)*x := by positivity
  have l:=Nat.floor_le h0
  have u:=Nat.lt_floor_add_one ((2048/5:ℝ)*x)
  change (j : ℝ) ≤ (2048/5 : ℝ) * x at l
  change (2048/5 : ℝ) * x < (j : ℝ) + 1 at u
  have hj : j<512 := by
    by_contra! large
    have h : (512:ℝ)≤j := by exact_mod_cast large
    linarith only [h, l, lt_of_le_of_ne h1 high]
  refine ⟨⟨j,hj⟩, ?_, ?_⟩
  · simp only [t, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    linarith only [l]
  · simp only [T, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat]
    linarith only [u]

end
end DiskCovering.N28.Lower.B16.OwnerCaps.Radial
