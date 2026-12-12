module

public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxBudget
public import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FiveStar
open Root (upperRadius upperRadiusQ)
open Geometry.Circle (sqDist_scale)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax Geometry.UnitDiskVoronoi
noncomputable section

theorem cap_ineq {x y z : ℝ} (hz : 0≤z) (h4 : z≤4) (hx : x^2≤z) (hy : y^2≤4*z-z^2) :
    x/2+y/4+(21266/100000)*z ≤ 201441/100000 ∧
    x/2+y/4+15218/100000-(5304/100000)*z ≤ A := by
  have tx (t : ℝ) : 2*t*x≤z+t^2 := by nlinarith only [hx,sq_nonneg (x-t)]
  have ty (p t : ℝ) : 2*t*y≤(4-2*p)*z+p^2+t^2 := by nlinarith only [hy,sq_nonneg (y-t),sq_nonneg (z-p)]
  have sqrt3 : 173205/100000≤Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  dsimp only [A]
  constructor
  · linarith only [hz,h4,tx (1902113/1000000),ty (1809017/500000) (117557/100000)]
  · linarith only [hz,h4,sqrt3,tx (413173/250000),ty (273139/100000) (1861469/1000000)]

theorem face_prices {a b c w : Point} (ha : sqDist w a≤1) (hb : sqDist w b≤1) (hc : sqDist w c≤1) :
    faceArea a b c+(21266/100000)*sqDist a b≤201441/100000 ∧
    faceArea a b c+15218/100000-(5304/100000)*sqDist a b≤A := by
  obtain ⟨x,y,hz,h4,hx,hy,harea⟩ := one_edge_data ha hb hc
  rw [harea]
  exact cap_ineq hz h4 hx hy

/-- Both supports on any original triangle, using the same first directed side
for its signed face area and its squared length. -/
theorem original_face_prices {n : ℕ} {d : Fin n → Point}
    (hn : Geometry.Radial.RadialNormalization.NormalizedCover d upperRadius) (f : VoronoiFace d)
    {i j k : Fin n} (hi : i ∈ f.val) (hj : j ∈ f.val) (hk : k ∈ f.val) :
    let p := fun j => scaled upperRadius (d j)
    faceArea (p i) (p j) (p k)+(21266/100000)*sqDist (p i) (p j) ≤ 201441/100000 ∧
    faceArea (p i) (p j) (p k)+15218/100000-(5304/100000)*sqDist (p i) (p j) ≤ A := by
  have hr : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have rod (j : Fin n) (mem : j∈f.val) :
      sqDist (scaled upperRadius f.witness) (scaled upperRadius (d j)) ≤ 1 := by
    have hb := cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear j mem)
    calc
      _ = upperRadius⁻¹^2*sqDist f.witness (d j) := sqDist_scale _ _ _
      _ ≤ upperRadius⁻¹^2*upperRadius^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = 1 := by field_simp [hr.ne']
  exact face_prices (rod i hi) (rod j hj) (rod k hk)

end
end DiskCovering.N28.Lower.Minimality.FiveStar
