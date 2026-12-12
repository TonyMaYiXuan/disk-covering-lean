module

public import DiskCovering.Proof.FixedWheelExclusion
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import DiskCovering.Exact.Interval.RationalTrig50
public import DiskCovering.N28.Root.ComparisonRadius
meta import DiskCovering.Proof.FixedWheelExclusion
meta import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerWindow
open Root (upperRadius upperRadiusQ)
open DiskCovering.Proof (NoStrictCover no_strict_cover_of_wheel)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

theorem asin_lt_phase {x : ℝ} {a : ℚ} {b : Exact.Interval.Bounds}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ha : 0 ≤ a ∧ a ≤ 1/2)
    (hb : Exact.Interval.RationalTrig50.checkSmallSinPi a b = true) (hlt : x < (b.lo : ℝ)) :
    Real.arcsin x < Real.pi * (a : ℝ) := by
  have h0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
  have h1 : (a : ℝ) ≤ 1/2 := by
    simpa using (Rat.cast_le.mpr ha.2 : (a : ℝ) ≤ ((1/2 : ℚ) : ℝ))
  have hy : Real.pi * (a : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0]
    · nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
  exact (Real.arcsin_lt_iff_lt_sin hx hy).mpr
    (hlt.trans_le (Exact.Interval.RationalTrig50.checkSmallSinPi_sound hb).1)

private theorem wheel_sine : Exact.Interval.RationalTrig50.checkSmallSinPi (17/125)
    ⟨4143/10000, 4144/10000⟩ = true := by native_decide
private theorem triple_sine : Exact.Interval.RationalTrig50.checkSmallSinPi (311/1000)
    ⟨8288/10000, 8289/10000⟩ = true := by native_decide
private theorem owner_sine : Exact.Interval.RationalTrig50.checkSmallSinPi (1/13)
    ⟨2393/10000, 2394/10000⟩ = true := by native_decide

/-- The auxiliary nine-disk obstruction is proved at its octagonal wheel
radius, with the actual arcs and smaller-radius cover kept together. -/
theorem nine_blocker : NoStrictCover 9 (Real.sqrt 2 - 1) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have hlo : (14142/10000 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 2 < (14143/10000 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hhalf : Real.sqrt 2 - 1 < 1/2 := by linarith
  have ha := asin_lt_phase (x := Real.sqrt 2 - 1)
    ⟨by linarith, by linarith⟩ (by norm_num) wheel_sine (by norm_num; linarith)
  have hb := asin_lt_phase (x := 2*(Real.sqrt 2 - 1))
    ⟨by linarith, by linarith⟩ (by norm_num) triple_sine (by norm_num; linarith)
  norm_num at ha hb
  apply no_strict_cover_of_wheel (n := 9) (k := 8) (hk := by decide) hhalf
  · intro c r hc hr
    apply Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity.strict_cover_normalized_wheel_class (by decide) hc hr hhalf
    · norm_num
      linarith [Real.pi_pos]
    · norm_num
      linarith [Real.pi_pos]
  · intro D G
    apply Geometry.Wheel.FiniteWheelArea.no_strict_regular_wheel (by decide) (by linarith) hhalf _ G
    change (Real.sqrt 2 - 1) * (1+2*Real.cos (2*Real.pi/8)) = 1
    rw [show 2*Real.pi / 8 = Real.pi/4 by ring, Real.cos_pi_div_four]
    nlinarith

theorem thirteen_budget : 13*Real.arcsin upperRadius < Real.pi := by
  have ha := asin_lt_phase (x := upperRadius)
    (by norm_num [upperRadius, upperRadiusQ]) (by norm_num) owner_sine
    (by norm_num [upperRadius, upperRadiusQ])
  norm_num at ha
  linarith

theorem boundary_lower {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (hn : NormalizedCover c upperRadius) : 14 ≤ C.count := by
  have hhalf : upperRadius < 1/2 := by norm_num [upperRadius, upperRadiusQ]
  exact Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity.boundary_count_gt C hn hhalf 13 (by simpa using thirteen_budget)

theorem extend_to_nine {m : ℕ} {c : Fin m → Point} {r : ℝ}
    (hc : covers m c r) (hm : m ≤ 9) : feasible 9 r := by
  let d : Fin 9 → Point := fun i => if h : i.val < m then c ⟨i.val,h⟩ else (0,0)
  refine ⟨d, hc.1, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hc.2 x hx
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩, ?_⟩
  simpa [d, i.isLt] using hi

/-- The strict margin buys a closed central disk. Every one of its rescaled
covering labels is an interior label of the original set of centers. -/
theorem boundary_upper {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < upperRadius) :
    (unitBoundaryCells c).card + 10 ≤ n := by
  let L : ℝ := (121/50)*upperRadius
  have hL0 : 0 < L := by norm_num [L,upperRadius,upperRadiusQ]
  have hL1 : L ≤ 1 := by norm_num [L,upperRadius,upperRadiusQ]
  have hroom : L+2*upperRadius < 1 := by norm_num [L,upperRadius,upperRadiusQ]
  have hcov := central_cover hc hL0 hL1 (show L+2*r < 1 by linarith)
  have hratio : r / L < 50/121 := (div_lt_iff₀ hL0).mpr (by dsimp [L]; linarith)
  have hroot : (50/121 : ℝ) < Real.sqrt 2 - 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  have hcount := boundary_card_add_interior_card c
  by_contra h
  have hle : (interiorSites c).card ≤ 9 := by omega
  obtain ⟨d, hd⟩ := extend_to_nine hcov hle
  exact nine_blocker d _ hd (hratio.trans hroot)

theorem owner_window {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c upperRadius) (hc : covers n c r) (hr : r < upperRadius) :
    14 ≤ C.count ∧ C.count + 10 ≤ n :=
  ⟨boundary_lower C hn, by rw [C.count_eq_boundary_card]; exact boundary_upper hc hr⟩

end
end DiskCovering.N28.Lower.Classification.OwnerWindow
