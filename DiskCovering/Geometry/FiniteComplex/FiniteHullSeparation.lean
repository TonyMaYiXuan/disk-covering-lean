module

public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

namespace DiskCovering.Geometry.FiniteComplex
open DiskCovering.Geometry.Basic (blend dot sqDist_pos sqNorm unitDisk_iff vsub)

open scoped BigOperators
noncomputable section

/-- Finite convex separation in the project's explicit Euclidean coordinates.
The separating vector points from `x` to its nearest point in the hull. -/
theorem finite_hull_strict_separation {S : Set Point}
    (hfin : S.Finite) (hne : S.Nonempty) {x : Point}
    (hx : x ∉ convexHull ℝ S) :
    ∃ v : Point, 0 < sqNorm v ∧
      ∀ z ∈ S, sqNorm v ≤ dot v (vsub z x) := by
  have hK : IsCompact (convexHull ℝ S) := hfin.isCompact_convexHull ℝ
  have hKne : (convexHull ℝ S).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, subset_convexHull ℝ S hz⟩
  have hcont : Continuous (fun y : Point => sqDist y x) := by fun_prop [sqDist]
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  have hyx : y ≠ x := by intro he; exact hx (he ▸ hy)
  let v := vsub y x
  have hv : 0 < sqNorm v := sqDist_pos hyx
  refine ⟨v, hv, ?_⟩
  intro z hz
  have hzK : z ∈ convexHull ℝ S := subset_convexHull ℝ S hz
  by_contra! hbad
  let U : Set ℝ := {t | t * sqNorm (vsub z y) <
    2 * (sqNorm v - dot v (vsub z x))}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hzero : (0 : ℝ) ∈ U := by dsimp [U]; linarith
  obtain ⟨t, ht0, ht1, htU⟩ := Circle.CircleArcConvexity.exists_right_mem_open hU hzero
    (by norm_num : (0 : ℝ) < 1)
  have hblend : blend t z y ∈ convexHull ℝ S := by
    have h := (convex_iff_add_mem.mp (convex_convexHull ℝ S))
      (x := z) hzK (y := y) hy (a := t) (b := 1 - t)
      ht0.le (by linarith) (by ring)
    have he : t • z + (1 - t) • y = blend t z y := by
      apply Prod.ext <;> simp [blend]
    simpa only [he] using h
  have hm : sqDist y x ≤ sqDist (blend t z y) x :=
    isMinOn_iff.mp hmin _ hblend
  have hprod := mul_lt_mul_of_pos_left htU ht0
  have hid : sqDist (blend t z y) x - sqDist y x =
      2 * t * (dot v (vsub z x) - sqNorm v) +
        t ^ 2 * sqNorm (vsub z y) := by
    dsimp [v, sqDist, dot, vsub, sqNorm, blend]
    ring
  nlinarith

theorem unit_disk_compact : IsCompact {p : Point | inUnitDisk p} := by
  have hc : IsClosed {p : Point | inUnitDisk p} :=
    isClosed_le (by fun_prop [inUnitDisk, sqDist]) continuous_const
  have hs : {p : Point | inUnitDisk p} ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro p hp
    have hnorm := (unitDisk_iff p).mp hp
    change p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1
    dsimp [sqNorm] at hnorm
    constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc hs

end
end DiskCovering.Geometry.FiniteComplex
