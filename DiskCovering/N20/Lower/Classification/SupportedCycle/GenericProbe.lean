module

public import DiskCovering.Geometry.Basic.GeneralPosition
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! Arbitrarily small probes avoiding every line through two distinct sites.
The input is injectivity of the actual sites.  In particular, no assumption
that the origin is disjoint from the Delaunay edges is introduced. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.GenericProbe
open Geometry.Basic (cross exists_point_avoiding_existing_centers_and_collinearities vsub)

def Generic {m : ℕ} (center : Fin m → Point) (p : Point) : Prop :=
  ∀ i j, i ≠ j → cross (vsub (center j) (center i)) (vsub p (center i)) ≠ 0

theorem exists_probe {m : ℕ} (center : Fin m → Point)
    (hinj : Function.Injective center) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Point, |p.1| < ε ∧ |p.2| < ε ∧ Generic center p := by
  obtain ⟨p, hp₁, hp₂, _, hgeneric⟩ :=
    exists_point_avoiding_existing_centers_and_collinearities center hinj
      (xlo := -ε) (xhi := ε) (ylo := -ε) (yhi := ε)
      (by linarith) (by linarith)
  exact ⟨p, abs_lt.mpr hp₁, abs_lt.mpr hp₂, hgeneric⟩

/-- A continuous lower bound valid at all sufficiently small generic probes
also holds at the origin.  The rectangle size is explicit so the result can
be combined with a separately proved neighbourhood of all-inner faces. -/
theorem lower_at_origin {m : ℕ} (center : Fin m → Point)
    (hinj : Function.Injective center) (f : Point → ℝ)
    (hf : ContinuousAt f (0, 0)) (K ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ p : Point, |p.1| < ε → |p.2| < ε →
      Generic center p → K ≤ f p) :
    K ≤ f (0, 0) := by
  by_contra hnot
  have hzero : f (0, 0) < K := lt_of_not_ge hnot
  have hpre : {p : Point | f p < K} ∈ nhds (0, 0) :=
    hf.preimage_mem_nhds (isOpen_Iio.mem_nhds hzero)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp hpre
  have hmin : 0 < min ε δ := lt_min hε hδ
  obtain ⟨p, hp₁, hp₂, hgeneric⟩ := exists_probe center hinj hmin
  have hpball : p ∈ Metric.ball (0, 0) δ := by
    change max (dist p.1 (0 : ℝ)) (dist p.2 (0 : ℝ)) < δ
    simpa only [Real.dist_eq, sub_zero] using
      max_lt_iff.mpr ⟨lt_of_lt_of_le hp₁ (min_le_right ε δ),
        lt_of_lt_of_le hp₂ (min_le_right ε δ)⟩
  have hlt : f p < K := hball hpball
  have hle := hbound p (lt_of_lt_of_le hp₁ (min_le_left ε δ))
    (lt_of_lt_of_le hp₂ (min_le_left ε δ)) hgeneric
  exact (not_lt_of_ge hle) hlt

/-- Neighbourhood formulation, useful when the available radius is chosen
after the actual site configuration is fixed. -/
theorem lower_at_origin_of_eventually {m : ℕ} (center : Fin m → Point)
    (hinj : Function.Injective center) (f : Point → ℝ)
    (hf : ContinuousAt f (0, 0)) (K : ℝ)
    (hbound : ∃ ε : ℝ, 0 < ε ∧ ∀ p : Point,
      |p.1| < ε → |p.2| < ε → Generic center p → K ≤ f p) :
    K ≤ f (0, 0) := by
  obtain ⟨ε, hε, h⟩ := hbound
  exact lower_at_origin center hinj f hf K ε hε h

end DiskCovering.N20.Lower.Classification.SupportedCycle.GenericProbe
