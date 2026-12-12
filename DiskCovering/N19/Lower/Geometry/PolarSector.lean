module

public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-!
A positive endpoint projection bounds an entire closed short angular arc.
The proof uses exact sine interpolation of the two endpoint directions.
It also gives the actual planar side inequalities used by a sector secant.
-/

namespace DiskCovering.N19.Lower.Geometry.PolarSector
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsmul)

noncomputable section

def direction (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

theorem sine_interpolation (α θ β : ℝ) (n : Point) :
    Real.sin (β - α) * dot n (direction θ) =
      Real.sin (β - θ) * dot n (direction α) +
        Real.sin (θ - α) * dot n (direction β) := by
  dsimp [dot, direction]
  simp only [Real.sin_sub]
  ring

theorem short_arc_dot {α θ β c : ℝ} {n : Point}
    (hα : α ≤ θ) (hβ : θ ≤ β) (hwidth : β - α < Real.pi)
    (hc : 0 ≤ c) (hleft : c ≤ dot n (direction α)) (hright : c ≤ dot n (direction β)) :
    c ≤ dot n (direction θ) := by
  by_cases hab : α = β
  · have hθ : θ = α := by linarith
    simpa only [hθ] using hleft
  have hablt : α < β := lt_of_le_of_ne (hα.trans hβ) hab
  have hsin : 0 < Real.sin (β - α) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hablt) hwidth
  have h₁ : 0 ≤ Real.sin (β - θ) := Real.sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr hβ) (by linarith)
  have h₂ : 0 ≤ Real.sin (θ - α) := Real.sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr hα) (by linarith)
  have hsum : Real.sin (β - α) ≤ Real.sin (β - θ) + Real.sin (θ - α) := by
    have hcos₁ := mul_le_mul_of_nonneg_left (Real.cos_le_one (θ - α)) h₁
    have hcos₂ := mul_le_mul_of_nonneg_right (Real.cos_le_one (β - θ)) h₂
    have he : β - α = (β - θ) + (θ - α) := by ring
    rw [he, Real.sin_add]
    linarith
  have hli := mul_le_mul_of_nonneg_left hleft h₁
  have hri := mul_le_mul_of_nonneg_left hright h₂
  have hci := mul_le_mul_of_nonneg_right hsum hc
  have hid := sine_interpolation α θ β n
  apply (mul_le_mul_iff_right₀ hsin).mp
  nlinarith

theorem short_turn_dot {lo θ hi c : ℝ} {n : Point}
    (hlo : lo ≤ θ) (hhi : θ ≤ hi) (hwidth : hi - lo < 1 / 2)
    (hc : 0 ≤ c)
    (hleft : c ≤ dot n (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint lo))
    (hright : c ≤ dot n (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint hi)) :
    c ≤ dot n (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint θ) := by
  exact short_arc_dot
    (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.pi))
    (mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * Real.pi))
    (by nlinarith [Real.pi_pos]) hc hleft hright

theorem cone_of_polar {lo θ hi c d : ℝ} {n v : Point}
    (hlo : lo ≤ θ) (hhi : θ ≤ hi) (hwidth : hi - lo < 1 / 2)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hv : v = vsmul d (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint θ))
    (hleft : c ≤ dot n (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint lo))
    (hright : c ≤ dot n (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint hi)) :
    c * d ≤ dot n v := by
  have hh := mul_le_mul_of_nonneg_left (short_turn_dot hlo hhi hwidth hc hleft hright) hd
  rw [hv]
  dsimp [dot, vsmul] at hh ⊢
  nlinarith

/-- Both linear side rows follow from the true TWO-dimensional Gram
identity.  No high-dimensional realization is introduced. -/
theorem cone_sides {n v : Point} {c t : ℝ}
    (hn : sqNorm n = 1) (hc : 0 < c) (ht : 0 ≤ t)
    (htc : 1 - c ^ 2 ≤ t ^ 2 * c ^ 2)
    (hcone : c * length v ≤ dot n v) :
    cross n v ≤ t * dot n v ∧ -cross n v ≤ t * dot n v := by
  have hv := length_nonneg v
  have hp : 0 ≤ dot n v := (mul_nonneg hc.le hv).trans hcone
  have hsq : c ^ 2 * sqNorm v ≤ dot n v ^ 2 := by
    have hh := (sq_le_sq₀ (mul_nonneg hc.le hv) hp).mpr hcone
    rwa [mul_pow, length_sq] at hh
  have hgram := DiskCovering.Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq n v
  rw [hn, one_mul] at hgram
  have hmul := mul_le_mul_of_nonneg_right htc (sq_nonneg (dot n v))
  have hbound : c ^ 2 * cross n v ^ 2 ≤ c ^ 2 * (t * dot n v) ^ 2 := by
    nlinarith
  have hcancel : cross n v ^ 2 ≤ (t * dot n v) ^ 2 :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp hbound
  have htp : 0 ≤ t * dot n v := mul_nonneg ht hp
  exact ⟨by nlinarith, by nlinarith⟩

end
end DiskCovering.N19.Lower.Geometry.PolarSector
