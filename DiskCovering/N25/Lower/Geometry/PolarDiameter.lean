module

public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Energy.Analytic.PolarEnvelope



@[expose] public section

/-!
Actual distance bounds used by radial-sum diameter inequalities.
Both endpoints are the original points.  Their radii need not agree.
The angular variable is any compatible lift; the compatibility hypothesis
is an exact cosine identity, so adding an integral turn is harmless.
-/

namespace DiskCovering.N25.Lower.Geometry.PolarDiameter
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm)

open Set DiskCovering.Geometry.Wheel.PolarChordDistance
noncomputable section

theorem radial_sum_sine_le {p q : Point} {r s α β δ : ℝ}
    (hp : p=polarPoint r (2*Real.pi*α))
    (hq : q=polarPoint s (2*Real.pi*β)) (hr : 0≤r) (hs : 0≤s)
    (hδ : Real.cos (2*Real.pi*δ)=Real.cos (2*Real.pi*(β-α))) :
    (r+s)*|Real.sin (Real.pi*δ)|≤length (DiskCovering.Geometry.Basic.vsub p q) := by
  have hc : Real.cos (2*Real.pi*δ)=Real.cos (2*Real.pi*β-2*Real.pi*α) := by
    convert hδ using 1
    congr 1
    ring
  have he := sqDist_polar_halfangle hp hq hc
  rw [show 2*Real.pi*δ/2=Real.pi*δ by ring] at he
  have hrest := mul_nonneg (sq_nonneg (r-s)) (sq_nonneg (Real.cos (Real.pi*δ)))
  have hdist : length (DiskCovering.Geometry.Basic.vsub p q)^2=sqDist p q := by
    simpa only [sqNorm,DiskCovering.Geometry.Basic.vsub,sqDist] using length_sq (DiskCovering.Geometry.Basic.vsub p q)
  have hleft : 0≤(r+s)*|Real.sin (Real.pi*δ)| :=
    mul_nonneg (add_nonneg hr hs) (abs_nonneg _)
  have hright := length_nonneg (DiskCovering.Geometry.Basic.vsub p q)
  have hsquare : ((r+s)*|Real.sin (Real.pi*δ)|)^2≤length (DiskCovering.Geometry.Basic.vsub p q)^2 := by
    rw [mul_pow,sq_abs,hdist,he]
    linarith
  nlinarith

theorem radial_sum_sine_le_of_difference {p q : Point} {r s α β : ℝ}
    (hp : p=polarPoint r (2*Real.pi*α))
    (hq : q=polarPoint s (2*Real.pi*β)) (hr : 0≤r) (hs : 0≤s) :
    (r+s)*|Real.sin (Real.pi*(β-α))|≤length (DiskCovering.Geometry.Basic.vsub p q) :=
  radial_sum_sine_le hp hq hr hs rfl

/-- Two spokes meeting the same actual hub bound the endpoint distance. -/
theorem radial_sum_sine_le_spokes {p q z : Point} {r s α β δ : ℝ}
    (hp : p=polarPoint r (2*Real.pi*α))
    (hq : q=polarPoint s (2*Real.pi*β)) (hr : 0≤r) (hs : 0≤s)
    (hδ : Real.cos (2*Real.pi*δ)=Real.cos (2*Real.pi*(β-α))) :
    (r+s)*|Real.sin (Real.pi*δ)|≤length (DiskCovering.Geometry.Basic.vsub p z)+length (DiskCovering.Geometry.Basic.vsub q z) := by
  have ht := length_vsub_triangle p z q
  rw [length_vsub_swap z q] at ht
  exact (radial_sum_sine_le hp hq hr hs hδ).trans ht

theorem sine_lower_mul_le_distance {p q : Point} {r s α β δ y : ℝ}
    (hp : p=polarPoint r (2*Real.pi*α))
    (hq : q=polarPoint s (2*Real.pi*β)) (hr : 0≤r) (hs : 0≤s)
    (hδ : Real.cos (2*Real.pi*δ)=Real.cos (2*Real.pi*(β-α)))
    (hy : y≤Real.sin (Real.pi*δ)) :
    (r+s)*y≤length (DiskCovering.Geometry.Basic.vsub p q) := by
  exact (mul_le_mul_of_nonneg_left (hy.trans (le_abs_self _)) (add_nonneg hr hs)).trans
    (radial_sum_sine_le hp hq hr hs hδ)

theorem chord_mul_le_distance {p q : Point} {r s α β δ l h y₀ y₁ : ℝ}
    (hp : p=polarPoint r (2*Real.pi*α))
    (hq : q=polarPoint s (2*Real.pi*β)) (hr : 0≤r) (hs : 0≤s)
    (hδ : Real.cos (2*Real.pi*δ)=Real.cos (2*Real.pi*(β-α)))
    (hl : 0≤l) (hlh : l<h) (hh : h≤1) (hδbox : δ∈Icc l h)
    (hy₀ : y₀≤Real.sin (Real.pi*l)) (hy₁ : y₁≤Real.sin (Real.pi*h)) :
    (r+s)*(y₀+(y₁-y₀)/(h-l)*(δ-l))≤length (DiskCovering.Geometry.Basic.vsub p q) :=
  sine_lower_mul_le_distance hp hq hr hs hδ
    (Energy.Analytic.PolarEnvelope.sine_chord_lower hl hlh hh hδbox hy₀ hy₁)

theorem minimum_mul_le_distance {p q : Point} {r s α β δ l h y₀ y₁ : ℝ}
    (hp : p=polarPoint r (2*Real.pi*α))
    (hq : q=polarPoint s (2*Real.pi*β)) (hr : 0≤r) (hs : 0≤s)
    (hδ : Real.cos (2*Real.pi*δ)=Real.cos (2*Real.pi*(β-α)))
    (hl : 0≤l) (hlh : l<h) (hh : h≤1) (hδbox : δ∈Icc l h)
    (hy₀ : y₀≤Real.sin (Real.pi*l)) (hy₁ : y₁≤Real.sin (Real.pi*h)) :
    (r+s)*min y₀ y₁≤length (DiskCovering.Geometry.Basic.vsub p q) :=
  sine_lower_mul_le_distance hp hq hr hs hδ
    (Energy.Analytic.PolarEnvelope.sine_chord_min hl hlh hh hδbox hy₀ hy₁)


end
end DiskCovering.N25.Lower.Geometry.PolarDiameter
