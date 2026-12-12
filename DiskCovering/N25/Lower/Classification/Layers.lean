module

public import DiskCovering.N25.Lower.Classification.Preparation
public import DiskCovering.Geometry.CentralPatch.CentralBarrier

@[expose] public section

/-! Actual outer, shell, and deep layers before any graph classification. -/

namespace DiskCovering.N25.Lower.Classification
open Root (radius_lt_quarter radius_lt_upper)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

def centralRadius : ℚ := 1-2*AngularCaps.upper

theorem central_constants :
    0 < centralRadius ∧ centralRadius ≤ 1 ∧
    4*(AngularCaps.upper/centralRadius)^2 < 431/500 := by decide +kernel

theorem Prepared25.shell_seven {ρ : ℝ} (C : Prepared25 ρ) :
    7 ≤ (shellSites C.center).card := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  have hU : ρ < (AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  have hL0 : (0 : ℝ) < (centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hL1 : (centralRadius : ℝ) ≤ (1 : ℝ) := by exact_mod_cast central_constants.2.1
  have hL : (centralRadius : ℝ) = 1-2*(AngularCaps.upper : ℝ) := by
    simp [centralRadius]
  have hmargin : (centralRadius : ℝ)+2*ρ < 1 := by linarith
  have hsmall : 4*(ρ/(centralRadius : ℝ))^2 < 431/500 := by
    have hrat : (4 : ℝ)*((AngularCaps.upper : ℝ)/(centralRadius : ℝ))^2 < 431/500 := by
      norm_num [AngularCaps.upper, centralRadius]
    have hdiv := (div_lt_div_iff_of_pos_right hL0).mpr hU
    have hnonneg : 0 ≤ ρ/(centralRadius : ℝ) := div_nonneg C.cover.1 hL0.le
    nlinarith
  exact seven_shell C.cover hL0 hL1 hmargin hsmall

theorem Prepared25.deep_origin {ρ : ℝ} (C : Prepared25 ρ) :
    ∃ i ∈ deepSites C.center, VoronoiCell C.center i (0,0) := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  have hU : ρ < (AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  apply deep_contains_origin C.cover (C.radius_lt.trans radius_lt_quarter)
    (L := (centralRadius : ℝ))
  · exact_mod_cast central_constants.1
  · exact_mod_cast central_constants.2.1
  · have hL : (centralRadius : ℝ) = 1-2*(AngularCaps.upper : ℝ) := by
      simp [centralRadius]
    linarith

theorem Prepared25.deep_nonempty {ρ : ℝ} (C : Prepared25 ρ) :
    (deepSites C.center).Nonempty := by
  obtain ⟨i, hi, _⟩ := C.deep_origin
  exact ⟨i, hi⟩

theorem Prepared25.interior_at_most_eleven {ρ : ℝ} (C : Prepared25 ρ) :
    (interiorSites C.center).card ≤ 11 := by
  have hsum := boundary_card_add_interior_card C.center
  have hB := C.boundary.count_eq_boundary_card
  have hlo := C.boundary_lower
  have hbudget := C.within_budget
  omega

/-- The entire B17 parent has exactly eight actual interior sites: seven
shell sites and one deep site.  This precedes the separate wheel argument. -/
theorem Prepared25.b17_layer_counts {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 17) :
    C.m = 25 ∧ (interiorSites C.center).card = 8 ∧
      (shellSites C.center).card = 7 ∧ (deepSites C.center).card = 1 := by
  have hsum := boundary_card_add_interior_card C.center
  have hsplit := shell_card_add_deep_card C.center
  have hBcard := C.boundary.count_eq_boundary_card
  have hI := C.interior_lower
  have hS := C.shell_seven
  have hZ := Finset.card_pos.mpr C.deep_nonempty
  have hbudget := C.within_budget
  omega


end
end DiskCovering.N25.Lower.Classification
