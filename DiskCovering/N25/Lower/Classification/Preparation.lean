module

public import DiskCovering.N25.Lower.Classification.AngularCaps
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

/-! The genuine B14--B17 parent-domain reduction.  No fixed core, degree
restriction or pre-existing enumeration is assumed.  Fewer than 25 actual
sites remain explicitly possible in this record; excluding or padding those
cases is a separate obligation of the subsequent geometric reduction. -/

namespace DiskCovering.N25.Lower.Classification
open Root (radius radius_lt_quarter)
open Geometry.Basic (PreparedRadialCover prepare_strict_radial_cover)

open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity

noncomputable section

structure Prepared25 (ρ : ℝ) extends PreparedRadialCover 25 ρ where
  radius_lt : ρ < radius
  boundary : BoundaryCycle center
  boundary_lower : 14 ≤ boundary.count
  boundary_upper : boundary.count ≤ 17
  interior_lower : 8 ≤ (Geometry.Rod.TwoLayerBoundaryCount.interiorSites center).card

/-- Construct the 25-disk boundary data on the given radial cover. -/
def Prepared25.ofRadial {ρ : ℝ} (C : PreparedRadialCover 25 ρ) (hρr : ρ < radius) :
    Prepared25 ρ := by
  have hρhalf : ρ < 1/2 :=
    hρr.trans (lt_trans radius_lt_quarter (by norm_num))
  let cycle := C.boundaryCycle hρhalf
  have hlow : 14 ≤ cycle.count := by
    have h := boundary_count_gt cycle C.normalizedCover hρhalf 13
      (AngularCaps.thirteen_arcsin_lt_pi C.cover.1 hρr)
    omega
  have hbudget := Geometry.Rod.TwoLayerBoundaryCount.boundary_add_eight_le C.cover hρr
    radius_lt_quarter
  have hhigh : cycle.count ≤ 17 := by
    rw [cycle.count_eq_boundary_card]
    have hm := C.within_budget
    omega
  have hinter : 8 ≤ (Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center).card := by
    have hcount := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card C.center
    omega
  exact {
    toPreparedRadialCover := C
    radius_lt := hρr
    boundary := cycle
    boundary_lower := hlow
    boundary_upper := hhigh
    interior_lower := hinter
  }

/-- All four boundary parent domains are derived from an arbitrary cover.
The actual owner cycle and the original private witnesses are both retained. -/
theorem prepare25 {c : Fin 25 → Point} {r : ℝ}
    (hc : covers 25 c r) (hr : r < radius) :
    ∃ ρ : ℝ, r < ρ ∧ Nonempty (Prepared25 ρ) := by
  obtain ⟨ρ, hrρ, hρr, ⟨C⟩⟩ := prepare_strict_radial_cover hc hr
    (lt_trans radius_lt_quarter (by norm_num))
  exact ⟨ρ, hrρ, ⟨Prepared25.ofRadial C hρr⟩⟩

theorem Prepared25.boundary_parent {ρ : ℝ} (C : Prepared25 ρ) :
    C.boundary.count = 14 ∨ C.boundary.count = 15 ∨
      C.boundary.count = 16 ∨ C.boundary.count = 17 := by
  have hl := C.boundary_lower
  have hu := C.boundary_upper
  omega

theorem Prepared25.actual_sites_lower {ρ : ℝ} (C : Prepared25 ρ) : 22 ≤ C.m := by
  have hcount := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card C.center
  have hboundary := C.boundary.count_eq_boundary_card
  have hl := C.boundary_lower
  have hi := C.interior_lower
  omega

/-- Every one of the original boundary intervals obeys the same angle cap
that the candidate accepts.  The comparison is with actual owner endpoints. -/
theorem Prepared25.gap_lt_cap {ρ : ℝ} (C : Prepared25 ρ)
    (i : Fin C.boundary.count) :
    C.boundary.turns i.succ - C.boundary.turns i.castSucc <
      (DiskCovering.N25.Lower.Candidate.gapCap : ℝ) := by
  have hρhalf : ρ < 1/2 :=
    C.radius_lt.trans (lt_trans radius_lt_quarter (by norm_num))
  have hhalf := C.boundary.halfArc_le_arcsin C.normalizedCover hρhalf i
  have hcap := AngularCaps.arcsin_lt_cap C.cover.1 C.radius_lt
  rw [AngularCaps.candidate_cap_binding]
  dsimp [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc] at hhalf
  nlinarith [Real.pi_pos]

end
end DiskCovering.N25.Lower.Classification
