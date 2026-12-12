module

public import DiskCovering.N29.Lower.Classification.MinimumCover
public import DiskCovering.Geometry.Radial.RadialNormalization

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (covers_restrict exists_irredundant_subcover sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell private_centers_injective)
open Geometry.Circle (CircularCap)

/-- Closed radial wall, with respect to the very radius minimized by the family.
Physical cell comparisons use the newly selected family throughout. -/
structure CappedMinimum (M n : ℕ) (r : ℝ) (d : Fin n → Point) : Prop
    extends Minimum M n r d where
  radial_wall : ∀ i, sqNorm (d i) ≤ 1-r^2

/-- At the attained radius the exact squared-distance identity of radial
reflection still preserves every cover incidence. Count minimality then makes
every resulting label necessary, even when a center was outside the wall. -/
theorem capped_of_minimum {M n : ℕ} {r : ℝ} {d : Fin n → Point}
    (hm : Minimum M n r d) (hr : r^2 < 1) :
    ∃ e : Fin n → Point, CappedMinimum M n r e := by
  classical
  let e := fun i => Geometry.Radial.RadialCapCore.radialReflect r (d i)
  have hw (i : Fin n) : sqNorm (e i) ≤ 1-r^2 :=
    Geometry.Radial.RadialCapCore.radialReflect_sqNorm_le r (d i) hr
  have hc : covers n e r := by
    refine ⟨hm.covering.1, ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := hm.covering.2 p hp
    refine ⟨i, ?_⟩
    change Geometry.Radial.RadialCapCore.sqDist p (e i) ≤ r^2
    simpa [e] using Geometry.Radial.RadialCapCore.radialReflect_cover_margin p (d i) r r 0 hr
      ((unitDisk_iff p).mp hp) hi le_rfl (Geometry.Radial.RadialCapCore.radialFactor_pos r _ hr).le
  obtain ⟨s, _, hsn, hs, hpriv⟩ := exists_irredundant_subcover hc
  have hns := hm.count_min s.card ⟨_, covers_restrict hs⟩
  have hsu : s = Finset.univ := s.eq_univ_of_card (by simpa using le_antisymm hsn hns)
  subst s
  have hp : PrivateWitnesses e r := by
    intro i
    obtain ⟨p, hpd, hi, hj⟩ := hpriv i (Finset.mem_univ _)
    exact ⟨p, hpd, hi, fun j hji => hj j (Finset.mem_univ _) hji⟩
  exact ⟨e, ⟨⟨hm.count_pos, hm.count_le, hc, hp,
    fun i => (unitDisk_iff _).mpr ((hw i).trans (by linarith [sq_nonneg r])),
    private_centers_injective hp, hm.radius_min, hm.count_min⟩, hw⟩⟩

theorem CappedMinimum.cell_cap {M n : ℕ} {r : ℝ} {d : Fin n → Point}
    (hm : CappedMinimum M n r d) (hr : r^2 < 1)
    (i : Fin n) {a b p : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hia : VoronoiCell d i a) (hib : VoronoiCell d i b) (hcap : CircularCap a b p) :
    VoronoiCell d i p :=
  Geometry.Radial.RadialNormalization.radial_cell_contains_cap hm.covering hr hm.radial_wall i ha hb hia hib hcap

end DiskCovering.N29.Lower.Classification
