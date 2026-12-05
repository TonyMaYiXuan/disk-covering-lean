module

public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

/-!
Full-turn capacity for disks covering the unit circle, with independent
radii. A disk need not avoid the origin: its intersection with the unit
circle still fits in a cap of width `arcsin r / π` when `0 ≤ r < 1`.
-/

namespace DiskCovering.UnitCircleCover

open UnitDiskVoronoi RelativeBoundaryAngle DiskRayCone
open scoped BigOperators
noncomputable section

theorem periodicCap_symm {a w t : ℝ}
    (h : FiniteCircularCaps.PeriodicCap a w t) :
    FiniteCircularCaps.PeriodicCap t w a := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k,?_⟩
  push_cast
  simp only [sub_neg_eq_add]
  have he : a-t+(k : ℝ)=-(t-a-(k : ℝ)) := by ring
  rw [he,abs_neg]
  exact hk

/-- An actual unit-circle point in a small disk lies in its direction cap. -/
theorem disk_footprint_cap {c : Point} {r t : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hd : sqDist (boundaryPoint t) c ≤ r^2) :
    FiniteCircularCaps.PeriodicCap (DiskRayCone.center c)
      (Real.arcsin r/Real.pi) t := by
  have hclose : sqDist c (unitPoint (2*Real.pi*t)) ≤ 4*(r/2)^2 := by
    have hu : unitPoint (2*Real.pi*t)=boundaryPoint t := by
      rw [CircleArcConvexity.unitPoint_eq_boundaryPoint]
      congr 1
      field_simp [Real.pi_ne_zero]
    rw [hu,sqDist_swap]
    nlinarith
  have hrhalf0 : 0 ≤ r/2 := by linarith
  have hrhalf1 : r/2 < 1/2 := by linarith
  have hprojection := projection_pos_of_close hrhalf0 hrhalf1 hclose
  have hcpos := length_pos_of_projection hprojection
  have hphase := DiskRayCone.phase_rep c hcpos
  have harg : 2*Real.pi*DiskRayCone.center c=DiskRayCone.phase c := by
    dsimp [DiskRayCone.center]
    field_simp [Real.pi_ne_zero]
  have hray : c=vsmul (length c) (boundaryPoint (DiskRayCone.center c)) := by
    calc
      c=PolarChordDistance.polarPoint (length c) (DiskRayCone.phase c) := hphase
      _ = _ := by
        apply Prod.ext <;> dsimp [PolarChordDistance.polarPoint,boundaryPoint,vsmul] <;>
          rw [harg]
  have hwindow : |angleLift c (2*Real.pi*t)-2*Real.pi*t| ≤
      Real.pi*(Real.arcsin r/Real.pi) := by
    have hh := angleLift_cap hrhalf0 hrhalf1 hclose
    have he : Real.pi*(Real.arcsin r/Real.pi)=Real.arcsin r := by
      field_simp [Real.pi_ne_zero]
    rw [he]
    have hr : 2*(r/2)=r := by ring
    simpa only [hr] using hh
  have hcap := DiskRayCone.periodicCap_of_phase (angleLift_represents hprojection)
    hray hcpos hwindow
  have ht : (2*Real.pi*t)/(2*Real.pi)=t := by field_simp [Real.pi_ne_zero]
  rw [ht] at hcap
  exact periodicCap_symm hcap

/-- Each disk is paid once; coverage and the radii are the actual input. -/
theorem one_le_sum_arcsin {ι : Type*} [Fintype ι]
    (c : ι → Point) (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (hcover : ∀ q, sqNorm q=1 → ∃ i, sqDist q (c i) ≤ (r i)^2) :
    1 ≤ ∑ i, Real.arcsin (r i)/Real.pi := by
  apply FiniteCircularCaps.one_le_sum_widths (fun i => DiskRayCone.center (c i))
    (fun i => Real.arcsin (r i)/Real.pi) (fun i => DiskRayCone.center_mem (c i))
  · intro i
    have ha0 : 0 ≤ Real.arcsin (r i) := by
      simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (hr0 i)
    have ha1 := Real.arcsin_le_pi_div_two (r i)
    constructor
    · exact div_nonneg ha0 Real.pi_pos.le
    · apply (div_le_iff₀ Real.pi_pos).2
      linarith [Real.pi_pos]
  · intro t _
    obtain ⟨i,hi⟩ := hcover (boundaryPoint t) (boundaryPoint_sqNorm t)
    exact ⟨i,disk_footprint_cap (hr0 i) (hr1 i) hi⟩


end
end DiskCovering.UnitCircleCover
