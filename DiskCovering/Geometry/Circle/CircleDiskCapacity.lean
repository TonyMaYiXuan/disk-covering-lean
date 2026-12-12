module

public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-!
The exact angular footprint of a radius-R disk on a concentric test circle
of radius q.  The arccos function already includes the full/empty/tangent
cases.  Actual coverage yields one full turn, charged once per actual disk.
-/

namespace DiskCovering.Geometry.Circle.CircleDiskCapacity
open DiskCovering.Geometry.Basic (dot length length_sq sqDist_eq sqNorm vsmul)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def width (q R d : ℝ) : ℝ :=
  Real.arccos ((d ^ 2 + q ^ 2 - R ^ 2) / (2 * d * q)) / Real.pi

def capacity (q d : ℝ) : ℝ := width q 1 d

theorem width_mem (q R d : ℝ) : width q R d ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le, ?_⟩
  apply (div_le_iff₀ Real.pi_pos).mpr
  simpa only [one_mul] using Real.arccos_le_pi ((d ^ 2 + q ^ 2 - R ^ 2) / (2 * d * q))

/-- The original center and the original point determine the angular cap.
The disk is allowed to contain the origin or the whole test circle. -/
theorem disk_footprint {q R t : ℝ} {c : Point}
    (hq : 0 < q) (hc : 0 < length c)
    (hd : sqDist (vsmul q (boundaryPoint t)) c ≤ R ^ 2) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (CentralPatch.DiskRayCone.center c)
      (width q R (length c)) t := by
  let p := vsmul q (boundaryPoint t)
  have hp : length p = q := CentralPatch.DiskRayCone.length_positive_ray hq t
  have hnorm : sqNorm p = q ^ 2 := by rw [← length_sq, hp]
  have hdist : sqDist c p ≤ R ^ 2 := by simpa only [sqDist_swap] using hd
  have hdot : (length c ^ 2 + q ^ 2 - R ^ 2) / 2 ≤ dot c p := by
    rw [sqDist_eq, hnorm, ← length_sq] at hdist
    linarith
  have hratio : (length c ^ 2 + q ^ 2 - R ^ 2) / (2 * length c * q) ≤
      dot c p / (length c * q) := by
    have he : (length c ^ 2 + q ^ 2 - R ^ 2) / (2 * length c * q) =
        ((length c ^ 2 + q ^ 2 - R ^ 2) / 2) / (length c * q) := by
      field_simp [hc.ne', hq.ne']
    rw [he]
    exact div_le_div_of_nonneg_right hdot (mul_pos hc hq).le
  have hangle : Basic.VectorAngle.angle c p ≤
      Real.arccos ((length c ^ 2 + q ^ 2 - R ^ 2) / (2 * length c * q)) := by
    unfold Basic.VectorAngle.angle
    rw [hp]
    exact Real.arccos_le_arccos hratio
  have hrep := Basic.SignedAngle.second_endpoint_phase hc (CentralPatch.DiskRayCone.phase_rep c hc)
    (q := p)
  apply CentralPatch.DiskRayCone.periodicCap_of_phase hrep (show p = vsmul q (boundaryPoint t) from rfl) hq
  rw [show CentralPatch.DiskRayCone.phase c + Basic.SignedAngle.value c p - CentralPatch.DiskRayCone.phase c =
    Basic.SignedAngle.value c p by ring, Basic.SignedAngle.abs_value]
  calc
    Basic.VectorAngle.angle c p ≤ _ := hangle
    _ = Real.pi * width q R (length c) := by
      unfold width
      field_simp [Real.pi_ne_zero]

theorem one_le_sum_widths {ι : Type*} [Fintype ι]
    (c : ι → Point) (q R : ℝ) (hq : 0 < q)
    (hc : ∀ i, 0 < length (c i))
    (hcover : ∀ p, sqNorm p = q ^ 2 → ∃ i, sqDist p (c i) ≤ R ^ 2) :
    1 ≤ ∑ i, width q R (length (c i)) := by
  apply FiniteComplex.FiniteCircularCaps.one_le_sum_widths
    (fun i => CentralPatch.DiskRayCone.center (c i)) (fun i => width q R (length (c i)))
    (fun i => CentralPatch.DiskRayCone.center_mem (c i)) (fun i => width_mem _ _ _)
  intro t _ht
  have hp : sqNorm (vsmul q (boundaryPoint t)) = q ^ 2 := by
    rw [← length_sq, CentralPatch.DiskRayCone.length_positive_ray hq]
  obtain ⟨i, hi⟩ := hcover _ hp
  exact ⟨i, disk_footprint hq (hc i) hi⟩

theorem width_scale {q R d : ℝ} (hq : 0 < q) (hR : 0 < R) (hd : 0 < d) :
    width (q * R) R (d * R) = capacity q d := by
  have he : ((d * R) ^ 2 + (q * R) ^ 2 - R ^ 2) /
      (2 * (d * R) * (q * R)) = (d ^ 2 + q ^ 2 - (1 : ℝ) ^ 2) / (2 * d * q) := by
    field_simp [hq.ne', hR.ne', hd.ne']
  exact congrArg (fun x : ℝ => Real.arccos x / Real.pi) he

/-- For a test circle inside the covering disk radius, moving a disk center
outward can only reduce its angular coverage.  Saturated and empty branches
are included by the globally antitone arccos function. -/
theorem width_antitone_distance {q R u v : ℝ}
    (hq : 0 < q) (hR : q ≤ R) (hu : 0 < u) (huv : u ≤ v) :
    width q R v ≤ width q R u := by
  have hv := hu.trans_le huv
  have hsq : 0 ≤ R ^ 2 - q ^ 2 := by nlinarith
  have hp : 0 ≤ (v - u) * (u * v + R ^ 2 - q ^ 2) :=
    mul_nonneg (sub_nonneg.mpr huv) (by nlinarith [mul_pos hu hv])
  have hratio : (u ^ 2 + q ^ 2 - R ^ 2) / (2 * u * q) ≤
      (v ^ 2 + q ^ 2 - R ^ 2) / (2 * v * q) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * u * q)
      (by positivity : 0 < 2 * v * q)).mpr
    have hid : (v ^ 2 + q ^ 2 - R ^ 2) * (2 * u * q) -
        (u ^ 2 + q ^ 2 - R ^ 2) * (2 * v * q) =
        2 * q * ((v - u) * (u * v + R ^ 2 - q ^ 2)) := by ring
    have hprod := mul_nonneg (by positivity : 0 ≤ 2 * q) hp
    linarith
  exact div_le_div_of_nonneg_right (Real.arccos_le_arccos hratio) Real.pi_pos.le

theorem capacity_antitone {q u v : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hu : 0 < u) (huv : u ≤ v) : capacity q v ≤ capacity q u :=
  width_antitone_distance hq hq1 hu huv

theorem capacity_full {q d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hfull : d + q ≤ 1) : capacity q d = 1 := by
  have hratio : (d ^ 2 + q ^ 2 - (1 : ℝ) ^ 2) / (2 * d * q) ≤ -1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * d * q)).mpr
    nlinarith [sq_nonneg (d + q)]
  unfold capacity width
  rw [Real.arccos_eq_pi.mpr hratio, div_self Real.pi_ne_zero]

theorem capacity_empty {q d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hempty : 1 + q ≤ d) : capacity q d = 0 := by
  have hratio : 1 ≤ (d ^ 2 + q ^ 2 - (1 : ℝ) ^ 2) / (2 * d * q) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * d * q)).mpr
    nlinarith [sq_nonneg (d - q)]
  unfold capacity width
  rw [Real.arccos_eq_zero.mpr hratio, zero_div]


end
end DiskCovering.Geometry.Circle.CircleDiskCapacity
