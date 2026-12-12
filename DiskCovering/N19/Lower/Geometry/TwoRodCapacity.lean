module

public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
public import DiskCovering.N19.Lower.Energy.LensWitnessRadius

@[expose] public section

/-!
Actual two-unit-rod geometry for M and N.  The intermediate point is the
same physical witness on both rods.  Its radial upper bound is supplied
by the real middle center; the maxima are the proved witness-radius
inequalities, not an independent surrogate disk.
-/

namespace DiskCovering.N19.Lower.Geometry.TwoRodCapacity
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N19.Lower.Energy.TriangleCapacity DiskCovering.Energy.Analytic.TriangleCapacity
noncomputable section

theorem two_rod {r : ℝ} {o w x : Point} (hr : 0 ≤ r)
    (hw : sqDist w o ≤ r ^ 2) (hx : sqDist x w ≤ r ^ 2) :
    sqDist x o ≤ (2 * r) ^ 2 := by
  have hwlen : length (vsub w o) ≤ r := length_le_of_sq_le hr hw
  have hxlen : length (vsub x w) ≤ r := length_le_of_sq_le hr hx
  have ht := length_vsub_triangle x w o
  have hlen : length (vsub x o) ≤ 2 * r := by linarith
  have hsq := length_sq (vsub x o)
  have hn := length_nonneg (vsub x o)
  change length (vsub x o) ^ 2 = sqDist x o at hsq
  nlinarith

theorem witness_lower {r u : ℝ} {o w : Point} (hr : 0 ≤ r)
    (ho : r * u ≤ length o) (hw : sqDist w o ≤ r ^ 2) :
    r * (u - 1) ≤ length w := by
  have hrod : length (vsub o w) ≤ r := by
    rw [length_vsub_swap]
    exact length_le_of_sq_le hr hw
  have ht := length_vsub_triangle o w (0, 0)
  have hz (p : Point) : vsub p (0, 0) = p := by ext <;> simp [vsub]
  rw [hz o, hz w] at ht
  linarith

theorem angle_triangle {r u : ℝ} {o w x : Point}
    (hr : 0 < r) (hu : 2 < u) (ho : r * u ≤ length o)
    (hw : sqDist w o ≤ r ^ 2) (hx : sqDist x w ≤ r ^ 2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle o x ≤ DiskCovering.Geometry.Basic.VectorAngle.angle o w + DiskCovering.Geometry.Basic.VectorAngle.angle w x := by
  have hwlow := witness_lower hr.le ho hw
  have hwo : r < length w := by nlinarith
  have hoo : r < length o := by nlinarith
  have hw0 : 0 < length w := hr.trans hwo
  have ho0 : 0 < length o := hr.trans hoo
  have hx0 := DiskCovering.Geometry.Rod.AngularWitness.endpoint_length_pos hr.le hwo hx
  have hα : DiskCovering.Geometry.Basic.VectorAngle.angle o w ≤ Real.pi / 2 :=
    (DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap hr.le hoo hw).trans (Real.arcsin_le_pi_div_two _)
  have hβ : DiskCovering.Geometry.Basic.VectorAngle.angle x w ≤ Real.pi / 2 := by
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm x w]
    exact (DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap hr.le hwo hx).trans
      (Real.arcsin_le_pi_div_two _)
  have h := DiskCovering.Geometry.Rod.AngularWitness.cap_pair ho0 hx0 hw0
    (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc o w).1 hα (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc x w).1 hβ
    (by rw [DiskCovering.Geometry.Basic.VectorAngle.gram o w]) (by rw [DiskCovering.Geometry.Basic.VectorAngle.gram x w])
  simpa only [DiskCovering.Geometry.Basic.VectorAngle.angle_symm x w] using h

theorem cap_endpoint {r u : ℝ} {o w x : Point}
    (hr : 0 < r) (hu : 2 < u) (ho : r * u ≤ length o)
    (hw : sqDist w o ≤ r ^ 2) (hx : sqDist x w ≤ r ^ 2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle o x / Real.pi ≤ Real.arcsin (2 / u) / Real.pi := by
  have hfar : 2 * r < length o := by nlinarith
  have ho0 : 0 < length o := by nlinarith
  have hu0 : 0 < u := by linarith
  have hratio : (2 * r) / length o ≤ 2 / u := by
    apply (div_le_div_iff₀ ho0 hu0).mpr
    nlinarith
  exact div_le_div_of_nonneg_right
    ((DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by positivity : 0 ≤ 2 * r) hfar
      (two_rod hr.le hw hx)).trans (Real.arcsin_le_arcsin hratio)) Real.pi_pos.le

theorem lens_endpoint {r u D : ℝ} {o w x : Point}
    (hr : 0 < r) (hu : 2 < u) (ho : r * u ≤ length o)
    (hw : sqDist w o ≤ r ^ 2) (hx : sqDist x w ≤ r ^ 2)
    (hupper : length w ≤ r * D) (hD : D ^ 2 + 3 ≤ u ^ 2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle o x / Real.pi ≤ e u D + cap D := by
  let s := length w / r
  have hlow := witness_lower hr.le ho hw
  have hus : u - 1 ≤ s := (le_div_iff₀ hr).mpr (by nlinarith)
  have hsD : s ≤ D := (div_le_iff₀ hr).mpr (by nlinarith)
  have hs1 : 1 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hD0 : 0 < D := hs0.trans_le hsD
  have hsq : s ^ 2 ≤ D ^ 2 := by
    have hp : 0 ≤ (D - s) * (D + s) :=
      mul_nonneg (sub_nonneg.mpr hsD) (by positivity)
    nlinarith
  have hslen : length w = r * s := by dsimp [s]; field_simp [hr.ne']
  have hfirst := DiskCovering.Energy.Analytic.RadialEndpointCapacity.endpoint hr (by linarith : 1 < u) hs0 ho hslen.le hw
  have hbranch : ¬u ^ 2 ≤ s ^ 2 + 1 := by linarith
  rw [DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile, ite_eq_right hbranch] at hfirst
  have hwfar : r < length w := by rw [hslen]; nlinarith
  have hratio : r / length w = 1 / s := by rw [hslen]; field_simp [hr.ne', hs0.ne']
  have hsecond := DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap hr.le hwfar hx
  rw [hratio] at hsecond
  have hsecond' : DiskCovering.Geometry.Basic.VectorAngle.angle w x / Real.pi ≤ cap s :=
    div_le_div_of_nonneg_right hsecond Real.pi_pos.le
  have htriangle := div_le_div_of_nonneg_right (angle_triangle hr hu ho hw hx) Real.pi_pos.le
  have hmax := DiskCovering.N19.Lower.Energy.TriangleCapacity.WitnessRadius.lens_monotone hu hD ⟨hus, hsD⟩
    ⟨hus.trans hsD, le_rfl⟩ hsD
  dsimp [DiskCovering.N19.Lower.Energy.TriangleCapacity.WitnessRadius.lens] at hmax
  rw [add_div] at htriangle
  linarith

theorem linked_endpoint {r u D d : ℝ} {o w x : Point}
    (hr : 0 < r) (hu : 2 < u) (hd : 0 < d)
    (ho : r * u ≤ length o) (hw : sqDist w o ≤ r ^ 2) (hx : sqDist x w ≤ r ^ 2)
    (hwupper : length w ≤ r * D) (hxupper : length x ≤ r * d)
    (hud : u ≤ d + 2) (hC : d ^ 2 + 1 < D ^ 2)
    (hBC : 2 * D ^ 2 + 2 ≤ u ^ 2 + d ^ 2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle o x / Real.pi ≤ e u D + e D d := by
  let s := length w / r
  have hlow := witness_lower hr.le ho hw
  have hus : u - 1 ≤ s := (le_div_iff₀ hr).mpr (by nlinarith)
  have hsD : s ≤ D := (div_le_iff₀ hr).mpr (by nlinarith)
  have hs1 : 1 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hD0 : 0 < D := hs0.trans_le hsD
  have hsq : s ^ 2 ≤ D ^ 2 := by
    have hp : 0 ≤ (D - s) * (D + s) :=
      mul_nonneg (sub_nonneg.mpr hsD) (by positivity)
    nlinarith
  have hslen : length w = r * s := by dsimp [s]; field_simp [hr.ne']
  have hfirst := DiskCovering.Energy.Analytic.RadialEndpointCapacity.endpoint hr (by linarith : 1 < u) hs0 ho hslen.le hw
  have hbranch : ¬u ^ 2 ≤ s ^ 2 + 1 := by linarith
  rw [DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile, ite_eq_right hbranch] at hfirst
  have hsecond := DiskCovering.Energy.Analytic.RadialEndpointCapacity.endpoint hr hs1 hd hslen.symm.le hxupper hx
  have htriangle := div_le_div_of_nonneg_right (angle_triangle hr hu ho hw hx) Real.pi_pos.le
  have hmax := DiskCovering.N19.Lower.Energy.TriangleCapacity.WitnessRadius.nested_bound hu hd hus hsD hud hC hBC
  change e u s + DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile s d ≤ e u D + e D d at hmax
  rw [add_div] at htriangle
  linarith

end
end DiskCovering.N19.Lower.Geometry.TwoRodCapacity
