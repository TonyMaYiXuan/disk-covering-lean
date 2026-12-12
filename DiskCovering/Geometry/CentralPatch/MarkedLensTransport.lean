module

public import DiskCovering.Geometry.CentralPatch.MarkedLensAngle
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle

@[expose] public section

/-!
Transport of the normalized marked lens to the original physical points.
The same owner supplies its one polar direction and radial lower bound.
Each actual face may supply its own witness in the common marked lens.
-/

namespace DiskCovering.Geometry.CentralPatch.MarkedLensCone
open DiskCovering.Geometry.Basic (cross dot length sqNorm vsmul)

open Wheel.PolarChordDistance Wheel.RelativeBoundaryAngle DiskCovering.Geometry.CentralPatch.DiskRayCone DiskCovering.Geometry.UnitDiskVoronoi
open Wheel.WheelTriangleGeometry
noncomputable section

def normalizedFrame (R Q : ℝ) (p : Point) : Point :=
  vsmul (1/R) (frame (unitPoint Q) p)

theorem normalizedFrame_sqDist (R Q : ℝ) (p q : Point) :
    sqDist (normalizedFrame R Q p) (normalizedFrame R Q q)=
      (1/R)^2*sqDist p q := by
  simp only [normalizedFrame,sqDist_smul,frame_sqDist (unitPoint_sqNorm Q)]

theorem normalizedFrame_sqNorm (R Q : ℝ) (p : Point) :
    sqNorm (normalizedFrame R Q p)=(1/R)^2*sqNorm p := by
  calc
    _ = (1/R)^2*sqNorm (frame (unitPoint Q) p) := by
      dsimp [normalizedFrame,sqNorm,vsmul]
      ring
    _ = _ := by rw [frame_sqNorm (unitPoint_sqNorm Q)]

theorem normalizedFrame_owner {O : Point} {R : ℝ} (hO : 0 < length O) :
    normalizedFrame R (phase O) O=(length O/R,0) := by
  have hx := congrArg Prod.fst (phase_rep O hO)
  have hy := congrArg Prod.snd (phase_rep O hO)
  change O.1=length O*Real.cos (phase O) at hx
  change O.2=length O*Real.sin (phase O) at hy
  apply Prod.ext
  · dsimp [normalizedFrame,vsmul,frame,dot,unitPoint,polarPoint]
    rw [hx,hy]
    calc
      _ = (length O/R)*((Real.cos (phase O))^2+(Real.sin (phase O))^2) := by ring
      _ = length O/R := by rw [Real.cos_sq_add_sin_sq,mul_one]
  · dsimp [normalizedFrame,vsmul,frame,cross,unitPoint,polarPoint]
    rw [hx,hy]
    ring

theorem normalizedFrame_ray (R Q scale t : ℝ) :
    normalizedFrame R Q (vsmul scale (boundaryPoint t))=
      vsmul (scale/R) (boundaryPoint (t-Q/(2*Real.pi))) := by
  have he : 2*Real.pi*(t-Q/(2*Real.pi))=2*Real.pi*t-Q := by
    field_simp [Real.pi_ne_zero]
  apply Prod.ext <;>
    dsimp [normalizedFrame,vsmul,frame,dot,cross,unitPoint,polarPoint,boundaryPoint]
  · rw [he,Real.cos_sub]
    ring
  · rw [he,Real.sin_sub]
    ring

theorem normalizedFrame_ball {p q : Point} {R Q : ℝ}
    (hR : 0 < R) (h : sqDist p q ≤ R^2) :
    sqDist (normalizedFrame R Q p) (normalizedFrame R Q q) ≤ 1 := by
  rw [normalizedFrame_sqDist]
  calc
    _ ≤ (1/R)^2*R^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 1 := by field_simp [hR.ne']

theorem periodicCap_translate (Q width t : ℝ) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap 0 width (t-Q/(2*Real.pi)) ↔
      FiniteComplex.FiniteCircularCaps.PeriodicCap (Q/(2*Real.pi)) width t := by
  simp only [FiniteComplex.FiniteCircularCaps.PeriodicCap,sub_zero]

/-- A full physical M cone.  The value T is bounded by this same owner's
actual radius; it is never substituted for an unrelated point or arc. -/
theorem physical_lens_cap {O w p : Point} {R T scale t : ℝ}
    (hR : 0 < R) (hT : 11/4 ≤ T) (hTO : T ≤ length O/R)
    (hO3 : length O ≤ 3*R)
    (hw0 : sqNorm w ≤ 4*R^2) (hwO : sqDist w O ≤ R^2)
    (hpw : sqDist p w ≤ R^2)
    (hscale : 0 < scale) (hray : p=vsmul scale (boundaryPoint t)) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (center O) (aperture T) t := by
  let d := length O/R
  have hd : 11/4 ≤ d := hT.trans hTO
  have hd' : d ≤ 3 := (div_le_iff₀ hR).2 hO3
  have hO : 0 < length O := by
    have hh := (le_div_iff₀ hR).1 hd
    nlinarith
  let W := normalizedFrame R (phase O) w
  let P := normalizedFrame R (phase O) p
  have hW0 : sqNorm W ≤ 4 := by
    dsimp only [W]
    rw [normalizedFrame_sqNorm]
    calc
      _ ≤ (1/R)^2*(4*R^2) := mul_le_mul_of_nonneg_left hw0 (sq_nonneg _)
      _ = 4 := by field_simp [hR.ne']
  have hWO : sqDist W (d,0) ≤ 1 := by
    have hh := normalizedFrame_ball (Q := phase O) hR hwO
    rw [normalizedFrame_owner hO] at hh
    exact hh
  have hPW : sqDist P W ≤ 1 := normalizedFrame_ball hR hpw
  have hPray : P=vsmul (scale/R) (boundaryPoint (t-phase O/(2*Real.pi))) := by
    dsimp [P]
    rw [hray,normalizedFrame_ray]
  have hc := lens_ray_cap hd hd' hW0 hWO hPW (div_pos hscale hR) hPray
  have hmono : aperture d ≤ aperture T :=
    div_le_div_of_nonneg_right (halfAngle_antitone hT hTO) Real.pi_pos.le
  have hlarge := periodicCap_mono hmono hc
  exact (periodicCap_translate (phase O) (aperture T) t).1 hlarge

theorem normalizedFrame_angle {R Q : ℝ} {p q : Point}
    (hR : 0 < R) (hp : 0 < length p) (hq : 0 < length q) :
    Basic.VectorAngle.angle (normalizedFrame R Q p) (normalizedFrame R Q q)=
      Basic.VectorAngle.angle p q := by
  have hf := unitPoint_sqNorm Q
  have hfp : 0 < length (frame (unitPoint Q) p) := by rw [frame_length hf]; exact hp
  have hfq : 0 < length (frame (unitPoint Q) q) := by rw [frame_length hf]; exact hq
  dsimp [normalizedFrame]
  rw [Wheel.RelativeLiftAngle.angle_smul (by positivity : 0 < 1/R)
    (by positivity : 0 < 1/R) hfp hfq]
  simp only [Basic.VectorAngle.angle,frame_dot hf,frame_length hf]

/-- The same physical M cone stated directly as the ordinary vector angle.
This is the endpoint form consumed by the radial rectangle certificates. -/
theorem physical_lens_angle {O w y : Point} {R T : ℝ}
    (hR : 0 < R) (hT : 11/4 ≤ T) (hTO : T ≤ length O/R)
    (hO3 : length O ≤ 3*R)
    (hw0 : sqNorm w ≤ 4*R^2) (hwO : sqDist w O ≤ R^2)
    (hyw : sqDist y w ≤ R^2) (hy : 0 < length y) :
    Basic.VectorAngle.angle O y/Real.pi ≤ aperture T := by
  let d := length O/R
  have hd : 11/4 ≤ d := hT.trans hTO
  have hd' : d ≤ 3 := (div_le_iff₀ hR).2 hO3
  have hd0 : 0 < d := by linarith
  have hO : 0 < length O := by
    have hh := (le_div_iff₀ hR).1 hd
    nlinarith
  let W := normalizedFrame R (phase O) w
  let Y := normalizedFrame R (phase O) y
  have hW0 : sqNorm W ≤ 4 := by
    dsimp only [W]
    rw [normalizedFrame_sqNorm]
    calc
      _ ≤ (1/R)^2*(4*R^2) := mul_le_mul_of_nonneg_left hw0 (sq_nonneg _)
      _ = 4 := by field_simp [hR.ne']
  have hWO : sqDist W (d,0) ≤ 1 := by
    have hh := normalizedFrame_ball (Q := phase O) hR hwO
    rw [normalizedFrame_owner hO] at hh
    exact hh
  have hYW : sqDist Y W ≤ 1 := normalizedFrame_ball hR hyw
  obtain ⟨ha,hb,hcircle,hi⟩ := canonical_parameters hd hd'
  obtain ⟨hYx,hYw⟩ := lens_direction_wedge hd hd' ha hb hcircle hi hW0 hWO hYW
  have htrig := halfAngle_trig hd hd'
  rw [← htrig.1,← htrig.2] at hYw
  have hwindow := window_of_wedge hYx (halfAngle_mem hd hd') hYw
  have hproj : 0 < dot (unitPoint 0) Y := by simpa [unitPoint,polarPoint,dot] using hYx
  have hYlen := length_pos_of_projection hproj
  have hunit := Wheel.RelativeLiftAngle.angle_unit_eq_abs_lift hproj
  have hscale : Basic.VectorAngle.angle (d,0) Y=Basic.VectorAngle.angle (unitPoint 0) Y := by
    have hh := Wheel.RelativeLiftAngle.angle_smul (p := unitPoint 0) (q := Y)
      hd0 (by norm_num : (0 : ℝ) < 1)
      (by simpa only [unitPoint_length] using (by norm_num : (0 : ℝ) < 1)) hYlen
    simpa [unitPoint,polarPoint,vsmul] using hh
  have hactual : Basic.VectorAngle.angle (d,0) Y=Basic.VectorAngle.angle O y := by
    have hh := normalizedFrame_angle (Q := phase O) hR hO hy
    rw [normalizedFrame_owner hO] at hh
    exact hh
  have hangle : Basic.VectorAngle.angle O y ≤ halfAngle d := by
    rw [← hactual,hscale,hunit]
    simpa using hwindow
  exact div_le_div_of_nonneg_right
    (hangle.trans (halfAngle_antitone hT hTO)) Real.pi_pos.le

end
end DiskCovering.Geometry.CentralPatch.MarkedLensCone
