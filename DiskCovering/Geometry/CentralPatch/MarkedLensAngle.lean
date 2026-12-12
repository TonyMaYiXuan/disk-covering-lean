module

public import DiskCovering.Geometry.CentralPatch.MarkedLensCone

@[expose] public section

/-!
The marked lens support half-planes become one actual circular cap.
The radius-zero seam and the degenerate d=3 lens endpoint are included by
the algebraic theorem in MarkedLensCone; no limiting premise is added here.
-/

namespace DiskCovering.Geometry.CentralPatch.MarkedLensCone
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm vsmul)

open Wheel.PolarChordDistance Wheel.RelativeBoundaryAngle DiskCovering.Geometry.CentralPatch.DiskRayCone DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

def intersectionX (d : ℝ) : ℝ := (d^2+3)/(2*d)
def intersectionY (d : ℝ) : ℝ := Real.sqrt (4-(intersectionX d)^2)
def halfAngle (d : ℝ) : ℝ := Real.arccos ((d^2+3)/(4*d))+Real.pi/6
def aperture (d : ℝ) : ℝ := halfAngle d/Real.pi

theorem canonical_parameters {d : ℝ} (hd : 11/4 ≤ d) (hd' : d ≤ 3) :
    0 ≤ intersectionX d ∧ 0 ≤ intersectionY d ∧
    (intersectionX d)^2+(intersectionY d)^2=4 ∧
    2*d*intersectionX d=d^2+3 := by
  have hd0 : 0 < d := by linarith
  have ha0 : 0 ≤ intersectionX d := by dsimp [intersectionX]; positivity
  have hroot : (d-1)*(d-3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have ha2 : intersectionX d ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*d)).2
    nlinarith
  have hrad : 0 ≤ 4-(intersectionX d)^2 := by nlinarith
  refine ⟨ha0,Real.sqrt_nonneg _,?_,?_⟩
  · have hs := Real.sq_sqrt hrad
    change (intersectionX d)^2+(Real.sqrt (4-(intersectionX d)^2))^2=4
    linarith
  · dsimp [intersectionX]
    field_simp [hd0.ne']

theorem halfAngle_trig {d : ℝ} (hd : 11/4 ≤ d) (hd' : d ≤ 3) :
    Real.cos (halfAngle d)=coneCos (intersectionX d) (intersectionY d) ∧
    Real.sin (halfAngle d)=coneSin (intersectionX d) (intersectionY d) := by
  obtain ⟨ha,hb,hcircle,hi⟩ := canonical_parameters hd hd'
  have hbounds := intersection_bounds hd hd' ha hb hcircle hi
  let a := intersectionX d
  let b := intersectionY d
  have hd0 : d ≠ 0 := by linarith
  have he : (d^2+3)/(4*d)=a/2 := by
    dsimp [a,intersectionX]
    field_simp [hd0]
    ring
  have hdom : -1 ≤ a/2 ∧ a/2 ≤ 1 := ⟨by linarith,by linarith [hbounds.2.1]⟩
  have hc : Real.cos (Real.arccos (a/2))=a/2 := Real.cos_arccos hdom.1 hdom.2
  have hs0 : 0 ≤ Real.sin (Real.arccos (a/2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hs : Real.sin (Real.arccos (a/2))=b/2 := by
    have hunit := Real.sin_sq_add_cos_sq (Real.arccos (a/2))
    rw [hc] at hunit
    change a^2+b^2=4 at hcircle
    change 0 ≤ b at hb
    nlinarith
  constructor
  · dsimp [halfAngle]
    rw [he,Real.cos_add,hc,hs,Real.cos_pi_div_six,Real.sin_pi_div_six]
    dsimp [coneCos]
    ring
  · dsimp [halfAngle]
    rw [he,Real.sin_add,hc,hs,Real.cos_pi_div_six,Real.sin_pi_div_six]
    dsimp [coneSin]
    ring

theorem halfAngle_mem {d : ℝ} (hd : 11/4 ≤ d) (hd' : d ≤ 3) :
    halfAngle d ∈ Set.Icc (0 : ℝ) (Real.pi/2) := by
  obtain ⟨ha,hb,hcircle,hi⟩ := canonical_parameters hd hd'
  have hbounds := intersection_bounds hd hd' ha hb hcircle hi
  have hd0 : d ≠ 0 := by linarith
  have he : (d^2+3)/(4*d)=intersectionX d/2 := by
    dsimp [intersectionX]
    field_simp [hd0]
    ring
  have harg : Real.cos (Real.pi/3) ≤ (d^2+3)/(4*d) := by
    rw [he,Real.cos_pi_div_three]
    linarith [hbounds.1]
  have hβ := Real.arccos_le_arccos harg
  rw [Real.arccos_cos (by positivity : 0 ≤ Real.pi/3)
    (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi)] at hβ
  have hβ0 := Real.arccos_nonneg ((d^2+3)/(4*d))
  dsimp [halfAngle]
  constructor <;> linarith [Real.pi_pos]

theorem halfAngle_antitone {T d : ℝ}
    (hT : 11/4 ≤ T) (hTd : T ≤ d) : halfAngle d ≤ halfAngle T := by
  have hT0 : 0 < T := by linarith
  have hd0 : 0 < d := hT0.trans_le hTd
  have hprod : 0 ≤ (d-T)*(d*T-3) := by
    apply mul_nonneg (sub_nonneg.mpr hTd)
    have hh := mul_le_mul_of_nonneg_right hTd hT0.le
    nlinarith
  have harg : (T^2+3)/(4*T) ≤ (d^2+3)/(4*d) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have h := Real.arccos_le_arccos harg
  dsimp [halfAngle]
  linarith

theorem aperture_mem {d : ℝ} (hd : 11/4 ≤ d) (hd' : d ≤ 3) :
    aperture d ∈ Set.Icc (0 : ℝ) 1 := by
  have h := halfAngle_mem hd hd'
  refine ⟨div_nonneg h.1 Real.pi_pos.le,?_⟩
  apply (div_le_iff₀ Real.pi_pos).2
  linarith [h.2, Real.pi_pos]

/-- Convert an actual cone inequality into the explicit half-plane polar
lift.  Both possible signs of the endpoint's second coordinate are kept. -/
theorem window_of_wedge {p : Point} {θ : ℝ}
    (hp : 0 < p.1) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi/2))
    (hw : Real.cos θ*|p.2| ≤ Real.sin θ*p.1) :
    |angleLift p 0| ≤ θ := by
  have hproj : 0 < dot (unitPoint 0) p := by simpa [unitPoint,polarPoint,dot] using hp
  have hlen := length_pos_of_projection hproj
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos,hθ.1],hθ.2⟩
  have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (by linarith [hθ.2,Real.pi_pos])
  have hmul := mul_le_mul hw hw (mul_nonneg hc0 (abs_nonneg _))
    (mul_nonneg hs0 hp.le)
  have hnorm := length_sq p
  have hcircle := Real.sin_sq_add_cos_sq θ
  have hid : (Real.sin θ*length p)^2-p.2^2 =
      (Real.sin θ*p.1)^2-(Real.cos θ*|p.2|)^2 := by
    have hss := congrArg (fun z : ℝ => (Real.sin θ)^2*z) hnorm
    have hcc := congrArg (fun z : ℝ => p.2^2*z) hcircle
    dsimp [sqNorm] at hss
    simp only [mul_pow, sq_abs]
    nlinarith
  have hratio : |p.2|/length p ≤ Real.sin θ := by
    apply (div_le_iff₀ hlen).2
    have hsn : 0 ≤ Real.sin θ*length p := mul_nonneg hs0 hlen.le
    nlinarith [sq_abs p.2,abs_nonneg p.2]
  have hrs : |relativeSine p 0| ≤ Real.sin θ := by
    simpa [relativeSine,unitPoint,polarPoint,cross,abs_div,abs_of_pos hlen] using hratio
  have hneg := Real.arcsin_le_arcsin (abs_le.mp hrs).1
  have hpos := Real.arcsin_le_arcsin (abs_le.mp hrs).2
  have hinv : Real.arcsin (Real.sin θ)=θ := Real.arcsin_sin
    (by linarith [hθ.1,Real.pi_pos]) hθ.2
  rw [Real.arcsin_neg,hinv] at hneg
  rw [hinv] at hpos
  simpa [angleLift] using abs_le.mpr ⟨hneg,hpos⟩

theorem lens_ray_cap {d : ℝ} {w p : Point} {scale t : ℝ}
    (hd : 11/4 ≤ d) (hd' : d ≤ 3)
    (hw0 : sqNorm w ≤ 4) (hwO : sqDist w (d,0) ≤ 1)
    (hpw : sqDist p w ≤ 1)
    (hscale : 0 < scale) (hray : p=vsmul scale (boundaryPoint t)) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap 0 (aperture d) t := by
  obtain ⟨ha,hb,hcircle,hi⟩ := canonical_parameters hd hd'
  obtain ⟨hpx,hwedge⟩ := lens_direction_wedge hd hd' ha hb hcircle hi hw0 hwO hpw
  have htrig := halfAngle_trig hd hd'
  rw [← htrig.1,← htrig.2] at hwedge
  have hwindow := window_of_wedge hpx (halfAngle_mem hd hd') hwedge
  have hproj : 0 < dot (unitPoint 0) p := by simpa [unitPoint,polarPoint,dot] using hpx
  have hpi : Real.pi * aperture d = halfAngle d := by
    dsimp [aperture]
    field_simp [Real.pi_ne_zero]
  have hwindow' : |angleLift p 0-0| ≤ Real.pi*aperture d := by
    simpa only [sub_zero, hpi] using hwindow
  simpa using periodicCap_of_phase (angleLift_represents hproj) hray hscale hwindow'

end
end DiskCovering.Geometry.CentralPatch.MarkedLensCone
