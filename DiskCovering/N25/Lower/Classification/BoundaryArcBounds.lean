module

public import DiskCovering.N25.Lower.Geometry.RadialLensGeometry
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.Geometry.Radial.BoundaryPathSpan
public import DiskCovering.N25.Lower.Classification.Preparation

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.BoundaryArcBounds
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqDist_eq)

open scoped BigOperators

def upperRadius : ℚ := 23914631173811 / 100000000000000
def boundaryArcCap : ℚ := 768676 / 10000000
def arcSineLo : ℚ := 2391464391910844 / 10000000000000000
def arcSineHi : ℚ := arcSineLo + 1 / 10000000000000000

theorem arc_sine_check : Exact.Interval.RationalTrig.checkSinTurn
    (boundaryArcCap / 2) arcSineLo arcSineHi = true := by
  exact DiskCovering.N25.Lower.Classification.AngularCaps.sine_check 0

theorem upperRadius_lt_arc_sine :
    (upperRadius : ℝ) < Real.sin (Real.pi * (boundaryArcCap : ℝ)) :=
  DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check arc_sine_check
    (by norm_num [upperRadius, arcSineLo])

variable {R : ℝ} (D : RadialStrictVoronoiCover 25 R)

/-- Arc indices are the owner indices of the supplied actual boundary cycle. -/
theorem arc_lt_cap (hR : R ≤ (upperRadius : ℝ)) (i : Fin D.B) :
    (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i < (boundaryArcCap : ℝ) :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [boundaryArcCap])
    ((D.rho_lt.trans_le hR).trans upperRadius_lt_arc_sine) i

theorem arc_le_arcsin_U (hR : R ≤ (upperRadius : ℝ)) (i : Fin D.B) :
    (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i ≤ Real.arcsin (upperRadius : ℝ) / Real.pi :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D) (D.rho_lt.le.trans hR) i

theorem boundary_count_gt (hR : R ≤ (upperRadius : ℝ)) :
    13 < D.B :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D) (by norm_num [boundaryArcCap]) (arc_lt_cap D hR)
    (by norm_num [boundaryArcCap])

/-- The deficit keeps the original owner order. Use `boundaryArcCap` or a
larger cap required by the consuming certificate. -/
noncomputable abbrev cappedDeficit (cap : ℚ) (i : Fin D.B) : ℝ :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arcDeficit D) (cap : ℝ) i

private theorem arc_lt_of_cap_le (hR : R ≤ (upperRadius : ℝ))
    {cap : ℚ} (hcap : boundaryArcCap ≤ cap) (i : Fin D.B) : (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i < (cap : ℝ) :=
  (arc_lt_cap D hR i).trans_le (by exact_mod_cast hcap)

theorem capped_slack_pos (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) : 0 < (D.B : ℝ) * (cap : ℝ) - 1 :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.deficit_slack_pos D) (arc_lt_of_cap_le D hR hcap)

theorem cappedDeficit_nonneg (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) (i : Fin D.B) : 0 ≤ cappedDeficit D cap i :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arcDeficit_nonneg D) (capped_slack_pos D hR cap hcap)
    (fun j => (arc_lt_of_cap_le D hR hcap j).le) i

theorem cappedDeficit_le (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) (i : Fin D.B) :
    cappedDeficit D cap i ≤ (cap : ℝ) / ((D.B : ℝ) * (cap : ℝ) - 1) :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arcDeficit_le D) (capped_slack_pos D hR cap hcap) i

theorem cappedDeficit_sum (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) : ∑ i, cappedDeficit D cap i = 1 :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arcDeficit_sum D) (capped_slack_pos D hR cap hcap)

theorem arc_from_cappedDeficit (hR : R ≤ (upperRadius : ℝ))
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) (i : Fin D.B) :
    (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i = (cap : ℝ) - ((D.B : ℝ) * (cap : ℝ) - 1) * cappedDeficit D cap i :=
  (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_eq_of_deficit D) (capped_slack_pos D hR cap hcap) i

/-- Short walks on this same coverage constrain the cyclic separation of their
two real owners. The two endpoints of each responsibility interval and the
closing seam are those of the supplied boundary cycle. -/
theorem short_owner_span {ρ : ℝ} (C : Prepared25 ρ) (k : Fin 4) (m : ℕ)
    (budget : DiskCovering.N25.Lower.Classification.AngularCaps.cap k + (m : ℚ) * DiskCovering.N25.Lower.Candidate.gapCap < 1)
    (hm : m + 2 ≤ C.boundary.count) (hn : C.boundary.count ≤ 2*m)
    {i j : Fin C.boundary.count}
    (p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center).Walk
      (C.boundary.owner i) (C.boundary.owner j)) (hp : p.length ≤ k.val) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j ≤ C.boundary.count - m - 2 := by
  let θ : ℝ := 2*Real.pi*(DiskCovering.N25.Lower.Classification.AngularCaps.cap k : ℝ)
  have hc0 : (0 : ℝ) < (DiskCovering.N25.Lower.Classification.AngularCaps.cap k : ℝ) := by
    exact_mod_cast (DiskCovering.N25.Lower.Classification.AngularCaps.finite_facts k).1
  have hch : (DiskCovering.N25.Lower.Classification.AngularCaps.cap k : ℝ) < 1/2 := by
    have cast : (DiskCovering.N25.Lower.Classification.AngularCaps.cap k : ℝ) < ((1/2 : ℚ) : ℝ) :=
      (Rat.cast_lt (K := ℝ)).2 (DiskCovering.N25.Lower.Classification.AngularCaps.finite_facts k).2.1
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using cast
  have hθ : θ ≤ Real.pi := by
    dsimp [θ]
    nlinarith [mul_lt_mul_of_pos_left hch Real.pi_pos]
  have hbudget : (DiskCovering.N25.Lower.Classification.AngularCaps.cap k : ℝ) + (m : ℝ)*(DiskCovering.N25.Lower.Candidate.gapCap : ℝ) < 1 := by
    exact_mod_cast budget
  have hb : θ + (m : ℝ)*(2*Real.pi*(DiskCovering.N25.Lower.Candidate.gapCap : ℝ)) < 2*Real.pi := by
    dsimp [θ]
    nlinarith only [mul_lt_mul_of_pos_left hbudget (show 0 < 2*Real.pi by positivity)]
  have hs : ((k.val : ℝ)+1)*radius < Real.sin (θ/2) := by
    have he : θ/2 = Real.pi*(DiskCovering.N25.Lower.Classification.AngularCaps.cap k : ℝ) := by dsimp [θ]; ring
    rw [he]
    simpa only [Nat.cast_add, Nat.cast_one] using DiskCovering.N25.Lower.Classification.AngularCaps.radius_lt_sine_cap k
  exact DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span C.boundary C.cover
    C.radius_lt.le (by norm_num [DiskCovering.N25.Lower.Candidate.gapCap])
    (fun t => (C.gap_lt_cap t).le) (show 0 ≤ θ by dsimp [θ]; positivity)
    hθ hs hb hm hn p hp

/-- Normalized radii of the endpoints of one actual rod. Subtracting the
same radial amount from both endpoints preserves their radial difference
and decreases their squared distance at their fixed polar angle. -/
theorem lens_radial_difference {R M q γ : ℝ} (hR : 1 < R) (hRM : R ≤ M)
    (hq : 0 ≤ q) (hc : 0 ≤ Real.cos γ)
    (hd : q^2 + M^2 - 2*q*M*Real.cos γ ≤ 1) :
    DiskCovering.N25.Lower.Energy.RadialLens.value R γ - R ≤ q - M := by
  have hM : 0 ≤ M := by linarith
  have hcoef : 0 ≤ 1 - Real.cos γ := sub_nonneg.mpr (Real.cos_le_one γ)
  have hsq : (M-q)^2 ≤ 1 := by
    nlinarith only [hd, mul_nonneg (mul_nonneg hq hM) hcoef]
  have hdiff : M-q ≤ 1 := by
    by_contra! hn
    have hp := mul_pos (show 0 < M-q-1 by linarith) (show 0 < M-q+1 by linarith)
    nlinarith only [hp, hsq]
  let q' := q-M+R
  have hq' : 0 ≤ q' := by dsimp [q']; linarith
  have hprod : q'*R ≤ q*M :=
    mul_le_mul (by dsimp [q']; linarith) hRM (by linarith) hq
  have hpay := mul_le_mul_of_nonneg_right hprod hcoef
  have hshift : q'^2 + R^2 - 2*q'*R*Real.cos γ ≤ 1 := by
    dsimp [q'] at hpay ⊢
    nlinarith only [hpay,hd]
  have hl := DiskCovering.N25.Lower.Energy.RadialLens.lower_of_distance hR (le_refl R) hq' hc hshift
  dsimp [q'] at hl
  linarith

section RodTangent

open Set DiskCovering.N25.Lower.Energy.RadialLens DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Radial.RadialNormalization

/-- The interior angular tangent bounds the entire closed physical domain. -/
theorem fixed_ray_tangent {R γ₀ γ : ℝ} (h₀ : Interior R γ₀) (h : Domain R γ) :
    value R γ₀ + angular R γ₀ * (γ-γ₀) ≤ value R γ := by
  let g := mix γ₀ γ
  let d := γ-γ₀
  let f := fun t : ℝ => value R (g t)
  let fp := fun t : ℝ => firstRaw R 0 (g t) d
  let fpp := fun t : ℝ => secondRaw R 0 0 (g t) d
  have hg (t : ℝ) : HasDerivAt g d t := mix_deriv γ₀ γ t
  have near (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : Interior R (g t) := by
    have ht1 : 0<1-t := by linarith [ht.2]
    refine ⟨h.1,abs_lt.mpr ⟨?_,?_⟩⟩
    · have ha := (abs_lt.mp h₀.2).1
      have hb := (abs_le.mp h.2).1
      dsimp only [g,mix]
      nlinarith [mul_pos ht1 (show 0<γ₀+Real.arcsin (1/R) by linarith),
        mul_nonneg ht.1 (show 0≤γ+Real.arcsin (1/R) by linarith)]
    · have ha := (abs_lt.mp h₀.2).2
      have hb := (abs_le.mp h.2).2
      dsimp only [g,mix]
      nlinarith [mul_pos ht1 (show 0<Real.arcsin (1/R)-γ₀ by linarith),
        mul_nonneg ht.1 (show 0≤Real.arcsin (1/R)-γ by linarith)]
  have hf (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivAt f (fp t) t :=
    hasDerivAt_value (hasDerivAt_const t R) (hg t) (radicand_pos (near t ht))
  have hfp (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivAt fp (fpp t) t :=
    hasDerivAt_firstRaw (hasDerivAt_const t R) rfl (hasDerivAt_const t (0:ℝ))
      (hg t) (radicand_pos (near t ht))
  have hsign (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ fpp t := by
    dsimp [fpp]
    rw [secondRaw_eq (near t ht)]
    simpa using mul_nonneg (angularAngular_pos (near t ht)).le (sq_nonneg d)
  have hc : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=fp) (f'':=fpp) (convex_Icc 0 1)
    · dsimp [f,g,mix,value,root]
      fun_prop
    · intro t ht
      have hi : t∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
      exact (hf t ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
    · intro t ht
      have hi : t∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
      exact (hfp t ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
    · intro t ht
      have hi : t∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
      exact hsign t ⟨hi.1.le,hi.2⟩
  have out := hc.le_slope_of_hasDerivAt (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) (show (0:ℝ)<1 by norm_num)
    (hf 0 (by norm_num))
  simp only [slope,vsub_eq_sub,sub_zero,inv_one,one_smul] at out
  simp [f,fp,g,d,mix,firstRaw_eq] at out
  linarith

theorem lens_tangent_difference {R M q γ₀ γ : ℝ} (h₀ : Interior R γ₀) (h : Domain R γ)
    (hM : R ≤ M) (hq : 0 ≤ q)
    (hd : q ^ 2 + M ^ 2 - 2 * q * M * Real.cos γ ≤ 1) :
    value R γ₀ - R + angular R γ₀ * (γ-γ₀) ≤ q - M := by
  have hlow := lens_radial_difference h.1 hM hq (cos_pos h).le hd
  linarith [fixed_ray_tangent h₀ h]

/-- Evaluate the supporting line on the original, ordered pair of Euclidean points. -/
theorem rod_tangent_difference {w p : Point} {L R γ₀ : ℝ} (hL : 0 < L)
    (h₀ : Interior R γ₀) (hfar : L*R ≤ length w) (hrod : sqDist w p ≤ L^2) :
    value R γ₀ - R + angular R γ₀ * (DiskCovering.Geometry.Basic.SignedAngle.value w p-γ₀) ≤
      length p/L - length w/L := by
  have hR : 1<R := h₀.1
  have hr : R≤length w/L := (le_div_iff₀ hL).mpr (by linarith [hfar])
  have hv := disk_center_view_bound hL.le
    (show L<L*R by nlinarith [mul_pos hL (sub_pos.mpr hR)]) hfar hrod
  have he : L/(L*R)=1/R := by field_simp [hL.ne',show R≠0 by linarith]
  rw [he] at hv
  have hd : Domain R (DiskCovering.Geometry.Basic.SignedAngle.value w p) := by
    refine ⟨hR,?_⟩
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
    exact (div_le_div_iff_of_pos_right (by positivity : 0<2*Real.pi)).mp hv
  have hgram := DiskCovering.Geometry.Basic.SignedAngle.gram_value w p
  have hid : (length p/L)^2+(length w/L)^2-
      2*(length p/L)*(length w/L)*Real.cos (DiskCovering.Geometry.Basic.SignedAngle.value w p)=sqDist w p/L^2 := by
    field_simp [hL.ne']
    rw [length_sq,length_sq,sqDist_eq,hgram]
    ring
  apply lens_tangent_difference h₀ hd hr (div_nonneg (length_nonneg _) hL.le)
  rw [hid]
  exact (div_le_one (sq_pos_of_pos hL)).mpr hrod

end RodTangent

theorem two_step_owner_span {ρ : ℝ} (C : Prepared25 ρ) {i j : Fin C.boundary.count}
    (p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center).Walk
      (C.boundary.owner i) (C.boundary.owner j)) (hp : p.length ≤ 2) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j ≤ C.boundary.count - 9 - 2 := by
  have hl := C.boundary_lower
  have hu := C.boundary_upper
  exact short_owner_span C 2 9 (by norm_num [DiskCovering.N25.Lower.Classification.AngularCaps.cap, DiskCovering.N25.Lower.Candidate.gapCap])
    (by omega) (by omega) p hp

end DiskCovering.N25.Lower.Classification.BoundaryArcBounds
