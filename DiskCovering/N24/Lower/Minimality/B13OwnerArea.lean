module

public import DiskCovering.N24.Lower.Minimality.OwnerCount
public import DiskCovering.N24.Lower.B13.AreaCertificate
public import DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality.B13OwnerArea
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross length length_nonneg length_sq sqDist_eq sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.BoundaryCenterWinding Energy.SupportCapacity.UnitCircleFootprint Geometry.Basic.SignedAngle Geometry.Basic.VectorAngle
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators Classical
noncomputable section

private theorem asin_cap : Exact.Interval.InverseTrigUpper.asinCheck comparisonQ (31/125) = true := by decide +kernel

/-- An exact tangent at the rational Pythagorean unit vector (40,9)/41. -/
private theorem disk_support {x y : ℝ} (h : x^2+y^2=1) : 40*x+9*y ≤ 41 := by
  by_contra! hn
  have := mul_pos (by linarith : 0 < 40*x+9*y-41) (by linarith : 0 < 40*x+9*y+41)
  nlinarith only [this,h,sq_nonneg (9*x-40*y)]

theorem sin_price {a l : ℝ} (ha : 0 ≤ a) (hl : a ≤ l) :
    (1-l^2/6)*a ≤ Real.sin a := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ l+a)
  have h₂ := mul_nonneg ha (show 0 ≤ l^2-a^2 by nlinarith)
  nlinarith only [Real.sin_ge_sub_cube ha,h₂]

private theorem radius_price {q d a : ℝ} (hq : 1019/250 ≤ q)
    (ha : 0 ≤ a) (hb : a ≤ 31/125)
    (hc : (q*Real.sin a)^2+(q*Real.cos a-d)^2=1) :
    179/10*a-61/100 ≤ d := by
  have hc₀ := Real.one_sub_sq_div_two_le_cos (x:=a)
  have hc₁ : (1-(31/125:ℝ)^2/2) ≤ Real.cos a := by
    nlinarith only [hc₀,mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ 31/125+a)]
  have hs := sin_price ha hb
  have cq := mul_le_mul_of_nonneg_right hq (show 0 ≤ Real.cos a by linarith)
  have sq := mul_le_mul_of_nonneg_right hq (show 0 ≤ Real.sin a by nlinarith only [hs,ha])
  have hh := disk_support hc
  nlinarith only [hh,cq,sq,hc₁,hs,ha]

private theorem edge_price {d e a b δ : ℝ}
    (hd : 123/40 ≤ d) (he : 123/40 ≤ e)
    (hda : 179/10*a-61/100 ≤ d) (heb : 179/10*b-61/100 ≤ e)
    (hδ : 0 ≤ δ) (hcap : δ ≤ 62/125) (hgap : δ ≤ a+b) :
    1917/100*δ-3081/500 ≤ d*e*Real.sin δ/2 := by
  have lower : (123/40:ℝ)*(179/10*δ-122/100)-(123/40:ℝ)^2 ≤ d*e := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he),hda,heb,hgap]
  have s : (9589/10000:ℝ)*δ ≤ Real.sin δ := by
    nlinarith only [sin_price hδ hcap,hδ]
  have prod := mul_le_mul_of_nonneg_left s (mul_nonneg (by linarith) (by linarith) : 0 ≤ d*e)
  have lp := mul_le_mul_of_nonneg_right lower hδ
  nlinarith only [prod,lp,hδ,sq_nonneg (δ-302/625)]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
abbrev p (i : Fin D.B) := D.center (D.boundary.owner i)
def a (i : Fin D.B) := halfAngle D.rho (p D i)
private def d (i : Fin D.B) := length (p D i)/D.rho
def gap (i : Fin D.B) := Geometry.Basic.SignedAngle.value (p D i) (p D (D.boundary.next i))

private theorem rho_pos : 0 < D.rho := by
  let i : Fin D.B := ⟨0,D.boundary.count_pos⟩
  exact (Real.sin_pos_of_pos_of_lt_pi (D.halfArc_pos i)
    ((D.halfArc_lt_pi_div_six i).trans (by linarith [Real.pi_pos]))).trans_le (D.halfArc_sine_le i)

private theorem length_near {q p : Point} (hq : sqNorm q=1) (hp : sqDist q p ≤ D.rho^2) :
    |length p-1| ≤ D.rho := by
  have hl : length q=1 := by simp [length,hq]
  have hdot := Geometry.Basic.VectorAngle.gram q p
  rw [hl,one_mul] at hdot
  have cc := mul_le_mul_of_nonneg_left (Real.cos_le_one (angle q p)) (length_nonneg p)
  rw [sqDist_eq,hq,← length_sq p,hdot] at hp
  have hsq : (length p-1)^2 ≤ D.rho^2 := by nlinarith only [hp,cc]
  exact (sq_le_sq₀ (abs_nonneg _) D.radius_nonneg).mp (by simpa using hsq)

private theorem physical_owner (i : Fin D.B) :
    0<length (p D i) ∧ |length (p D i)-1|≤D.rho := by
  have hh := cell_distance_le D.covering (D.boundary.switch_cells i).1
  have hn := length_near D (D.boundary.switch_unit i) hh
  exact ⟨by linarith [(abs_le.mp hn).1,D.rho_half],hn⟩

theorem angle_bounds (hR : R ≤ comparisonRadius) (i : Fin D.B) :
    0 ≤ a D i ∧ a D i ≤ 31/125 := by
  obtain ⟨hp,hn⟩ := physical_owner D i
  have h1 : D.rho<1 := by linarith [D.rho_half]
  have hh := Energy.SupportCapacity.UnitCircleFootprint.angle_mem D.radius_nonneg h1 hp hn
  have eqn := Energy.SupportCapacity.UnitCircleFootprint.circle_identity D.radius_nonneg h1 hp hn
  change a D i ∈ Set.Ico 0 (Real.pi / 2) at hh
  change (length (p D i) - Real.cos (a D i))^2 + Real.sin (a D i)^2 = D.rho^2 at eqn
  have hs : Real.sin (a D i) ≤ D.rho := by
    by_contra! h
    have mul := mul_pos (sub_pos.mpr h) (by linarith [D.radius_nonneg] : 0 < Real.sin (a D i)+D.rho)
    nlinarith only [mul,eqn,sq_nonneg (length (p D i)-Real.cos (a D i))]
  have hs' := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin (by linarith [hh.1,Real.pi_pos]) hh.2.le] at hs'
  have hcap := Exact.Interval.InverseTrigUpper.asin_sound asin_cap (D.rho_lt.le.trans hR)
  exact ⟨hh.1, hs'.trans (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hcap)⟩

private theorem physical_prices (hR : R ≤ comparisonRadius) (i : Fin D.B) :
    123/40 ≤ d D i ∧ 179/10*a D i-61/100 ≤ d D i := by
  obtain ⟨hp,hn⟩ := physical_owner D i
  have hr := rho_pos D
  have hrU : D.rho ≤ (245301651:ℝ)/1000000000 := by
    have h := D.rho_lt.le.trans hR
    simpa [comparisonRadius,comparisonQ] using h
  have hq : (1019/250:ℝ) ≤ 1/D.rho := (le_div_iff₀ hr).mpr (by linarith)
  obtain ⟨ha,hb⟩ := angle_bounds D hR i
  have hid := Energy.SupportCapacity.UnitCircleFootprint.circle_identity D.radius_nonneg (by linarith [D.rho_half] : D.rho<1) hp hn
  have hnormalized : ((1/D.rho)*Real.sin (a D i))^2 +
      ((1/D.rho)*Real.cos (a D i)-d D i)^2=1 := by
    dsimp [d,a] at *
    field_simp [hr.ne']
    nlinarith only [hid]
  refine ⟨(le_div_iff₀ hr).mpr ?_,radius_price hq ha hb hnormalized⟩
  linarith [(abs_le.mp hn).1]

theorem gap_sum : (∑ i : Fin D.B, gap D i)=2*Real.pi := by
  have h := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ i : Fin D.B,gap D i/(2*Real.pi))=1 at h
  rw [← Finset.sum_div] at h
  have hh := (div_eq_iff (by positivity : (2:ℝ)*Real.pi ≠ 0)).mp h
  simpa only [one_mul] using hh

theorem gap_bound (i : Fin D.B) : gap D i ≤ a D i + a D (D.boundary.next i) := by
  let q := D.boundary.switch i
  let j := D.boundary.next i
  have hd := D.boundary.switch_cells i
  obtain ⟨hi,hn⟩ := physical_owner D i
  obtain ⟨hj,hm⟩ := physical_owner D j
  have hu : D.rho<1 := by linarith [D.rho_half]
  have h₁ := Energy.SupportCapacity.UnitCircleFootprint.covered_angle D.radius_nonneg hu hi hn (D.boundary.switch_unit i)
    (cell_distance_le D.covering hd.1)
  have h₂ := Energy.SupportCapacity.UnitCircleFootprint.covered_angle D.radius_nonneg hu hj hm (D.boundary.switch_unit i)
    (cell_distance_le D.covering hd.2)
  have hs := Geometry.Radial.BoundaryCenterWinding.center_edge_turn D.boundary D.normalizedCover D.rho_half i
  change gap D i/(2*Real.pi)=Geometry.Basic.SignedAngle.value (p D i) q/(2*Real.pi)+Geometry.Basic.SignedAngle.value q (p D j)/(2*Real.pi) at hs
  field_simp [Real.pi_ne_zero] at hs
  have h₃ := (le_abs_self (Geometry.Basic.SignedAngle.value (p D i) q)).trans_eq (Geometry.Basic.SignedAngle.abs_value _ _)
  have h₄ := (le_abs_self (Geometry.Basic.SignedAngle.value q (p D j))).trans_eq (Geometry.Basic.SignedAngle.abs_value _ _)
  rw [Geometry.Basic.VectorAngle.angle_symm q (p D j)] at h₄
  change gap D i ≤ halfAngle D.rho (p D i)+halfAngle D.rho (p D j)
  linarith

private theorem gap_positive (hR : R ≤ comparisonRadius) (hb : D.B = 13) (i : Fin D.B) :
    0 ≤ gap D i := by
  have cap j : gap D j ≤ 62/125 := by
    linarith [gap_bound D j,(angle_bounds D hR j).2,(angle_bounds D hR (D.boundary.next j)).2]
  have H := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => cap j)
  have hc : (Finset.univ.erase i).card=12 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,hb]
  rw [Finset.sum_const,hc] at H
  norm_num at H
  rw [gap_sum D] at H
  linarith only [H, Real.pi_gt_three]

private theorem owner_area (hR : R ≤ comparisonRadius) (hb : D.B=13) :
    403/10 < (∑ i : Fin D.B, cross (p D i) (p D (D.boundary.next i))/2)/D.rho^2 := by
  let v (i : Fin D.B) := cross (p D i) (p D (D.boundary.next i))/2/D.rho^2
  have hr := rho_pos D
  have hp (i : Fin D.B) : 1917/100*gap D i-3081/500 ≤ v i := by
    let j := D.boundary.next i
    have h₁ := physical_prices D hR i
    have h₂ := physical_prices D hR j
    have g := gap_bound D i
    have hc : gap D i ≤ 62/125 := by linarith [(angle_bounds D hR i).2,(angle_bounds D hR j).2]
    have h := edge_price h₁.1 h₂.1 h₁.2 h₂.2 (gap_positive D hR hb i) hc g
    have eqn : v i = d D i*d D j*Real.sin (gap D i)/2 := by
      dsimp [v,d,gap,j]
      rw [Geometry.Basic.SignedAngle.cross_value]
      ring
    rw [eqn]; exact h
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hp i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,gap_sum D,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,hb,nsmul_eq_mul] at ha
  rw [Finset.sum_div]
  change 403/10 < ∑ i, v i
  linarith only [ha,Real.pi_gt_d20]

theorem area_identity :
    (∑ f : VoronoiFace D.center, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) =
      ∑ i : Fin D.B, cross (p D i) (p D (D.boundary.next i))/2 := by
  let E := fun f : VoronoiFace D.center => directedEdges (positiveTriangle f)
  let w := fun e : Fin D.m × Fin D.m => cross (D.center e.1) (D.center e.2)
  have he := sum_faces_eq_boundary (Finset.univ : Finset (VoronoiFace D.center)) E w
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (by intro e _; dsimp [w,cross]; ring)
  change (∑ f, ∑ e∈E f, w e)= ∑ e∈boundaryEdges Finset.univ E,w e at he
  rw [show boundaryEdges Finset.univ E = outerEdges D.boundary from
    full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half,outerEdges,Finset.sum_image] at he
  · change (∑ f : VoronoiFace D.center, (∑ e∈E f,w e)/2) = _
    rw [←Finset.sum_div,he,Finset.sum_div]
  · intro i _ j _ hij; exact D.boundary.owner_injective (congrArg Prod.fst hij)

/-- The two endpoint disks at one *original unit switch* supply the product
of their center radii through the geometric-mean lens. Summation uses the
actual signed turn of this same outer boundary. -/
theorem sharp_area (hR : R≤comparisonRadius) (hb : D.B=13) :
    (42219/1000)*comparisonRadius^2 < ∑ f : VoronoiFace D.center, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
  let U := comparisonRadius
  have uP : 0<U := by norm_num [U,comparisonRadius,comparisonQ]
  have hρ : D.rho≤U := D.rho_lt.le.trans hR
  have qeq : 1/U=(B13.AreaPrice.q:ℝ) := by simp [U,comparisonRadius,B13.AreaPrice.q]
  have rod := (sq_le_sq₀ D.radius_nonneg uP.le).mpr hρ
  let e (i : Fin D.B) := cross (p D i) (p D (D.boundary.next i))/2/U^2
  have bound (i : Fin D.B) : B13.AreaPrice.price (gap D i)≤e i := by
    let j := D.boundary.next i
    let w := D.boundary.switch i
    let z := Real.sqrt ((length (p D i)/U)*(length (p D j)/U))
    have hw : length w=1 := by simp [w,length,D.boundary.switch_unit]
    have hs := D.boundary.switch_cells i
    have h1 := (cell_distance_le D.covering hs.1).trans rod
    have h2 := (cell_distance_le D.covering hs.2).trans rod
    have gm := gap_positive D hR hb i
    have gc : gap D i≤62/125 := by
      linarith only [gap_bound D i,(angle_bounds D hR i).2,(angle_bounds D hR j).2]
    have cp : 0≤Real.cos (gap D i/2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
    have hmin (k : Fin D.B) : U≤length (p D k) := by
      have H := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary k)
      linarith only [H,hρ,comparison_lt_quarter]
    have hl := DiskCovering.N24.Lower.Minimality.SevenLens.geometric_mean_lens uP h1 h2
      (by change gap D i=2*(gap D i/2); ring) cp (hmin i) (hmin j)
    have hw0 : 0≤length w/U := div_nonneg (length_nonneg _) uP.le
    have hz0 : 0≤z := Real.sqrt_nonneg _
    have hsides := DiskCovering.N24.Lower.Minimality.SevenLens.lower_root hw0 hz0 cp (Real.sin_sq_add_cos_sq _) hl.1 hl.2
    rw [hw,qeq] at hsides
    have hp := B13.AreaPrice.tree_sound B13.AreaPrice.accepted (x:=gap D i) (z:=z)
      ⟨by simpa using gm,by norm_num; linarith only [gc]⟩ hz0 hsides.1 hsides.2
    have hprod : e i=z^2*Real.sin (gap D i)/2 := by
      dsimp only [e,z,gap,j]
      rw [Geometry.Basic.SignedAngle.cross_value,Real.sq_sqrt
        (mul_nonneg (div_nonneg (length_nonneg _) uP.le) (div_nonneg (length_nonneg _) uP.le))]
      ring
    exact hp.trans_eq hprod.symm
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  simp only [B13.AreaPrice.price,Finset.sum_sub_distrib,←Finset.mul_sum,gap_sum D,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,hb,nsmul_eq_mul] at ha
  have hlo : 42219/1000 < ∑ i : Fin D.B,e i := by norm_num at ha; linarith only [ha,Real.pi_gt_d20]
  dsimp only [e] at hlo
  rw [←Finset.sum_div,←area_identity D] at hlo
  exact (lt_div_iff₀ (sq_pos_of_pos uP)).mp hlo

/-- Radius-normalized area bound, retaining the actual radius of each triangle. -/
theorem sharp_area_actual (hR : R≤comparisonRadius) (hb : D.B=13) :
    (42219/1000)*D.rho^2 < ∑ f : VoronoiFace D.center, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
  have hu := D.rho_lt.le.trans hR
  have hs := (sq_le_sq₀ D.radius_nonneg (D.radius_nonneg.trans hu)).mpr hu
  exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans_lt (sharp_area D hR hb)

private theorem face_area_upper (f : VoronoiFace D.center) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f ≤ D.rho^2 * (3*Real.sqrt 3/4) := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<f.val.card by rw [f.card]; decide)
  let s : IncidentFace D.center z := ⟨f,hz⟩
  have hu := (Geometry.UnitDiskVoronoi.VoronoiStarArea.area_at_site D.normalizedCover s).trans
    (Geometry.UnitDiskVoronoi.VoronoiStarArea.one_triangle D.normalizedCover s)
  have h₁ : Real.pi/3∈Set.Icc (0:ℝ) (Real.pi/3) := by constructor <;> linarith [Real.pi_pos]
  have h₂ : faceAngle s∈Set.Icc (0:ℝ) Real.pi := angle_mem_Icc _ _
  have hh := Geometry.UnitDiskVoronoi.VoronoiStarArea.supporting h₁ h₂
  norm_num [Geometry.UnitDiskVoronoi.VoronoiStarArea.slope,Geometry.UnitDiskVoronoi.VoronoiStarArea.height,Real.cos_pi_div_three,Real.sin_pi_div_three] at hh
  exact hu.trans (mul_le_mul_of_nonneg_left (by linarith only [hh]) (sq_nonneg D.rho))

/-- Every normalized competitor with thirteen original boundary owners needs 24 disks.
The signed integral is over the true exposed Voronoi triangles and the full owner cycle. -/
theorem twenty_four_le (hR : R ≤ comparisonRadius) (hb : D.B=13) : 24≤D.m := by
  by_contra! hm
  have count := Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  have hF : Fintype.card (VoronoiFace D.center)≤31 := by
    rw [Fintype.card_coe]
    change (voronoiFaces D.center).card + D.B + 2 = 2*D.m at count
    omega
  have hl := owner_area D hR hb
  rw [← area_identity D] at hl
  have hr := rho_pos D
  have hl' := (lt_div_iff₀ (sq_pos_of_pos hr)).mp hl
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => face_area_upper D f)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  have h₃ : Real.sqrt 3 < 1733/1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  have hh : (Fintype.card (VoronoiFace D.center) : ℝ) ≤ 31 := by exact_mod_cast hF
  have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ D.rho^2*(3*Real.sqrt 3/4) by positivity)
  nlinarith only [hl',hu,hh',sq_pos_of_pos hr,mul_lt_mul_of_pos_left h₃ (sq_pos_of_pos hr)]

end
end DiskCovering.N24.Lower.Minimality.B13OwnerArea
