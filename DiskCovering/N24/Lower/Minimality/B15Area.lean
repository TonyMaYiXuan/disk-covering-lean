module

public import DiskCovering.N24.Lower.Minimality.B15SevenShell
public import DiskCovering.N24.Lower.Minimality.SevenAreaCertificate
public import DiskCovering.N24.Lower.Minimality.OriginalCapacity
public import DiskCovering.N24.Lower.B14.ShellArea
public import DiskCovering.Geometry.Rod.AngularWitness

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality.B15Area
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open B14.SupportCircle Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open DiskCovering.N24.Lower.Minimality.SupportPrices TangentData.SupportPrices DiskCovering.N24.Lower.Minimality.SevenAreaGrid DiskCovering.N24.Lower.Minimality.B15SevenShell
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open scoped Classical BigOperators
noncomputable section

/-- All three rods may be enlarged to the same exact rational radius. The
outer area bound below still uses the original, smaller covering radius. -/
private abbrev r : ℝ := 250/1019
private theorem rpos : 0<r := by norm_num [r]
private theorem four_r_lt_one : 4 * r < 1 := by norm_num [r]


structure AreaSource {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) where
  region : Finset (Fin D.m)
  rim : Data D.center region
  size : rim.size=7
  face_count : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center region).card=7
  turn_sum : (∑ i : Fin rim.size, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (rim.vertex i))
    (D.center (rim.vertex (finRotate rim.size i)))) = 1

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)} (T : Data D.center Q)

private abbrev j (i : Fin T.size) := owner D T i
private abbrev p (i : Fin T.size) := D.center (T.vertex i)
private abbrev succ (i : Fin T.size) := finRotate T.size i
private abbrev wr (i : Fin T.size) := D.witness (T.outsideFace i)
private def a (i : Fin T.size) := (Energy.Analytic.RadialStrictVoronoiCover.arc D) (j D T i)
private def δ (i : Fin T.size) := DiskCovering.Geometry.Basic.SignedAngle.value (p D T i) (p D T (succ D T i))
private def z (i : Fin T.size) := Real.sqrt ((length (p D T i)/r)*(length (p D T (succ D T i))/r))

private theorem radius_le (hR : R≤comparisonRadius) : D.rho≤r :=
  (D.rho_lt.le.trans hR).trans (by norm_num [r,comparisonRadius,comparisonQ])

private theorem owner_mem (i : Fin T.size) :
    D.boundary.owner (j D T i) ∈ (T.outsideFace i).val := by
  have he : D.boundary.owner (j D T i)=T.support i := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
  rw [he,T.outside_vertices]; simp

private theorem rods (hR : R≤comparisonRadius) (i : Fin T.size) :
    sqDist (wr D T i) (p D T i)≤r^2 ∧
    sqDist (wr D T i) (p D T (succ D T i))≤r^2 ∧
    sqDist (wr D T i) (D.center (D.boundary.owner (j D T i)))≤r^2 := by
  have hs := (sq_le_sq₀ D.radius_nonneg rpos.le).mpr (radius_le D hR)
  refine ⟨(D.witness_rods _ ?_).trans hs,(D.witness_rods _ ?_).trans hs,
    (D.witness_rods _ (owner_mem D T i)).trans hs⟩ <;> rw [T.outside_vertices] <;> simp [succ]

private theorem symmDist (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist]; ring

private theorem gap_upper (hR : R≤comparisonRadius) (i : Fin T.size) : δ D T i≤Real.pi/3 := by
  obtain ⟨hx,hy,ho⟩ := rods D T hR i
  have he := boundary_center_far D.covering (D.boundary.owner_boundary (j D T i))
  rw [symmDist] at ho
  have hnear := Energy.SupportCapacity.SupportCapacityGeometry.length_lower_of_near he (length_le_radius_of_sqDist_le rpos.le ho)
  have hρ := radius_le D hR
  have hw : 2*r≤length (wr D T i) := by
    have hr4 := four_r_lt_one
    unfold r at hnear hρ hr4 ⊢
    linarith only [hnear, hρ, hr4]
  have hwpos : 0<length (wr D T i) := by linarith [rpos]
  have H := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle rpos.le (by linarith only [hw,rpos] : r<length (wr D T i))
    ((symmDist _ _).trans_le hx) ((symmDist _ _).trans_le hy)
  have hratio : r/length (wr D T i) ≤ 1/2 := by
    apply (div_le_iff₀ hwpos).mpr
    unfold r at hw ⊢
    linarith only [hw]
  have ht := Real.arcsin_le_arcsin hratio
  rw [←Real.sin_pi_div_six,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at ht
  have Hδ := (le_abs_self (δ D T i)).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _)
  linarith only [H,ht,Hδ]

private theorem arc_cap (hR : R≤comparisonRadius) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i≤79/1000 :=
  ((actual_arc_domain D (D.rho_lt.le.trans hR) i).2.trans coarse_arc_bound).trans (by norm_num [capQ])

private theorem actual_owner (hR : R≤comparisonRadius) (i : Fin T.size) :
    0≤1-((q₀:ℝ)*Real.sin (Real.pi*a D T i))^2 ∧
    (q₀:ℝ)*Real.cos (Real.pi*a D T i)-Real.sqrt (1-((q₀:ℝ)*Real.sin (Real.pi*a D T i))^2)
        ≤ length (wr D T i)/r+1 := by
  let X := Real.pi*a D T i
  have hrho := radius_le D hR
  have hsin : Real.sin X≤r := (D.halfArc_sine_le (j D T i)).trans hrho
  have hsin0 : 0≤Real.sin X := Real.sin_nonneg_of_nonneg_of_le_pi
    (D.halfArc_pos (j D T i)).le (by linarith [D.halfArc_lt_pi_div_six (j D T i),Real.pi_pos] :
      D.halfArc (j D T i)≤Real.pi)
  have hphys : 0≤r^2-(Real.sin X)^2 := sub_nonneg.mpr ((sq_le_sq₀ hsin0 rpos.le).mpr hsin)
  have scale : 0≤1-((q₀:ℝ)*Real.sin X)^2 := by
    have hq : 0 ≤ (q₀ : ℝ) := by norm_num [q₀]
    have hscaled := mul_le_mul_of_nonneg_left hsin hq
    have hunit : (q₀ : ℝ) * r = 1 := by norm_num [q₀, r]
    rw [hunit] at hscaled
    apply sub_nonneg.mpr
    simpa only [one_pow] using (sq_le_sq₀ (mul_nonneg hq hsin0) zero_le_one).mpr hscaled
  have heq : Real.sqrt (r^2-(Real.sin X)^2)=r*Real.sqrt (1-((q₀:ℝ)*Real.sin X)^2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg rpos.le (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt hphys,mul_pow,Real.sq_sqrt scale]
    norm_num [r,q₀]; ring
  have cover := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering hrho
  obtain ⟨hp,hm⟩ := boundary_arc_endpoint_bounds D.boundary cover (j D T i)
  have hem : sqNorm (arcMidpoint D.boundary (j D T i))=1 := boundaryPoint_sqNorm _
  have H := arc_witness_norm hem rpos.le hp hm (rods D T hR i).2.2
  change Real.cos X-Real.sqrt (r^2-(Real.sin X)^2)-r≤length (wr D T i) at H
  rw [heq] at H
  refine ⟨scale,?_⟩
  change (q₀:ℝ)*Real.cos X-_≤length (wr D T i)/r+1
  norm_num [q₀,r] at H ⊢
  linarith only [H]

/-- Apply a full-domain scalar area bound to one actual positive shell sector.
The responsibility and both lens constraints use the same original face. -/
theorem sector_price (charge : ℝ → ℝ → ℝ)
    (cert : ∀ {a δ w z : ℝ}, Inside full a δ → Physical a δ w z → charge a δ≤z^2*Real.sin δ/2)
    (hR : R≤comparisonRadius) (i : Fin T.size)
    (gn : 0≤DiskCovering.Geometry.Basic.SignedAngle.value (D.center (T.vertex i)) (D.center (T.vertex (finRotate T.size i)))) :
    charge ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D T i)) (DiskCovering.Geometry.Basic.SignedAngle.value (D.center (T.vertex i))
      (D.center (T.vertex (finRotate T.size i)))) ≤
    cross (D.center (T.vertex i)) (D.center (T.vertex (finRotate T.size i)))/2/(250/1019:ℝ)^2 := by
  change 0≤δ D T i at gn
  change charge (a D T i) (δ D T i) ≤ cross (p D T i) (p D T (succ D T i))/2/r^2
  have gu := gap_upper D T hR i
  have Hinside : Inside full (a D T i) (δ D T i) := by
    unfold Inside full
    norm_num only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat]
    refine ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (j D T i)).le, arc_cap D hR (j D T i), gn, ?_⟩
    linarith only [gu, Real.pi_lt_d20]
  have hcos : 0≤Real.cos (δ D T i/2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have dmin (k : Fin T.size) : r≤length (p D T k) := by
    have hs := shell_far D.covering (Finset.mem_inter.mp (T.vertex_mem k)).2
    change 1 - 3 * D.rho ≤ length (p D T k) at hs
    have hρ := radius_le D hR
    have hr4 := four_r_lt_one
    unfold r at hρ hr4 ⊢
    linarith only [hs, hρ, hr4]
  have hz := DiskCovering.N24.Lower.Minimality.SevenLens.geometric_mean_lens rpos (rods D T hR i).1 (rods D T hR i).2.1
    (by change δ D T i=2*(δ D T i/2); ring) hcos (dmin i) (dmin (succ D T i))
  have hn := div_nonneg (length_nonneg (wr D T i)) rpos.le
  have hzn : 0≤z D T i := Real.sqrt_nonneg _
  have H₂ := DiskCovering.N24.Lower.Minimality.SevenLens.lower_root hn hzn hcos (Real.sin_sq_add_cos_sq _) hz.1 hz.2
  have H₁ := actual_owner D T hR i
  have H := cert Hinside
    (show Physical (a D T i) (δ D T i) (length (wr D T i)/r) (z D T i) from
      ⟨hn,hzn,H₁.1,H₁.2,H₂.1,H₂.2⟩)
  convert H using 1
  rw [DiskCovering.Geometry.Basic.SignedAngle.cross_value]
  dsimp only [z,δ]
  rw [Real.sq_sqrt (mul_nonneg (div_nonneg (length_nonneg _) rpos.le) (div_nonneg (length_nonneg _) rpos.le))]
  ring

private theorem gap_sum (S : AreaSource D) : (∑ i : Fin S.rim.size,δ D S.rim i)=2*Real.pi := by
  have hw := S.turn_sum
  change (∑ i : Fin S.rim.size,δ D S.rim i/(2*Real.pi))=1 at hw
  rw [←Finset.sum_div] at hw
  simpa only [one_mul] using (div_eq_iff (by positivity : (2:ℝ)*Real.pi ≠ 0)).mp hw

private theorem gap_nonneg (S : AreaSource D) (hR : R≤comparisonRadius) (i : Fin S.rim.size) : 0≤δ D S.rim i := by
  have H := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => gap_upper D S.rim hR j)
  have hc : (Finset.univ.erase i).card=6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,S.size]
  rw [Finset.sum_const,hc] at H
  have hsum := Finset.sum_erase_add Finset.univ (δ D S.rim) (Finset.mem_univ i)
  rw [gap_sum D S] at hsum
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat] at H
  linarith

private theorem edge_price (S : AreaSource D) (hR : R≤comparisonRadius) (i : Fin S.rim.size) :
    DiskCovering.N24.Lower.Minimality.SevenAreaGrid.plane (a D S.rim i) (δ D S.rim i) ≤
    cross (p D S.rim i) (p D S.rim (succ D S.rim i))/2/r^2 :=
  sector_price D S.rim DiskCovering.N24.Lower.Minimality.SevenAreaGrid.plane
    (fun hi hp => DiskCovering.N24.Lower.Minimality.SevenAreaGrid.tree_sound DiskCovering.N24.Lower.Minimality.SevenAreaGrid.accepted hi hp)
    hR i (gap_nonneg D S hR i)

/-- The seven original surrounding faces exceed the area available in a
seven-face patch, regardless of the number of sites outside that patch. -/
theorem seven_face_exclusion (S : AreaSource D) (hR : R≤comparisonRadius) (hb : D.B=15) : False := by
  classical
  have hu := DiskCovering.N24.Lower.Minimality.OriginalCapacity.fifteen_seven_distinct D S.rim (D.rho_lt.le.trans hR) hb S.size S.turn_sum
  have hinj : Function.Injective (j D S.rim) := by
    have hc : (Finset.univ.image (j D S.rim)).card=(Finset.univ : Finset (Fin S.rim.size)).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact hu.trans S.size.symm
    have hi := Finset.card_image_iff.mp hc
    intro i k hek
    exact hi (Finset.mem_univ i) (Finset.mem_univ k) hek
  have ha := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.selected_arc_lower D.boundary) (j D S.rim) hinj (fun k => arc_cap D hR k)
  change 1-((D.B:ℝ)-(S.rim.size:ℝ))*(79/1000)≤∑ i,a D S.rim i at ha
  have hB : (D.B : ℝ) = 15 := by exact_mod_cast hb
  have hsize : (S.rim.size : ℝ) = 7 := by exact_mod_cast S.size
  rw [hB, hsize] at ha
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => edge_price D S hR i)
  simp only [DiskCovering.N24.Lower.Minimality.SevenAreaGrid.plane,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    gap_sum D S,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsize] at H
  rw [←Finset.sum_div,←Finset.sum_div] at H
  have he := DiskCovering.N24.Lower.B14.actual_shell_area D.normalizedCover S.rim
  rw [DiskCovering.N24.Lower.B14.central_face_card,S.face_count] at he
  have hρ := (sq_le_sq₀ D.radius_nonneg rpos.le).mpr (radius_le D hR)
  have hfac : 0≤(7:ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by dsimp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A]; positivity
  have hs : (∑ i : Fin S.rim.size,cross (p D S.rim i) (p D S.rim (succ D S.rim i)))/2/r^2 ≤ 7*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A :=
    (div_le_iff₀ (sq_pos_of_pos rpos)).mpr (he.trans (mul_le_mul_of_nonneg_left hρ hfac))
  have hmax := DiskCovering.N24.Lower.B14.coarse_A
  norm_num at ha
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at H
  rw [show r^2 = (62500/1038361 : ℝ) by norm_num [r]] at hs
  linarith only [ha, H, hs, hmax, Real.pi_gt_d20]

theorem twenty_four_le (hR : R≤comparisonRadius) (hb : D.B=15) : 24≤D.m := by
  by_contra! hn
  obtain ⟨s⟩ := DiskCovering.N24.Lower.Minimality.B15SevenShell.source D hR hb (by omega)
  exact seven_face_exclusion D ⟨_,s.rim,s.size,s.face_count,s.turn_sum⟩ hR hb

end
end DiskCovering.N24.Lower.Minimality.B15Area
