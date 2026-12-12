module

public import DiskCovering.N23.Lower.Classification.ClusterBudget
public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N23.Lower.Classification.ClusterBudget
meta import DiskCovering.Geometry.Circle.CircleDiskCapacity

@[expose] public section

/-! Seven original boundary owners cannot be clustered within 3ρ of
one point w with |w|≥1−2ρ when B=14 and ρ<1/4.  Their circle footprints
fit in the radius-4ρ disk about w.  The radial information forces this
disk's full-turn width below 0.43; seven remaining original owners cost
less than 7*gapCap.  This is a continuous circle-cover argument, independent
of all DBM short-arc choices and all area-certificate matrices. -/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (arcsin_radius_lt_cap rho_quarter unit_circle_owner)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open Root (gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem radial_cluster_cos_check :
    Exact.Interval.RationalTrig.checkCosTurn (43/200) (218/1000) (219/1000)=true := by native_decide

theorem radial_cluster_cos : Real.cos (Real.pi*(43/100))≤1/4 := by
  have h:=(Exact.Interval.RationalTrig.cosTurnBounds_sound (43/200) (218/1000) (219/1000)
    radial_cluster_cos_check).2
  have he : 2*Real.pi*((43/200 : ℚ) : ℝ)=Real.pi*(43/100) := by norm_num;ring
  rw [he] at h
  norm_num at h
  linarith

theorem radial_cluster_width {w : Point} (hw : 1-2*D.rho≤length w) :
    DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*D.rho) (length w)≤43/100 := by
  have hd : 1/2<length w := by linarith [D.rho_quarter]
  have hd0 : 0<length w := by linarith
  have hr : (4*D.rho)^2<1 := by nlinarith [D.radius_nonneg,D.rho_quarter]
  have hratio : (1/4 : ℝ)≤
      (length w^2+1^2-(4*D.rho)^2)/(2*length w*1) := by
    apply (le_div_iff₀ (by positivity : 0<2*length w*1)).2
    nlinarith [sq_nonneg (length w-1/2)]
  have hangle := Real.arccos_le_arccos hratio
  have hquarter:=Real.arccos_le_arccos radial_cluster_cos
  rw [Real.arccos_cos (by positivity : 0≤Real.pi*(43/100))
    (by nlinarith [Real.pi_pos] : Real.pi*(43/100)≤Real.pi)] at hquarter
  unfold DiskCovering.Geometry.Circle.CircleDiskCapacity.width
  apply (div_le_iff₀ Real.pi_pos).2
  nlinarith

theorem radial_cluster_footprint {w : Point} {t : ℝ}
    (hw : 1-2*D.rho≤length w)
    (hd : sqDist (boundaryPoint t) w≤(4*D.rho)^2) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w) (43/100) t := by
  have hw0 : 0<length w := by linarith [D.rho_quarter]
  have hd' : sqDist (vsmul 1 (boundaryPoint t)) w≤(4*D.rho)^2 := by
    simpa only [vsmul,one_mul] using hd
  obtain ⟨k,hk⟩:=DiskCovering.Geometry.Circle.CircleDiskCapacity.disk_footprint (q:=1) (by norm_num) hw0 hd'
  exact ⟨k,by linarith [(radial_cluster_width D) hw]⟩

/-- The lower radius of an original O-containing face witness follows
from that same original owner's genuine boundary cell. -/
theorem boundary_face_witness_radial (f : D.Face) (j : Fin D.B)
    (hj : D.boundary.owner j∈f.val) :
    1-2*D.rho≤length (D.witness f) := by
  have hO:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering
    (D.boundary.owner_boundary j)
  have hd:=D.witness_rod_length f hj
  have ht:=length_vsub_triangle (D.center (D.boundary.owner j)) (D.witness f) (0,0)
  rw [length_vsub_swap (D.center (D.boundary.owner j)) (D.witness f)] at ht
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  linarith

/-- One genuine cluster cap and every remaining owner cap cover the
same unit circle. Owners inside K are removed exactly once. -/
theorem radial_cluster_budget (K : Finset (Fin D.B)) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hclose : ∀ j∈K,
      length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho) :
    1≤(43/100 : ℝ)+((D.B-K.card : ℕ) : ℝ)*(Real.arcsin D.rho/Real.pi) := by
  let remaining := (Finset.univ : Finset (Fin D.B))\K
  let J := Fin 1 ⊕ {j // j∈remaining}
  let c : J→Point := Sum.elim (fun _=>w) (fun j=>D.center (D.boundary.owner j.val))
  let cost : J→ℝ := Sum.elim (fun _=>43/100) (fun _=>Real.arcsin D.rho/Real.pi)
  have hcost : ∀ j,cost j∈Set.Icc (0 : ℝ) 1 := by
    intro j
    cases j with
    | inl i => norm_num [cost]
    | inr i =>
      change Real.arcsin D.rho/Real.pi∈Set.Icc (0 : ℝ) 1
      have h0 : 0≤Real.arcsin D.rho := by
        simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
      refine ⟨div_nonneg h0 Real.pi_pos.le,?_⟩
      apply (div_le_iff₀ Real.pi_pos).2
      linarith [Real.arcsin_le_pi_div_two D.rho,Real.pi_pos]
  have hcover : ∀ t∈Set.Icc (0 : ℝ) 1,
      ∃ j,DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (c j)) (cost j) t := by
    intro t _
    obtain ⟨j,hj⟩:=D.unit_circle_owner (boundaryPoint t) (boundaryPoint_sqNorm t)
    by_cases hmem : j∈K
    · refine ⟨Sum.inl 0,(radial_cluster_footprint D) hw ?_⟩
      have hl : length (vsub (boundaryPoint t) (D.center (D.boundary.owner j)))≤D.rho := by
        apply length_le_of_sq_le D.radius_nonneg
        change sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2
        exact hj
      have ht:=length_vsub_triangle (boundaryPoint t) (D.center (D.boundary.owner j)) w
      have hs:=length_sq (vsub (boundaryPoint t) w)
      have hn:=length_nonneg (vsub (boundaryPoint t) w)
      have hnear:=hclose j hmem
      change sqNorm (vsub (boundaryPoint t) w) ≤ _
      nlinarith [D.radius_nonneg]
    · refine ⟨Sum.inr ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hmem⟩⟩,?_⟩
      exact DiskCovering.Geometry.Circle.UnitCircleCover.disk_footprint_cap D.radius_nonneg
        (by linarith [D.rho_quarter]) hj
  have h:=DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (fun j=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center (c j)) cost
    (fun j=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem (c j)) hcost hcover
  have hc : remaining.card=D.B-K.card := by
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin]
  simpa only [J,cost,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_one,one_mul,hc] using h

/-- At most seven remaining original owners cannot fill the complement
of this radial cluster cap. The same statement applies to B14 seven-owner
and B15 eight-owner groups, including overlaps counted in the union. -/
theorem no_radial_cluster (K : Finset (Fin D.B)) (hcount : D.B≤K.card+7) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hclose : ∀ j∈K,
      length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho) : False := by
  have h:=(radial_cluster_budget D) K w hw hclose
  have hn : D.B-K.card≤7 := by omega
  have hnR : ((D.B-K.card : ℕ) : ℝ)≤7 := by exact_mod_cast hn
  have h0 : 0≤Real.arcsin D.rho/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
  have hmul:=mul_le_mul_of_nonneg_right hnR h0
  have ha:=D.arcsin_radius_lt_cap
  norm_num [gapCap] at ha
  linarith

/-- The numerical gap is 0.0070919998 of a full turn even with the
deliberately coarse 0.43 cluster cap. No precision-sensitive inequality. -/
theorem b14_no_radial_seven_cluster (hB : D.B=14)
    (K : Finset (Fin D.B)) (hK : K.card=7) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hclose : ∀ j∈K,
      length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho) : False :=
  (no_radial_cluster D) K (by omega) w hw hclose

theorem b15_no_radial_eight_cluster (hB : D.B=15)
    (K : Finset (Fin D.B)) (hK : K.card=8) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hclose : ∀ j∈K,
      length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho) : False :=
  (no_radial_cluster D) K (by omega) w hw hclose

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
