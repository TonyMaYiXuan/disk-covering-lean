module

public import DiskCovering.N23.Lower.Classification.B15CapAdjacentFanFill
public import DiskCovering.Geometry.Circle.CircleDiskCapacity

@[expose] public section

/-! An exact responsibility-arc budget for an actual owner cluster.
The owners outside the cluster contribute their original arc widths,
not a uniform disk-footprint upper bound. The original BoundaryCycle
partition therefore bounds the sum of the cluster's assigned widths by
one cap containing all those assigned intervals.

For an actual fan every assigned point is within three original radii
of the same shallow site. The exact circle-disk footprint consequently
gives the radial quadratic for the full sum of its original owner arcs.
The owner set need not be consecutive. No omitted tip disk is moved or
included in the shallow disk; its original assigned arc stays outside.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem assigned_arc_midpoint_cap (o : Fin D.B) {t : ℝ}
    (ht : t∈Set.Icc (D.boundary.turns o.castSucc) (D.boundary.turns o.succ)) :
    PeriodicCap
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.normalizeCenter
        ((D.boundary.turns o.castSucc+D.boundary.turns o.succ)/2))
      ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) t := by
  apply (DiskCovering.Geometry.CentralPatch.DiskRayCone.periodicCap_normalize_iff _ _ _).mpr
  refine ⟨0,?_⟩
  simp only [Int.cast_zero,sub_zero]
  change |t-(D.boundary.turns o.castSucc+D.boundary.turns o.succ)/2|≤
    (D.boundary.turns o.succ-D.boundary.turns o.castSucc)/2
  apply abs_le.mpr
  constructor <;> linarith only [ht.1,ht.2]

/-- Every original arc outside K keeps its own exact width. This
is an assigned-arc partition argument, not a choice of an arbitrary
disk covering the test point.
-/
theorem assigned_arc_mass_le_cap_width (K : Finset (Fin D.B)) (c w : ℝ)
    (hc : c∈Set.Icc (0 : ℝ) 1) (hw : w∈Set.Icc (0 : ℝ) 1)
    (hK : ∀ o∈K,∀ t∈Set.Icc (D.boundary.turns o.castSucc) (D.boundary.turns o.succ),
      PeriodicCap c w t) :
    (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤w := by
  let remaining := (Finset.univ : Finset (Fin D.B))\K
  let J := Fin 1 ⊕ {o // o∈remaining}
  let center : J→ℝ := Sum.elim (fun _=>c)
    (fun o=>DiskCovering.Geometry.CentralPatch.DiskRayCone.normalizeCenter
      ((D.boundary.turns o.val.castSucc+D.boundary.turns o.val.succ)/2))
  let width : J→ℝ := Sum.elim (fun _=>w) (fun o=>(Energy.Analytic.RadialStrictVoronoiCover.arc D) o.val)
  have hcenter (j : J) : center j∈Set.Icc (0 : ℝ) 1 := by
    cases j with
    | inl j => exact hc
    | inr j => exact DiskCovering.Geometry.CentralPatch.DiskRayCone.normalizeCenter_mem _
  have hwidth (j : J) : width j∈Set.Icc (0 : ℝ) 1 := by
    cases j with
    | inl j => exact hw
    | inr j =>
      exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j.val).le,
        (D.arc_lt_gapCap j.val).le.trans (by norm_num [gapCap])⟩
  have hcover (t : ℝ) (_ht : t∈Set.Icc (0 : ℝ) 1) :
      ∃ j : J,PeriodicCap (center j) (width j) t := by
    obtain ⟨z,hlo,hhi⟩ := DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill.shifted_into_period
      (D.boundary.turns 0) t
    have hlast : t+(z : ℝ)≤D.boundary.turns (Fin.last D.B) := by
      rw [D.boundary.period]
      exact hhi
    obtain ⟨o,hol,hor⟩ := D.boundary.exists_half_open_arc hlo hlast
    have hu : t+(z : ℝ)∈Set.Icc (D.boundary.turns o.castSucc) (D.boundary.turns o.succ) :=
      ⟨hol.le,hor⟩
    by_cases ho : o∈K
    · refine ⟨Sum.inl 0,?_⟩
      change PeriodicCap c w t
      exact (DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill.add_int_iff c w t z).mp
        (hK o ho _ hu)
    · refine ⟨Sum.inr ⟨o,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ho⟩⟩,?_⟩
      change PeriodicCap
        (DiskCovering.Geometry.CentralPatch.DiskRayCone.normalizeCenter
          ((D.boundary.turns o.castSucc+D.boundary.turns o.succ)/2))
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) t
      exact (DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill.add_int_iff _ _ t z).mp
        (D.assigned_arc_midpoint_cap o hu)
  have hh := DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths center width hcenter hwidth hcover
  have hsum : 1≤w+∑ o∈remaining,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
    simpa only [J,width,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fin.sum_univ_one,Finset.sum_coe_sort] using hh
  have hremaining : (∑ o∈remaining,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=1-∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
    dsimp only [remaining]
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ K),(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  linarith only [hsum,hremaining]

/-- The complete assigned interval of each original fan owner lies
in the radius-3ρ disk centered at the same actual shallow point.
-/
theorem fan_assigned_arc_shallow_rod (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (o : Fin D.B) (ho : o∈D.fanOwners hq i)
    {t : ℝ}
    (ht : t∈Set.Icc (D.boundary.turns o.castSucc) (D.boundary.turns o.succ)) :
    sqDist (boundaryPoint t) (D.center (D.centralBoundary.vertex i))≤(3*D.rho)^2 := by
  have hcell := cell_distance_le D.covering (D.owns_closed_arc o t ht)
  change sqNorm (vsub (boundaryPoint t) (D.center (D.boundary.owner o))) ≤ D.rho^2 at hcell
  have hleft := length_le_of_sq_le D.radius_nonneg hcell
  have hright := D.fanOwners_close hq i o ho
  have htriangle := length_vsub_triangle (boundaryPoint t)
    (D.center (D.boundary.owner o)) (D.center (D.centralBoundary.vertex i))
  have hdist : length (vsub (boundaryPoint t)
      (D.center (D.centralBoundary.vertex i)))≤3*D.rho := by
    linarith only [hleft,hright,htriangle]
  have he := length_sq (vsub (boundaryPoint t) (D.center (D.centralBoundary.vertex i)))
  change (length (vsub (boundaryPoint t) (D.center (D.centralBoundary.vertex i))))^2=
    sqDist (boundaryPoint t) (D.center (D.centralBoundary.vertex i)) at he
  rw [←he]
  exact (sq_le_sq₀ (length_nonneg _)
    (mul_nonneg (by norm_num) D.radius_nonneg)).mpr hdist

theorem fan_arc_mass_le_exact_footprint (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) :
    (∑ o∈D.fanOwners hq i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (3*D.rho)
      (length (D.center (D.centralBoundary.vertex i))) := by
  have hp : 0<length (D.center (D.centralBoundary.vertex i)) := by
    have hh := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2
    linarith [D.rho_quarter]
  apply D.assigned_arc_mass_le_cap_width (D.fanOwners hq i)
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (D.center (D.centralBoundary.vertex i)))
    (DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (3*D.rho)
      (length (D.center (D.centralBoundary.vertex i))))
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _) (DiskCovering.Geometry.Circle.CircleDiskCapacity.width_mem _ _ _)
  intro o ho t ht
  apply DiskCovering.Geometry.Circle.CircleDiskCapacity.disk_footprint (by norm_num) hp
  simpa only [vsmul,one_mul] using D.fan_assigned_arc_shallow_rod hq i o ho ht

theorem quadratic_of_width_bound {R d δ : ℝ}
    (hR0 : 0≤R) (hR1 : R<1) (hd : 0<d) (hδ : 0<δ)
    (hwidth : δ≤DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 R d) :
    1+d^2-2*d*Real.cos (Real.pi*δ)≤R^2 := by
  let x := (d^2+1-R^2)/(2*d)
  have hRsq : R^2<1 := by
    have hm := mul_pos (sub_pos.mpr hR1) (show 0<1+R by linarith only [hR0])
    nlinarith only [hm]
  have hx0 : 0<x := div_pos
    (by nlinarith only [hRsq,sq_nonneg d]) (by positivity)
  have hw : δ≤Real.arccos x/Real.pi := by
    simpa only [DiskCovering.Geometry.Circle.CircleDiskCapacity.width,one_pow,mul_one] using hwidth
  have hx1 : x<1 := by
    by_contra hn
    have hzero := Real.arccos_eq_zero.mpr (le_of_not_gt hn)
    rw [hzero,zero_div] at hw
    linarith only [hw,hδ]
  have hangle : Real.pi*δ≤Real.arccos x := by
    have hh := (le_div_iff₀ Real.pi_pos).mp hw
    simpa only [mul_comm] using hh
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hδ.le) (Real.arccos_le_pi x) hangle
  rw [Real.cos_arccos (by linarith only [hx0] : -1≤x) hx1.le] at hcos
  have hratio : d^2+1-R^2≤Real.cos (Real.pi*δ)*(2*d) :=
    (div_le_iff₀ (by positivity : 0<2*d)).mp hcos
  nlinarith only [hratio]

/-- The radial inequality uses the exact sum of the original fan
arcs. It does not require them to form a consecutive interval and
applies in the presence of any number of actual outer caps.
-/
theorem fan_arc_mass_shallow_quadratic (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) :
    1+(length (D.center (D.centralBoundary.vertex i)))^2-
      2*length (D.center (D.centralBoundary.vertex i))*
        Real.cos (Real.pi*(∑ o∈D.fanOwners hq i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o))≤(3*D.rho)^2 := by
  have hp : 0<length (D.center (D.centralBoundary.vertex i)) := by
    have hh := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2
    linarith [D.rho_quarter]
  have hδ : 0<(∑ o∈D.fanOwners hq i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    apply Finset.sum_pos
    · intro o _
      exact (Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o
    · exact ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  exact quadratic_of_width_bound (mul_nonneg (by norm_num) D.radius_nonneg)
    (by linarith [D.rho_quarter]) hp hδ (D.fan_arc_mass_le_exact_footprint hq i)

theorem fan_arc_mass_shallow_quadratic_upper (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) :
    1+(length (D.center (D.centralBoundary.vertex i)))^2-
      2*length (D.center (D.centralBoundary.vertex i))*
        Real.cos (Real.pi*(∑ o∈D.fanOwners hq i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o))≤(3*U)^2 := by
  have hh := D.fan_arc_mass_shallow_quadratic hq i
  have hr : (3*D.rho)^2≤(3*U)^2 :=
    (sq_le_sq₀ (mul_nonneg (by norm_num) D.radius_nonneg)
      (mul_nonneg (by norm_num) U_pos.le)).mpr
        (mul_le_mul_of_nonneg_left D.rho_lt.le (by norm_num))
  exact hh.trans hr

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
