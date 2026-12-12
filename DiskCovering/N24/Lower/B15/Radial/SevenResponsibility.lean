module

public import DiskCovering.N24.Lower.B15.Radial.SevenEnergy
public import DiskCovering.Energy.Graph.RadialArcPrice

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover length_radialProjection length_vsmul_nonneg radialProjectionAt)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary Energy.SupportCapacity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport B14.SupportCircle Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

def radialLimit : ℝ := Real.sqrt (1-comparisonRadius^2)-comparisonRadius
def arcCapacity (x : ℝ) := Energy.Graph.RadialArcPrice.cap comparisonRadius (x+comparisonRadius)
def fanPrice : ℝ := 11357/10000

theorem radialLimit_ge : wall≤radialLimit := by
  have u0 : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have u1 : comparisonRadius<1 := by norm_num [comparisonRadius,comparisonQ]
  have rt := Real.sq_sqrt (show 0≤1-comparisonRadius^2 by norm_num [comparisonRadius,comparisonQ])
  have nn := Real.sqrt_nonneg (1-comparisonRadius^2)
  unfold wall radialLimit
  have h : 1-comparisonRadius≤Real.sqrt (1-comparisonRadius^2) := by
    apply (sq_le_sq₀ (sub_nonneg.mpr u1.le) nn).mp
    nlinarith [mul_nonneg u0.le (sub_nonneg.mpr u1.le)]
  linarith

theorem projected_length_at {L : ℝ} (h : 0<L) (p : Point) :
    length (radialProjectionAt L p)=min (length p) L := by
  rw [radialProjectionAt,length_vsmul_nonneg _ _ h.le,length_radialProjection,
    length_vsmul_nonneg _ _ (by positivity)]
  rw [mul_min_of_nonneg _ _ h.le,mul_one]
  congr 1
  field_simp [h.ne']

theorem projected_length (p : Point) :
    length (radialProjectionAt radialLimit p)=min (length p) radialLimit :=
  projected_length_at (wall_pos.trans_le radialLimit_ge) p

/-- Inverting the near branch of the true boundary cap includes its
tangent endpoint. The same clipping radius works for every support. -/
theorem capacity_of_lower {a w : ℝ} (ha : a∈physicalDomain comparisonRadius)
    (hw : outerRadius comparisonRadius a ≤ w+comparisonRadius) :
    a≤arcCapacity (min w radialLimit) := by
  let u := comparisonRadius
  let c := Real.cos (Real.pi*a)
  let d := radialRoot u a
  let cut := Real.sqrt (1-u^2)
  let b := min w radialLimit +u
  have u0 : 0<u := by norm_num [u,comparisonRadius,comparisonQ]
  have u3 : u<1/3 := by norm_num [u,comparisonRadius,comparisonQ]
  obtain ⟨_,_,cp⟩ := Energy.SupportCapacity.ThirdRadius.trig_bounds u0 u3 ha
  obtain ⟨dn,_,d2⟩ := Energy.SupportCapacity.ThirdRadius.root_bounds u0 u3 ha
  have cut0 : 0<cut := Real.sqrt_pos.mpr (by norm_num [u,comparisonRadius,comparisonQ])
  have cut2 : cut^2=1-u^2 := Real.sq_sqrt (by norm_num [u,comparisonRadius,comparisonQ])
  have c2 : c^2-d^2=cut^2 := by
    dsimp [c,d]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi*a)]
  have dc : d<c := (sq_lt_sq₀ dn cp.le).mp (by nlinarith [sq_pos_of_pos cut0])
  have chain : c-d≤cut := by
    have h := mul_nonneg (sub_nonneg.mpr dc.le) dn
    apply (sq_le_sq₀ (sub_nonneg.mpr dc.le) cut0.le).mp
    nlinarith
  have cut_le : cut≤c := (sq_le_sq₀ cut0.le cp.le).mp (by nlinarith [sq_nonneg d])
  have blo : c-d≤b := by
    have con : c-d≤w+u := hw
    change c-d≤min w radialLimit+u
    rw [←min_add_add_right]
    exact le_min con (by dsimp [radialLimit,cut,u] at chain ⊢; linarith)
  have bhi : b≤cut := by
    have h := min_le_right w radialLimit
    dsimp [b,radialLimit,u,cut] at *; linarith
  have bp : 0<b := (sub_pos.mpr dc).trans_le blo
  have cc : c-b≤d := by linarith
  have nn : 0≤c-b := sub_nonneg.mpr (bhi.trans cut_le)
  have dsq := pow_le_pow_left₀ nn cc 2
  have arg : Energy.Graph.RadialArcPrice.capCos u b ≤ Real.cos (Real.pi*a) := by
    apply (div_le_iff₀ (by positivity : 0<2*b)).mpr
    nlinarith only [dsq,c2,cut2]
  have bound := Real.arccos_le_arccos arg
  obtain ⟨lo,_,hi⟩ := Energy.SupportCapacity.ThirdRadius.angle_bounds u0 u3 ha
  rw [Real.arccos_cos lo (by linarith [Real.pi_pos])] at bound
  apply (le_div_iff₀ Real.pi_pos).mpr
  linarith

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))

theorem original_responsibility (hu : D.rho≤comparisonRadius) (i : Fin P.size) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P i)≤arcCapacity (length (radialProjectionAt radialLimit (witness D P i))) := by
  rw [projected_length]
  let j := owner D P i
  let f := P.outsideFace i
  have cv := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering hu
  obtain ⟨pp,pm⟩ := boundary_arc_endpoint_bounds D.boundary cv j
  have mem : D.boundary.owner j∈f.val := by
    rw [show D.boundary.owner j=P.support i from (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _]
    dsimp [f]; rw [P.outside_vertices]; simp
  have hw := DiskCovering.N24.Lower.Geometry.SupportCapacityWitness.witness_lower (boundaryPoint_sqNorm _) (by norm_num [comparisonRadius,comparisonQ] : 0<comparisonRadius)
    pp pm (cell_distance_le cv (f.witness_mem D.normalizedCover.no_three_collinear _ mem))
  apply capacity_of_lower (arc_domain D hu j)
  have id : comparisonRadius*(radialT comparisonRadius ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j)-1)=outerRadius comparisonRadius ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j)-comparisonRadius := by
    unfold radialT; field_simp [show comparisonRadius≠0 by norm_num [comparisonRadius,comparisonQ]]
  change comparisonRadius*(radialT comparisonRadius ((Energy.Analytic.RadialStrictVoronoiCover.arc D) j)-1)≤length (witness D P i) at hw
  rw [id] at hw
  linarith

def SevenRods.anchors (Z : SevenRods D P) (i : Fin 7) := radialProjectionAt radialLimit (witness D P (Z.rim i))

/-- The actual seven independent original boundary owners pay for the
same clipped anchor radii that enter the seventeen-term Schur energy. -/
theorem SevenRods.priced (Z : SevenRods D P) (h7 : P.size=7) (hu : D.rho≤comparisonRadius)
    (hb : D.B=15) (hd : deepSites D.center⊆originalBlock root) :
    responseEnergy (Z.anchors D P)/comparisonRadius^2-
      fanPrice*(∑ i,arcCapacity (length (Z.anchors D P i))) ≤
      1-fanPrice*(1-8*(SevenGapData.cap:ℝ)) := by
  have arc := Minimality.OriginalCapacity.fifteen_seven_distinct D P hu hb h7 (rim_sum D P hu hd)
  have eq : (Finset.univ.image (B14.SupportCircle.owner D P)).card=(Finset.univ : Finset (Fin P.size)).card := by
    simpa only [used,Finset.card_univ,Fintype.card_fin,h7] using arc
  have inj : Function.Injective (B14.SupportCircle.owner D P) := fun _ _ h =>
    (Finset.card_image_iff.mp eq) (Finset.mem_univ _) (Finset.mem_univ _) h
  have h := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (used D P) (fun k _ => (arc_domain D hu k).2.trans arc_cap)
  change 1-((D.B:ℝ)-((used D P).card:ℝ))*(SevenGapData.cap:ℝ)≤∑ j∈used D P,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j at h
  have hB : (D.B : ℝ) = 15 := by exact_mod_cast hb
  have hArc : ((used D P).card : ℝ) = 7 := by exact_mod_cast arc
  rw [hB, hArc, used, Finset.sum_image (fun _ _ _ _ e => inj e)] at h
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => original_responsibility D P hu j)
  have res : 1-8*(SevenGapData.cap:ℝ)≤∑ i,arcCapacity (length (Z.anchors D P i)) := by
    change _≤ ∑ i, (fun j => arcCapacity (length (radialProjectionAt radialLimit (witness D P j)))) (Z.rim i)
    have reindex := Equiv.sum_comp Z.rim
      (fun j => arcCapacity (length (radialProjectionAt radialLimit (witness D P j))))
    rw [reindex]
    apply le_trans _ total
    convert h using 1
    norm_num
  have e := (Z.projected_energy D P radialLimit (wall_pos.trans_le radialLimit_ge)).trans
    (pow_le_pow_left₀ D.radius_nonneg hu 2)
  have e' : responseEnergy (Z.anchors D P)/comparisonRadius^2≤1 :=
    (div_le_one (by norm_num [comparisonRadius,comparisonQ])).mpr e
  exact sub_le_sub e' (mul_le_mul_of_nonneg_left res (by norm_num [fanPrice]))

end
end DiskCovering.N24.Lower.B15.Radial
