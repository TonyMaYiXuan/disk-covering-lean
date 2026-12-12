module

public import DiskCovering.N24.Lower.B15.Radial.DirectLower

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq sqDist_eq sqNorm vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover length_vsmul_nonneg radialProjectionAt radialProjectionAt_ray radialProjection_eq_self)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport B14.SupportCircle Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N24.Lower.B15.Radial.SevenResponseData DiskCovering.N24.Lower.B15.Radial.SevenHessian DiskCovering.N24.Lower.B15.Radial.DirectPrice DiskCovering.Geometry.Basic.SignedAngle DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

theorem clip_polar_at {L : ℝ} (hL : 0<L) {p : Point} (θ : ℝ) (hp : p=polarPoint (length p) θ) :
    radialProjectionAt L p=polarPoint (length (radialProjectionAt L p)) θ := by
  rw [projected_length_at hL]
  by_cases h : length p≤L
  · rw [min_eq_left h,←hp]
    have hr : length (vsmul (1/L) p)≤1 := by
      rw [length_vsmul_nonneg _ _ (by positivity)]
      simpa [div_eq_mul_inv,mul_comm] using (div_le_one hL).mpr h
    rw [radialProjectionAt,radialProjection_eq_self hr]
    apply Prod.ext <;> dsimp [vsmul] <;> field_simp [hL.ne']
  · rw [min_eq_right (le_of_not_ge h)]
    let u := polarPoint 1 θ
    have repr : p=vsmul (length p) u := by simpa [u,polarPoint,vsmul] using hp
    conv_lhs => rw [repr]
    simpa [u,vsmul,polarPoint] using radialProjectionAt_ray hL (le_of_not_ge h)
      (show sqNorm u=1 by simp [u,sqNorm_polarPoint])

theorem clip_polar {p : Point} (θ : ℝ) (hp : p=polarPoint (length p) θ) :
    radialProjectionAt radialLimit p=polarPoint (length (radialProjectionAt radialLimit p)) θ :=
  clip_polar_at (wall_pos.trans_le radialLimit_ge) θ hp

theorem cap_nonexpanding {a : ℝ} (ha : a∈physicalDomain comparisonRadius) :
    outerRadius comparisonRadius a ≤ Real.sqrt (1-comparisonRadius^2) := by
  let u := comparisonRadius
  let c := Real.cos (Real.pi*a)
  let d := radialRoot u a
  let t := Real.sqrt (1-u^2)
  have u0 : 0<u := by norm_num [u,comparisonRadius,comparisonQ]
  have u3 : u<1/3 := by norm_num [u,comparisonRadius,comparisonQ]
  obtain ⟨dn,_,d2⟩ := Energy.SupportCapacity.ThirdRadius.root_bounds u0 u3 ha
  obtain ⟨_,_,cn⟩ := Energy.SupportCapacity.ThirdRadius.trig_bounds u0 u3 ha
  have tn : 0<t := Real.sqrt_pos.mpr (by norm_num [u,comparisonRadius,comparisonQ])
  have tt : t^2=1-u^2 := Real.sq_sqrt (by norm_num [u,comparisonRadius,comparisonQ])
  have id : c^2-d^2=t^2 := by dsimp [c,d]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi*a)]
  have dc : d<c := (sq_lt_sq₀ dn cn.le).mp (by nlinarith [sq_pos_of_pos tn])
  change c-d≤t
  apply (sq_le_sq₀ (sub_nonneg.mpr dc.le) tn.le).mp
  nlinarith only [id,mul_nonneg (sub_nonneg.mpr dc.le) dn]

private theorem phase_cos (g x : Port → ℝ) (base : ℝ) (hs : ∑ k,x k=1)
    (hg : ∀ i,g i=201/200-2*width*x i) (m : Pair) :
    cosPhase x m=Real.cos (phases base g (pair m).2-phases base g (pair m).1) := by
  apply congrArg Real.cos
  have budget := congrArg (fun s : ℝ => s*width) hs
  have hw : 2*width=7*(201/200)-2*Real.pi := by unfold width; ring
  norm_num [Fin.sum_univ_succ] at budget
  fin_cases m <;>
    norm_num [center,centerQ,shift,sgn,inside,SevenResponseData.pair,pairTable,phases,Fin.sum_univ_succ,hg] <;>
    nlinarith only [budget,hw]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))

theorem clipped_radial {i : Fin P.size} (hu : D.rho≤comparisonRadius) :
    radialT comparisonRadius ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P i))-1 ≤
    length (radialProjectionAt radialLimit (witness D P i))/comparisonRadius := by
  let j := owner D P i
  let a := (Energy.Analytic.RadialStrictVoronoiCover.arc D) j
  let f := P.outsideFace i
  have cv := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering hu
  obtain ⟨pp,pm⟩ := boundary_arc_endpoint_bounds D.boundary cv j
  have mem : D.boundary.owner j∈f.val := by
    rw [show D.boundary.owner j=P.support i from (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _]
    dsimp [f]; rw [P.outside_vertices]; simp
  have u0 : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have hw := DiskCovering.N24.Lower.Geometry.SupportCapacityWitness.witness_lower (boundaryPoint_sqNorm _) u0 pp pm
    (cell_distance_le cv (f.witness_mem D.normalizedCover.no_three_collinear _ mem))
  rw [projected_length]
  apply (le_div_iff₀ u0).mpr
  apply le_min
  · simpa only [mul_comm _ comparisonRadius, Energy.Analytic.RadialStrictVoronoiCover.arc,
      Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare, j, f, witness] using hw
  · have hc := cap_nonexpanding (arc_domain D hu j)
    have id : (radialT comparisonRadius a-1)*comparisonRadius=outerRadius comparisonRadius a-comparisonRadius := by
      unfold radialT; field_simp [u0.ne']
    change (radialT comparisonRadius a-1)*comparisonRadius≤radialLimit
    rw [id]; dsimp [radialLimit]; linarith

/-- Every genuine seven-shell original patch at B=15 is excluded by the
same weighted 20-rod response and the six-index global price bound. -/
theorem seven_excluded (h7 : P.size=7) (hu : D.rho≤comparisonRadius) (hb : D.B=15)
    (hroot : root.val∉shellSites D.center) (hd : deepSites D.center⊆originalBlock root)
    (hsize : (∃ v,deepSites D.center={v}) ∨ (originalBlock root).card=9) : False := by
  obtain ⟨Z⟩ := seven_physical D P h7 hu hb hroot hd hsize
  let W (i : Port) := witness D P (Z.rim i)
  let g (i : Port) := value (W i) (W (finRotate 7 i))
  let U := comparisonRadius
  let A (i : Port) := Z.anchors D P i
  let r (i : Port) := length (A i)/U
  let a (i : Port) := (Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P (Z.rim i))
  let x (i : Port) := (201/200-g i)/(2*width)
  have u0 : 0<U := by norm_num [U,comparisonRadius,comparisonQ]
  obtain ⟨bounds,gs⟩ := seven_angular_domain D P h7 hu hb hd Z
  have wd : 0<2*width := by dsimp [width]; linarith [Real.pi_lt_d2]
  have xx (i) : 0≤x i := div_nonneg (sub_nonneg.mpr (bounds i).2) wd.le
  have xs : ∑ i,x i=1 := by
    dsimp only [x]
    rw [←Finset.sum_div,div_eq_one_iff_eq wd.ne',Finset.sum_sub_distrib]
    change (∑ _ : Port,(201/200:ℝ))-(∑ i,g i)=2*width
    rw [gs]
    norm_num [width]; ring
  have gapEq (i) : g i=201/200-2*width*x i := by
    have eq := (div_mul_cancel₀ (201/200-g i) wd.ne')
    change _=201/200-2*width*((201/200-g i)/(2*width))
    rw [mul_comm (2*width)]; linarith
  have posW (i) : 0<length (W i) := by
    have h := (lengths D P (Z.rim i)).1
    have t := comparison_lt_quarter
    dsimp only [W]; linarith
  obtain ⟨b,rep⟩ := lift_shell W posW g (fun _ => rfl)
  have polar (i) : A i=polarPoint (length (A i)) (phases b g i) := clip_polar _ (rep i)
  have radii (i) : 0≤r i ∧ r i≤3 := by
    refine ⟨div_nonneg (length_nonneg _) u0.le,(div_le_iff₀ u0).mpr ?_⟩
    change length (radialProjectionAt radialLimit (W i))≤3*U
    rw [projected_length]
    apply (min_le_right _ _).trans
    have rt : Real.sqrt (1-U^2)≤4*U := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> norm_num [U,comparisonRadius,comparisonQ]
    dsimp [radialLimit,U] at *; linarith
  have bins (i) : ∃ k : Bin,(tmin k:ℝ)≤r i ∧ a i≤(high k:ℝ) := by
    have dom := arc_domain D hu (owner D P (Z.rim i))
    obtain ⟨k,lh⟩ := choose_bin dom
    exact ⟨k,(grid_floor dom k lh).trans (clipped_radial D P hu),lh.2⟩
  have resource : 1-8*(SevenGapData.cap:ℝ)≤∑ i,a i := by
    have dis := Minimality.OriginalCapacity.fifteen_seven_distinct D P hu hb h7 (rim_sum D P hu hd)
    have eq : (Finset.univ.image (owner D P)).card=(Finset.univ : Finset (Fin P.size)).card := by
      simpa only [used,Finset.card_univ,Fintype.card_fin,h7] using dis
    have inj : Function.Injective (owner D P) := fun _ _ hh =>
      (Finset.card_image_iff.mp eq) (Finset.mem_univ _) (Finset.mem_univ _) hh
    have h := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (used D P) (fun j _ => (arc_domain D hu j).2.trans arc_cap)
    change 1-((D.B:ℝ)-((used D P).card:ℝ))*(SevenGapData.cap:ℝ)≤∑ j∈used D P,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j at h
    have hbR : (D.B : ℝ) = 15 := by exact_mod_cast hb
    rw [hbR,dis,used,Finset.sum_image (fun _ _ _ _ t => inj t)] at h
    have sums : (∑ i : Port, a i) = ∑ j : Fin P.size, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P j) :=
      Z.rim.sum_comp (fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P j))
    rw [sums]
    norm_num [SevenGapData.cap] at h ⊢
    exact h
  have calcEnergy : responseEnergy A=energyOn r x*U^2 := by
    unfold responseEnergy energyOn
    rw [Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    let i := (pair m).1
    let j := (pair m).2
    have f : cosPhase x m=Real.cos (phases b g j-phases b g i) := phase_cos g x b xs gapEq m
    rw [f]
    have dist : sqDist (A i) (A j)=length (A i)^2+length (A j)^2-
        2*(length (A i)*length (A j)*Real.cos (phases b g j-phases b g i)) := by
      have dp : dot (A i) (A j)=length (A i)*length (A j)*Real.cos (phases b g j-phases b g i) := by
        calc
          dot (A i) (A j)=dot (polarPoint (length (A i)) (phases b g i))
              (polarPoint (length (A j)) (phases b g j)) := congrArg₂ dot (polar i) (polar j)
          _ = _ := dot_polarPoint _ _ _ _
      rw [sqDist_eq,←length_sq (A i),←length_sq (A j),dp]
    change (stiffness m:ℝ)*sqDist (A i) (A j)/(scale:ℝ)=_
    rw [dist]
    dsimp [i,j,r,weight]
    field_simp [u0.ne',show (scale:ℝ)≠0 by norm_num [SevenResponseData.scale]]
  have upper := (Z.projected_energy D P radialLimit (wall_pos.trans_le radialLimit_ge)).trans
    (pow_le_pow_left₀ D.radius_nonneg hu 2)
  change responseEnergy A≤U^2 at upper
  rw [calcEnergy] at upper
  have upper' : energyOn r x≤1 := (mul_le_mul_iff_of_pos_right (sq_pos_of_pos u0)).mp (by simpa using upper)
  have low := direct_lower x r a xx xs radii bins
  have pay := mul_le_mul_of_nonneg_left resource (by norm_num [fanPrice] : 0≤fanPrice)
  norm_num [DirectPrice.goal,SevenGapData.cap,fanPrice] at low pay
  linarith

end
end DiskCovering.N24.Lower.B15.Radial
