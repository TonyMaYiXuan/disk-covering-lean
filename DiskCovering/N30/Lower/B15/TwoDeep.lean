module

public import DiskCovering.N30.Lower.B15.OneDeep.Physical
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle

@[expose] public section

namespace DiskCovering.N30.Lower.B15.TwoDeep
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (Rotation length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm unitDisk_iff vsmul vsub)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

private theorem unscale (q : Rotation) (p : Point) (i : Fin M.diagram.m) :
    sqDist p (Classification.TwoFanAttached.centers M q i)=45820^2*sqDist (inverseSample q p) (M.diagram.center i) := by
  have eq : vsmul 45820 (q.apply (inverseSample q p))=p := by
    rw [inverseSample,q.apply_inverse];ext <;> dsimp [vsmul] <;> ring
  calc
    _ = sqDist (vsmul 45820 (q.apply (inverseSample q p))) (Classification.TwoFanAttached.centers M q i) := by rw [eq]
    _ = _ := by rw [Classification.TwoFanAttached.centers,sqDist_scale,q.sqDist_apply]

/-- Every deep site serving the origin region has an original deep neighbor. The
ray leaving its true Voronoi cell transports each enlarged inner-circle target
first to a Delaunay neighbor and then to a distinct boundary site. -/
theorem near_deep_neighbor (hb : M.diagram.B=15) {z : Fin M.diagram.m}
    (deep : z∈deepSites M.diagram.center) (near : length (M.diagram.center z)≤upperRadius) :
    ∃ j∈deepSites M.diagram.center,VoronoiAdjacent M.diagram.center z j := by
  let D:=M.diagram
  by_contra none
  obtain ⟨q,t,ht,axis⟩:=Classification.TenDisk.alignment (D.center z)
  have len : length (D.center z)=t := by
    unfold length
    rw [←q.sqNorm_apply (D.center z),axis]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg ht]
  let u:ℝ:=45820*t/3
  have hu : 0≤u ∧ u≤3400 := by
    rw [len] at near
    norm_num [upperRadius,upperRadiusQ] at near
    dsimp [u]
    constructor <;> linarith only [ht,near]
  have axis' : Classification.TwoFanAttached.centers M q z=(3*u,0) := by
    dsimp only [D] at axis
    simp only [Classification.TwoFanAttached.centers,axis,u,vsmul]
    ext <;> ring
  apply DiskCovering.N30.Lower.B15.OneDeep.no_ring M hb q hu
  intro p _ miss bound
  rw [←axis',unscale] at miss bound
  let l:=length (vsub (inverseSample q p) (D.center z))
  have sq : l^2=sqDist (inverseSample q p) (D.center z) := length_sq _
  have rad : D.rho<l := by
    by_contra! bad
    have up := pow_le_pow_left₀ (length_nonneg _) bad 2
    rw [←sq] at miss
    have large:=mul_le_mul_of_nonneg_left up (sq_nonneg (45820:ℝ))
    have rim:=pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤45820) D.radius_nonneg)
      (scaled_radius M) 2
    rw [mul_pow] at rim
    linarith only [miss,large,rim]
  have disk : inUnitDisk (D.center z):=(unitDisk_iff _).mpr (by linarith only [D.radial_wall z,sq_nonneg D.rho])
  have hi:=Finset.mem_sdiff.mp deep
  obtain ⟨j,adj,rod⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle.circle_covered_by_neighbors D.covering D.radius_nonneg rad
    D.distinct disk (mem_interiorSites.mp hi.1) sq.symm
  have inside:=deep_neighbor_interior hi.1 hi.2 adj
  have shell : j∈shellSites D.center := by
    by_contra h
    exact none ⟨j,Finset.mem_sdiff.mpr ⟨inside,h⟩,adj⟩
  obtain ⟨_,o,ho,jo⟩:=Finset.mem_filter.mp shell
  have cap : sqDist p (Classification.TwoFanAttached.centers M q j)≤10017^2 := by
    rw [unscale]
    exact (mul_le_mul_of_nonneg_left (rod.trans_eq sq) (sq_nonneg (45820:ℝ))).trans bound
  have a:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤10017) cap
  have b:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤19982) (DiskCovering.N30.Lower.B15.OneDeep.adjacent_scaled M q jo)
  have last : length (vsub p (Classification.TwoFanAttached.centers M q o))≤30000 := by
    linarith only [length_vsub_triangle p (Classification.TwoFanAttached.centers M q j) (Classification.TwoFanAttached.centers M q o),a,b]
  exact ⟨o,ho,by
    change sqNorm (vsub p (Classification.TwoFanAttached.centers M q o))≤30000^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) last 2⟩

theorem two_are_adjacent (hb : M.diagram.B=15) {x y : Fin M.diagram.m}
    (deep : deepSites M.diagram.center={x,y}) :
    VoronoiAdjacent M.diagram.center x y := by
  let D:=M.diagram
  have rz : M.root.val∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩
  have near : length (D.center M.root.val)≤upperRadius := by
    have h:=length_le_radius_of_sqDist_le D.radius_nonneg (cell_distance_le D.covering M.at_origin)
    rw [length_vsub_swap,length_vsub_zero] at h
    exact h.trans (D.rho_lt.trans radius_lt_upperRadius).le
  obtain ⟨j,jd,e⟩:=near_deep_neighbor M hb rz near
  rw [deep,Finset.mem_insert,Finset.mem_singleton] at rz jd
  rcases rz with rx|ry <;> rcases jd with jx|jy
  · exact False.elim (e.1 (rx.trans jx.symm))
  · simpa only [rx,jy] using e
  · simpa only [ry,jx] using e.symm
  · exact False.elim (e.1 (ry.trans jy.symm))

theorem disks_meet (hb : M.diagram.B=15) {x y : Fin M.diagram.m}
    (deep : deepSites M.diagram.center={x,y}) :
    length (vsub (M.diagram.center x) (M.diagram.center y))≤2*M.diagram.rho := by
  obtain ⟨_,p,hx,hy⟩:=two_are_adjacent M hb deep
  exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk M.diagram.radius_nonneg
    (cell_distance_le M.diagram.covering hx) (cell_distance_le M.diagram.covering hy)

end
end DiskCovering.N30.Lower.B15.TwoDeep
