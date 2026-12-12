module

public import DiskCovering.N30.Lower.B17.OneDeep.Source
public import DiskCovering.Geometry.Circle.HarmonicCapEnvelope
public import DiskCovering.Geometry.Circle.HarmonicCircleMass
public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import DiskCovering.Geometry.Rod.AngularHolonomy

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length sqNorm unitDisk_iff vadd vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover length_vsmul_nonneg)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical
noncomputable section

section Scaling
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def scaledSite (i : Fin D.m) : Point:=vsmul upperRadius⁻¹ (D.center i)

private theorem Upos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]

theorem vector_eq (z i : Fin D.m) :
    vsub (scaledSite D i) (scaledSite D z)=vsmul upperRadius⁻¹ (vsub (D.center i) (D.center z)):=by
  ext <;> dsimp [scaledSite,vsmul,vsub] <;> ring

end Scaling

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)

theorem neighbor_range (z i : Fin D.m) (h : i∈neighbors D.center z) :
    0<length (vsub (scaledSite D i) (scaledSite D z)) ∧ length (vsub (scaledSite D i) (scaledSite D z))≤2:=by
  have valid:=mem_neighbors.mp h
  have sep : (vsub (D.center i) (D.center z))≠(0,0):=by
    intro e
    have u:=congrArg Prod.fst e
    have v:=congrArg Prod.snd e
    exact valid.1 (D.distinct (Prod.ext (by dsimp [vsub] at u;linarith)
      (by dsimp [vsub] at v;linarith)))
  have len:=DiskCovering.Geometry.Rod.AngularHolonomy.length_pos_of_ne_origin sep
  obtain ⟨_,w,wz,wi⟩:=valid
  have maxlen:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (cell_distance_le D.covering wi) (cell_distance_le D.covering wz)
  change length (vsub (D.center i) (D.center z))≤2*D.rho at maxlen
  have u:=Upos
  rw [vector_eq,length_vsmul_nonneg _ _ (inv_nonneg.mpr u.le)]
  refine ⟨mul_pos (inv_pos.mpr u) len,?_⟩
  calc
    _≤upperRadius⁻¹*(2*upperRadius):=mul_le_mul_of_nonneg_left
      (by linarith only [maxlen,D.rho_lt.trans radius_lt_upperRadius]) (inv_nonneg.mpr u.le)
    _=2:=by field_simp [u.ne']

theorem physical_footprint (z : Fin D.m) (hz : z∈D.interiorSites) (a : ℝ) :
    ∃ i∈neighbors D.center z,sqDist (boundaryPoint a) (vsub (scaledSite D i) (scaledSite D z))≤1:=by
  let p:=vadd (D.center z) (vsmul upperRadius (boundaryPoint a))
  have circle : sqDist p (D.center z)=upperRadius^2:=by
    have unit:=boundaryPoint_sqNorm a
    dsimp [p,vadd,vsmul,sqDist,sqNorm] at unit ⊢
    linear_combination upperRadius^2*unit
  have inside : inUnitDisk (D.center z):=(unitDisk_iff _).mpr (by linarith only [D.radial_wall z,sq_nonneg D.rho])
  obtain ⟨i,adj,small⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle.circle_covered_by_neighbors D.covering D.radius_nonneg
    (D.rho_lt.trans radius_lt_upperRadius) D.distinct inside (mem_interiorSites.mp hz) circle
  have eq : sqDist p (D.center i)=upperRadius^2*sqDist (boundaryPoint a) (vsub (scaledSite D i) (scaledSite D z)):=by
    dsimp [p,scaledSite,vsmul,vsub,vadd,sqDist]
    field_simp [Upos.ne']; ring
  rw [eq] at small
  refine ⟨i,mem_neighbors.mpr adj,?_⟩
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos Upos)).mp (by simpa only [mul_one] using small)

/-- Actual neighboring sites receive the full harmonic mass of the source circle;
its common eccentricity and every original radius are retained in each summand. -/
theorem harmonic_mass (z : Fin D.m) (hz : z∈D.interiorSites) (b c h : ℝ)
    (hc : 0<c) (hh : 0≤h) (rad : sqNorm (scaledSite D z)≤h^2) (density : 0≤densityMinimum b c h) :
    Real.pi≤∑ i∈neighbors D.center z,capMass b c (length (scaledSite D i))
      (length (vsub (scaledSite D i) (scaledSite D z))) (sqNorm (scaledSite D z)) := by
  let X:=scaledSite D z
  let v (i : Fin D.m):=vsub (scaledSite D i) X
  let len (i : Fin D.m):=length (v i)
  let center (i : Fin D.m):=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (v i)
  let radius (i : Fin D.m):=Real.arccos (len i/2)
  let F:=primitive b c X
  have bound:=neighbor_range D z
  have pointwise (i : Fin D.m) (hi : i∈neighbors D.center z) :
      (F (center i+radius i)-F (center i-radius i))/2=capMass b c (length (scaledSite D i)) (len i) (sqNorm X):=
    (capMass_eq_halfMass (bound i hi).1 (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ (bound i hi).1) (bound i hi).2).symm
  have hit (θ : ℝ) (h0 : 0<θ) (hpi : θ<2*Real.pi) :
      ∃ i∈neighbors D.center z,∃ l : ℤ,|θ-(center i+(l:ℝ)*(2*Real.pi))|≤radius i:=by
    let τ:=2*Real.pi
    have tp : 0<τ:=by dsimp [τ];positivity
    obtain ⟨i,hi,close⟩:=physical_footprint D z hz (θ/τ)
    have unit : vsmul 1 (boundaryPoint (θ/τ))=boundaryPoint (θ/τ):=by ext <;> simp [vsmul]
    have leg : sqDist (vsmul 1 (boundaryPoint (θ/τ))) (v i)≤(1:ℝ)^2:=by simpa only [unit,one_pow] using close
    have arc:=DiskCovering.Geometry.Circle.CircleDiskCapacity.disk_footprint (by norm_num : (0:ℝ)<1) (bound i hi).1 leg
    obtain ⟨l,ha⟩:=arc
    have half : DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 1 (len i)=radius i/Real.pi:=by
      have pos : 0<len i:=(bound i hi).1
      have same : ((len i)^2+(1:ℝ)^2-1^2)/(2*len i*1)=len i/2:=by field_simp [pos.ne']; ring
      exact congrArg (fun a : ℝ=>Real.arccos a/Real.pi) same
    change |θ/τ-center i/τ-(l:ℝ)|≤DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 1 (len i)/2 at ha
    rw [half] at ha
    have scaled : θ-(center i+(l:ℝ)*τ)=τ*(θ/τ-center i/τ-(l:ℝ)):=by field_simp [tp.ne']; ring
    refine ⟨i,hi,l,?_⟩
    change |θ-(center i+(l:ℝ)*τ)|≤radius i
    rw [scaled,abs_mul,abs_of_pos tp]
    calc
      _≤τ*(radius i/Real.pi/2):=mul_le_mul_of_nonneg_left ha tp.le
      _=radius i:=by dsimp [τ];field_simp [Real.pi_ne_zero]
  have mass:=DiskCovering.Geometry.Circle.WeightedCircularCaps.pi_le_sum_halfMass (neighbors D.center z) center radius F
    (primitive_monotone hc hh rad density) (primitive_period b c X)
    (fun i _=>⟨(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).1,(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩)
    (fun i _=>⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩) hit
  exact mass.trans_eq (Finset.sum_congr rfl pointwise)

end
end DiskCovering.N30.Lower.B17.OneDeep
