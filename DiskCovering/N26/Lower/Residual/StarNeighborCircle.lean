module

public import DiskCovering.N26.Lower.Classification.SeventeenCore
public import DiskCovering.Geometry.Circle.HarmonicCircleMass
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle
public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqDist_eq sqDist_pos sqNorm unitDisk_iff vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiNeighborCircle Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Wheel.RelativeBoundaryAngle
open Geometry.Wheel.PolarChordDistance Geometry.Circle.HarmonicCircleMass Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

/-- The shorter representative of a difference of two direction angles in one
full turn. This also handles the two sides of the zero-angle seam. -/
theorem periodic_arccos {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) (2*Real.pi))
    (hb : b∈Set.Icc (0:ℝ) (2*Real.pi)) :
    ∃ k : ℤ, |a-(b+(k:ℝ)*(2*Real.pi))| = Real.arccos (Real.cos (a-b)) := by
  have aux {d : ℝ} (hd : |d|≤Real.pi) : |d|=Real.arccos (Real.cos d) := by
    rw [←Real.cos_abs d,Real.arccos_cos (abs_nonneg _) hd]
  by_cases hp : Real.pi<a-b
  · refine ⟨1,?_⟩
    have d : a-(b+((1:ℤ):ℝ)*(2*Real.pi))=(a-b)-2*Real.pi := by norm_num; ring
    rw [d]
    calc
      _ = Real.arccos (Real.cos ((a-b)-2*Real.pi)) :=
        aux ((abs_le).2 ⟨by linarith,by linarith [ha.2,hb.1,Real.pi_pos]⟩)
      _ = _ := by rw [Real.cos_sub_two_pi]
  by_cases hn : a-b< -Real.pi
  · refine ⟨-1,?_⟩
    have d : a-(b+((-1:ℤ):ℝ)*(2*Real.pi))=(a-b)+2*Real.pi := by norm_num; ring
    rw [d]
    calc
      _=Real.arccos (Real.cos ((a-b)+2*Real.pi)) :=
        aux ((abs_le).2 ⟨by linarith [ha.1,hb.2,Real.pi_pos],by linarith⟩)
      _=_ := by rw [Real.cos_add_two_pi]
  · refine ⟨0,?_⟩
    simpa using aux ((abs_le).2 ⟨le_of_not_gt hn,le_of_not_gt hp⟩)

def scaledSite {n : ℕ} (c : Fin n → Point) (i : Fin n) : Point :=
  vsmul (1/workingUpper) (c i)

theorem scaled_diff (p q : Point) :
    sqNorm (vsub (vsmul (1/workingUpper) p) (vsmul (1/workingUpper) q))=
      sqDist p q/workingUpper^2 := by
  dsimp [sqNorm,vsub,vsmul,sqDist]
  ring

theorem neighbor_direction {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (cap : R≤workingUpper) {z : Fin D.m} (hz : z∉unitBoundaryCells D.center) (θ : ℝ) :
    ∃ i∈neighbors D.center z,
      sqDist (unitPoint θ) (vsub (scaledSite D.center i) (scaledSite D.center z))≤1 := by
  let q := vadd (D.center z) (vsmul workingUpper (unitPoint θ))
  have status : inUnitDisk (D.center z) := (unitDisk_iff _).2 (by
    linarith [D.radial_wall z,sq_nonneg D.rho])
  have eq : sqDist q (D.center z)=workingUpper^2 := by
    have one := unitPoint_sqNorm θ
    dsimp [sqNorm] at one
    dsimp [q,sqDist,vadd,vsmul]
    nlinarith only [congrArg (fun v : ℝ => workingUpper^2*v) one]
  obtain ⟨i,hi,hq⟩ := circle_covered_by_neighbors D.covering D.radius_nonneg
    (D.rho_lt.trans_le cap) D.distinct status hz eq
  have id : sqDist (unitPoint θ) (vsub (scaledSite D.center i) (scaledSite D.center z))=
      sqDist q (D.center i)/workingUpper^2 := by
    dsimp [q,scaledSite,sqDist,vsub,vsmul,vadd]
    field_simp [workingUpper_pos.ne']; ring
  exact ⟨i,mem_neighbors.mpr hi,id.trans_le ((div_le_one (sq_pos_of_pos workingUpper_pos)).2 hq)⟩

theorem neighbor_distance {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (cap : R≤workingUpper) {z i : Fin D.m} (hi : i∈neighbors D.center z) :
    let L := length (vsub (scaledSite D.center i) (scaledSite D.center z))
    0<L ∧ L≤2 := by
  let v := vsub (scaledSite D.center i) (scaledSite D.center z)
  have adj := mem_neighbors.mp hi
  have hd := sqDist_pos (D.distinct.ne adj.1.symm)
  have eq : (length v)^2=sqDist (D.center i) (D.center z)/workingUpper^2 := by
    rw [length_sq]; exact scaled_diff _ _
  obtain ⟨_,w,hwz,hwi⟩ := adj
  have hiw := cell_distance_le D.covering hwi
  have hzw := cell_distance_le D.covering hwz
  have dcap := length_vsub_triangle (D.center i) w (D.center z)
  have d1 := length_le_radius_of_sqDist_le D.radius_nonneg (sqDist_swap _ _ ▸ hiw)
  have d2 := length_le_radius_of_sqDist_le D.radius_nonneg hzw
  have raw : length (vsub (D.center i) (D.center z))≤2*workingUpper := by
    have r := D.rho_lt.trans_le cap
    linarith only [d1,d2,dcap,r]
  have raw2 := mul_self_le_mul_self (length_nonneg _) raw
  have orig : (length (vsub (D.center i) (D.center z)))^2=sqDist (D.center i) (D.center z) :=
    length_sq _
  have hhi : sqDist (D.center i) (D.center z)/workingUpper^2 ≤4 := by
    apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
    nlinarith only [raw2,orig]
  have hlo := div_pos hd (sq_pos_of_pos workingUpper_pos)
  dsimp only
  constructor
  · exact lt_of_le_of_ne (length_nonneg _) (fun e => by rw [←e] at eq; nlinarith only [hlo,eq])
  · by_contra! hbad
    nlinarith only [eq,hhi,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤2) hbad]

/-- The exact mass of every neighbor disk on the same translated circle. The
actual covering radius is strictly below the tested radius, so the common
Voronoi ray-exit theorem applies to all directions. -/
theorem neighbor_mass {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (cap : R≤workingUpper) {z : Fin D.m} (hz : z∉unitBoundaryCells D.center)
    {b u h : ℝ} (hu : 0<u) (hh : 0≤h) (hx : sqNorm (scaledSite D.center z)≤h^2)
    (positive : 0≤densityMinimum b u h) :
    Real.pi≤∑ i∈neighbors D.center z,capMass b u (length (scaledSite D.center i))
      (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z)) := by
  let S := scaledSite D.center
  let X := S z
  let v := fun i => vsub (S i) X
  let p := fun i => Geometry.CentralPatch.DiskRayCone.phase (v i)
  let a := fun i => Real.arccos (length (v i)/2)
  have hp (i : Fin D.m) : p i∈Set.Icc (0:ℝ) (2*Real.pi) :=
    ⟨(Geometry.CentralPatch.DiskRayCone.phase_mem _).1,(Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩
  have hs (i : Fin D.m) (hi : i∈neighbors D.center z) : 0<length (v i) ∧ length (v i)≤2 :=
    neighbor_distance D cap hi
  have rep (i : Fin D.m) (hi : i∈neighbors D.center z) :
      v i=polarPoint (length (v i)) (p i) := Geometry.CentralPatch.DiskRayCone.phase_rep _ (hs i hi).1
  have cov := Geometry.Circle.WeightedCircularCaps.total_le_sum_caps (neighbors D.center z) p a
    (primitive b u X) (period:=2*Real.pi) (total:=2*Real.pi)
    (by positivity) (primitive_monotone hu hh hx positive) (primitive_period b u X)
    (fun i _ => hp i) (fun i _ => ⟨Real.arccos_nonneg _,by
      have := Real.arccos_le_pi (length (v i)/2)
      dsimp [a]; linarith⟩) (by
      intro θ ht0 ht1
      obtain ⟨i,hi,hd⟩ := neighbor_direction D cap hz θ
      obtain ⟨k,hk⟩ := periodic_arccos ⟨ht0.le,ht1.le⟩ (hp i)
      refine ⟨i,hi,k,hk.trans_le (Real.antitone_arccos ?_)⟩
      change sqDist (unitPoint θ) (v i)≤1 at hd
      rw [sqDist_eq,unitPoint_sqNorm,←length_sq,rep i hi] at hd
      rw [show unitPoint θ=polarPoint 1 θ from rfl,dot_polarPoint] at hd
      have hl : length (polarPoint (length (v i)) (p i))=length (v i) := by
        simp [length,sqNorm_polarPoint]
      rw [hl,show p i-θ= -(θ-p i) by ring,Real.cos_neg] at hd
      apply le_of_not_gt
      intro bad
      have fail := mul_lt_mul_of_pos_left bad (hs i hi).1
      nlinarith only [hd,fail])
  have each (i : Fin D.m) (hi : i∈neighbors D.center z) :=
    capMass_eq_halfMass (b:=b) (c:=u) (hs i hi).1 (rep i hi) (hs i hi).2
  have convertSum : (∑ i∈neighbors D.center z,capMass b u (length (S i))
      (length (v i)) (sqNorm X))=
      (∑ i∈neighbors D.center z, ((primitive b u X) (p i+a i)-(primitive b u X) (p i-a i)))/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl each
  change Real.pi≤∑ i∈neighbors D.center z,capMass b u (length (S i)) (length (v i)) (sqNorm X)
  rw [convertSum]
  linarith only [cov]

end
end DiskCovering.N26.Lower.Residual.Star
