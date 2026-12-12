module

public import DiskCovering.N26.Lower.Residual.StarNeighborCircle
public import DiskCovering.Geometry.CentralPatch.CentralBarrier

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover length_vsmul_nonneg)
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.Wheel.RelativeBoundaryAngle Geometry.Wheel.PolarChordDistance
open scoped Classical BigOperators
noncomputable section

def testAperture (R t : ℝ) : ℝ :=
  if t=0 then 0 else Real.arccos ((R^2+t^2-1)/(2*R*t))

theorem scaled_length {n : ℕ} (c : Fin n → Point) (i : Fin n) :
    length (scaledSite c i)=length (c i)/workingUpper := by
  rw [scaledSite,length_vsmul_nonneg _ _ (div_nonneg zero_le_one workingUpper_pos.le)]
  ring

/-- Full angular budget on a concentric physical test circle. The aperture
keeps the distance of each original center from the origin. -/
theorem covered_test_circle {n : ℕ} {s : ℝ} (D : RadialStrictVoronoiCover n s)
    (cap : s≤workingUpper) {R : ℝ} (hR : 1<R) (T : Finset (Fin D.m))
    (hc : ∀ θ, ∃ i∈T,sqDist (polarPoint (workingUpper*R) θ) (D.center i)≤D.rho^2) :
    Real.pi≤∑ i∈T,testAperture R (length (scaledSite D.center i)) := by
  let S := scaledSite D.center
  let p := fun i => Geometry.CentralPatch.DiskRayCone.phase (S i)
  let a := fun i => testAperture R (length (S i))
  have hp (i : Fin D.m) : p i∈Set.Icc (0:ℝ) (2*Real.pi) :=
    ⟨(Geometry.CentralPatch.DiskRayCone.phase_mem _).1,(Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩
  apply Geometry.FiniteComplex.FiniteIntervalCover.pi_le_sum_of_circle_cover T p a (fun i _ => hp i)
  · intro i _
    dsimp [a,testAperture]
    split_ifs <;> first | exact ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩ | exact ⟨le_rfl,Real.pi_pos.le⟩
  intro θ ht0 ht1
  have ur := workingUpper_pos
  have rpos : 0<R := by linarith
  let q := polarPoint (workingUpper*R) θ
  obtain ⟨i,hT,hi⟩ := hc θ
  have r := D.rho_lt.trans_le cap
  have normalized : sqDist (polarPoint R θ) (S i)≤1 := by
    have scale : sqDist (polarPoint R θ) (S i)=sqDist q (D.center i)/workingUpper^2 := by
      dsimp [q,S,scaledSite,polarPoint,vsmul,sqDist]
      field_simp [ur.ne']
    rw [scale]
    apply (div_le_one (sq_pos_of_pos ur)).2
    nlinarith only [hi,mul_self_le_mul_self D.radius_nonneg r.le]
  have pos : 0<length (S i) := by
    by_contra! hbad
    have hzero : length (S i)=0 := le_antisymm hbad (length_nonneg _)
    have both : S i=(0,0) := by
      have h := length_sq (S i)
      rw [hzero] at h
      apply Prod.ext <;> dsimp [sqNorm] at h <;> nlinarith [sq_nonneg (S i).1,sq_nonneg (S i).2]
    rw [both] at normalized
    simp only [sqDist,sub_zero] at normalized
    change sqNorm (polarPoint R θ)≤1 at normalized
    rw [sqNorm_polarPoint] at normalized
    nlinarith only [normalized,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) hR]
  have rep := Geometry.CentralPatch.DiskRayCone.phase_rep (S i) pos
  have wid : (R^2+(length (S i))^2-1)/(2*R*length (S i))≤Real.cos (θ-p i) := by
    apply (div_le_iff₀ (by positivity)).2
    rw [sqDist_eq,sqNorm_polarPoint,←length_sq (S i)] at normalized
    have dotp : dot (polarPoint R θ) (S i)=R*length (S i)*Real.cos (θ-p i) := by
      conv_lhs => rw [rep,dot_polarPoint]
      rw [show Geometry.CentralPatch.DiskRayCone.phase (S i)-θ= -(θ-p i) by dsimp [p]; ring,Real.cos_neg]
    rw [dotp] at normalized
    linarith
  obtain ⟨k,hk⟩ := periodic_arccos ⟨ht0.le,ht1.le⟩ (hp i)
  refine ⟨i,hT,k,?_⟩
  dsimp only [a,testAperture]
  rw [ite_eq_right pos.ne',hk]
  exact Real.antitone_arccos wid

theorem test_circle {n : ℕ} {s : ℝ} (D : RadialStrictVoronoiCover n s)
    (cap : s≤workingUpper) {R : ℝ} (hR : 1<R) (inside : workingUpper*R≤1) :
    Real.pi≤∑ i : Fin D.m,testAperture R (length (scaledSite D.center i)) := by
  apply covered_test_circle D cap hR Finset.univ
  intro θ
  have hin : inUnitDisk (polarPoint (workingUpper*R) θ) := (unitDisk_iff _).2 (by
    rw [sqNorm_polarPoint]
    nlinarith only [mul_self_le_mul_self (mul_nonneg workingUpper_pos.le (by linarith)) inside])
  obtain ⟨i,hi⟩ := D.covering.2 _ hin
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem owner_test_circle {n : ℕ} {s : ℝ} (D : RadialStrictVoronoiCover n s)
    (cap : s≤workingUpper) :
    Real.pi≤∑ i∈unitBoundaryCells D.center,testAperture (1/workingUpper) (length (scaledSite D.center i)) := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  apply covered_test_circle D cap (by norm_num [workingUpper]) (unitBoundaryCells D.center)
  intro θ
  let q := polarPoint (workingUpper*(1/workingUpper)) θ
  have unit : sqNorm q=1 := by simp [q,sqNorm_polarPoint]
  obtain ⟨i,_,near⟩ := Finset.exists_min_image Finset.univ (fun j => sqDist q (D.center j))
    Finset.univ_nonempty
  have cell : VoronoiCell D.center i q := ⟨(unitDisk_iff _).2 unit.le, fun j => near j (Finset.mem_univ _)⟩
  have own : i∈unitBoundaryCells D.center := Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,unit,cell⟩
  exact ⟨i,own,cell_distance_le D.covering cell⟩

/-- All shell sites and all owners miss the small closed disk opposite the
unique deep center. The actual smaller working radius provides strict slack
at its boundary. -/
theorem deep_radius {n : ℕ} {s : ℝ} (D : RadialStrictVoronoiCover n s)
    (cap : s≤workingUpper) {z : Fin D.m} (hz : deepSites D.center={z}) :
    length (scaledSite D.center z)≤5-1/workingUpper := by
  let L := 1-4*workingUpper
  have hL : 0<L := by norm_num [L,workingUpper]
  have hu : 0<workingUpper := workingUpper_pos
  have r := D.rho_lt.trans_le cap
  have ubi {q : Point} (hq : length q=L) : sqDist q (D.center z)≤D.rho^2 := by
    obtain ⟨i,notOwner,hnear⟩ := central_point_has_interior_owner D.covering
      (show L≤1 by dsimp [L]; linarith) (show L+2*D.rho<1 by dsimp [L]; linarith) hq.le
    have hin : i∈deepSites D.center := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr notOwner,by
      intro shell
      have far := shell_far D.covering shell
      have near := length_le_radius_of_sqDist_le D.radius_nonneg hnear
      have length := length_vsub_triangle (D.center i) q (0,0)
      rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (D.center i) q,hq] at length
      dsimp [L] at length
      linarith⟩
    rw [hz,Finset.mem_singleton] at hin
    simpa only [hin] using hnear
  rw [scaled_length]
  apply (div_le_iff₀ hu).2
  have want : (5-1/workingUpper)*workingUpper=5*workingUpper-1 := by field_simp [hu.ne']
  rw [want]
  let X := D.center z
  by_cases hx : length X=0
  · change length X≤_
    rw [hx]
    norm_num [workingUpper]
  have xn := lt_of_le_of_ne (length_nonneg X) (Ne.symm hx)
  let p := vsmul (-L/length X) X
  have pL : length p=L := by
    have sqp : sqNorm p=L^2 := by
      rw [show sqNorm p=(-L/length X)^2*sqNorm X from sqNorm_scale ..,←length_sq]
      field_simp [hx]
    change Real.sqrt (sqNorm p)=L
    rw [sqp,Real.sqrt_sq hL.le]
  have dist : sqDist p X=(L+length X)^2 := by
    have coeff : sqDist p X=(-L/length X-1)^2*sqNorm X := by dsimp [p,sqNorm,sqDist,vsmul]; ring
    rw [coeff,←length_sq]
    field_simp [hx]; ring
  have bound := ubi pL
  change sqDist p X≤D.rho^2 at bound
  rw [dist] at bound
  have le : L+length X≤D.rho := by
    by_contra! hbad
    nlinarith only [bound,mul_self_lt_mul_self D.radius_nonneg hbad]
  dsimp [L] at le
  linarith only [le,r]

end
end DiskCovering.N26.Lower.Residual.Star
