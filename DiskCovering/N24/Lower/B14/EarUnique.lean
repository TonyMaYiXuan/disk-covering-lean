module

public import DiskCovering.N24.Lower.B14.SupportWords

@[expose] public section

namespace DiskCovering.N24.Lower.B14.OwnerFan
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral Minimality.B13OwnerArea
open Energy.SupportCapacity.UnitCircleFootprint DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

private theorem tight_asin : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck comparisonQ (4957/20000)=true := by decide +kernel

private theorem gap_cap (hR : R≤comparisonRadius) (i : Fin D.B) :
    gap D i≤4957/10000 := by
  have angle (j : Fin D.B) : a D j≤4957/20000 := by
    have wall := D.radial_wall (D.boundary.owner j)
    have far := boundary_center_far D.covering (D.boundary.owner_boundary j)
    change 1-D.rho≤length (p D j) at far
    have pos : 0<length (p D j) := by linarith only [far,D.rho_half]
    have inside : length (p D j)≤1 := by
      change sqNorm (p D j)<1-D.rho^2 at wall
      rw [←length_sq] at wall
      nlinarith only [wall,sq_nonneg D.rho,sq_nonneg (length (p D j)-1),length_nonneg (p D j)]
    have near : |length (p D j)-1|≤D.rho := abs_le.mpr ⟨by linarith only [far],by linarith only [inside,D.radius_nonneg]⟩
    have hu : D.rho<1 := by linarith [D.rho_half]
    have hs := Energy.SupportCapacity.UnitCircleFootprint.angle_mem D.radius_nonneg hu pos near
    change a D j ∈ Set.Ico 0 (Real.pi / 2) at hs
    have eq := Energy.SupportCapacity.UnitCircleFootprint.circle_identity D.radius_nonneg hu pos near
    change (length (p D j) - Real.cos (a D j))^2 + Real.sin (a D j)^2 = D.rho^2 at eq
    have bound : Real.sin (a D j)≤D.rho := by
      by_contra! bad
      have v := mul_pos (sub_pos.mpr bad) (by linarith [D.radius_nonneg] : 0<Real.sin (a D j)+D.rho)
      nlinarith only [v,eq,sq_nonneg (length (p D j)-Real.cos (a D j))]
    have b := Real.arcsin_le_arcsin bound
    rw [Real.arcsin_sin (by linarith [hs.1,Real.pi_pos]) hs.2.le] at b
    have cap := DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound tight_asin (D.rho_lt.le.trans hR)
    push_cast at cap
    exact b.trans cap
  linarith only [gap_bound D i,angle i,angle (D.boundary.next i)]

private theorem ear_gap (hR : R≤comparisonRadius) {i : Fin D.B} (ear : Ear D i) :
    gap D i+gap D (D.boundary.next i)≤211/1000*Real.pi := by
  obtain ⟨f,hf⟩ := ear
  exact DiskCovering.N24.Lower.B14.M23Ear.two_step D hR i f (by rw [hf]; simp) (by rw [hf]; simp) (by rw [hf]; simp)

private theorem no_adjacent_ear (hb : D.B=14) {i : Fin D.B} (a : Ear D i)
    (b : Ear D (D.boundary.next i)) : False := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  let j := D.boundary.next i
  let k := D.boundary.next j
  let l := D.boundary.next k
  have dF := boundary_face_directed D.boundary D.normalizedCover D.rho_half j f
    (by rw [hf]; simp [j]) (by rw [hf]; simp [j])
  have dG := boundary_face_directed D.boundary D.normalizedCover D.rho_half j g
    (by rw [hg]; simp [j]) (by rw [hg]; simp [j])
  have eq := directed_edge_unique D.normalizedCover f g _ dF dG
  have mem : D.boundary.owner i∈g.val := by rw [←eq,hf]; simp
  rw [hg] at mem
  have vnext (s : Fin D.B) : (D.boundary.next s).val=(s.val+1)%14 := by
    change (s.val + 1) % D.B = _
    exact congrArg (fun n => (s.val + 1) % n) hb
  have vv : i.val<14 := hb ▸ i.isLt
  rcases Finset.mem_insert.mp mem with m|m
  · have t := congrArg Fin.val (D.owner_injective m)
    simp only [vnext] at t; omega
  rcases Finset.mem_insert.mp m with m|m
  · have t := congrArg Fin.val (D.owner_injective m)
    simp only [vnext] at t; omega
  · have t := congrArg Fin.val (D.owner_injective (Finset.mem_singleton.mp m))
    simp only [vnext] at t; omega

/-- Two distinct physical ears use disjoint pairs of successive gaps.
Those four gaps plus the ten remaining original owner gaps cannot wind
once. This holds for all three physical B14 layers. -/
theorem unique_ear (hR : R≤comparisonRadius) (hb : D.B=14) {i j : Fin D.B}
    (hi : Ear D i) (hj : Ear D j) : i=j := by
  by_contra ne
  let x := D.boundary.next i
  let y := D.boundary.next j
  have ix : i≠x := (D.boundary.next_ne_self (by change 2≤D.B; omega) i).symm
  have jy : j≠y := (D.boundary.next_ne_self (by change 2≤D.B; omega) j).symm
  have xy : x≠y := D.boundary.next_injective.ne ne
  have xj : x≠j := by
    intro h
    exact no_adjacent_ear D hb hi (show Ear D x by rw [h]; exact hj)
  have iy : i≠y := by
    intro h
    exact no_adjacent_ear D hb hj (show Ear D y by rw [←h]; exact hi)
  let S : Finset (Fin D.B) := {i,x,j,y}
  let T := Finset.univ\S
  have card : S.card=4 := by simp [S,ix,ne,iy,xj,xy,jy]
  have rest : T.card=10 := by simp [T,Finset.card_sdiff_of_subset (Finset.subset_univ _),card,hb]
  have budget := Finset.sum_le_sum (s:=T) (fun t _ => gap_cap D hR t)
  simp only [Finset.sum_const,rest,nsmul_eq_mul,Nat.cast_ofNat] at budget
  have ssum : (∑ t∈S,gap D t)=gap D i+gap D x+gap D j+gap D y := by
    simp [S,ix,ne,iy,xj,xy,jy,add_assoc]
  have split : (∑ t∈S,gap D t)+(∑ t∈T,gap D t)=∑ t,gap D t := by
    simp [T]
  rw [ssum,gap_sum] at split
  have ai := ear_gap D hR hi
  have aj := ear_gap D hR hj
  change gap D i+gap D x≤_ at ai
  change gap D j+gap D y≤_ at aj
  linarith only [split,budget,ai,aj,Real.pi_gt_d20]

end
end DiskCovering.N24.Lower.B14.OwnerFan
