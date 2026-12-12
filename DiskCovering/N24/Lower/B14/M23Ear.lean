module

public import DiskCovering.N24.Lower.Minimality.B13OwnerArea
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

namespace DiskCovering.N24.Lower.B14.M23Ear
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open Geometry.Basic (dot length length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Basic.VectorAngle Geometry.Rod.TwoLayerBoundaryCount
open Minimality.B13OwnerArea Geometry.Wheel.WheelTriangleGeometry Energy.SupportCapacity.SupportCapacityGeometry
open scoped Classical
noncomputable section

private theorem sqdist (x y : Point) :
    sqDist x y=length x^2+length y^2-2*dot x y := by
  rw [length_sq,length_sq]; dsimp [sqDist,sqNorm,dot]; ring

/-- The common face intersects all three original owner disks. A lower
bound on the physical distances of its two end centers from the origin
therefore gives an upper bound for their principal polar angle. -/
theorem chord_angle {P T : Point} (hP : 1-comparisonRadius≤length P)
    (hT : 1-comparisonRadius≤length T)
    (hcut : sqDist P T≤(2*comparisonRadius)^2) : angle P T≤211/1000*Real.pi := by
  let U := comparisonRadius
  let u := angle P T/2
  let s := Real.sin u
  have hp : 0≤1-U := by norm_num [U,comparisonRadius,comparisonQ]
  have hnn : 0≤u := by dsimp [u]; linarith only [(angle_mem_Icc P T).1]
  have hπ : u≤Real.pi/2 := by dsimp [u]; linarith only [(angle_mem_Icc P T).2]
  have hs : 0≤s := Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos])
  have hcos : Real.cos (angle P T)=1-2*s^2 := by
    dsimp only [s,u]
    conv_lhs => rw [show angle P T=2*(angle P T/2) by ring,Real.cos_two_mul_eq_one_sub]
  have hid : sqDist P T=(length P-length T)^2+4*(length P*length T)*s^2 := by
    rw [sqdist,Geometry.Basic.VectorAngle.gram,hcos]; ring
  have hz : (1-U)^2≤length P*length T := by
    simpa only [pow_two] using mul_le_mul hP hT hp (length_nonneg _)
  have hsq : (2*(1-U)*s)^2≤(2*U)^2 := by
    rw [hid] at hcut
    nlinarith only [hcut,sq_nonneg (length P-length T),mul_le_mul_of_nonneg_right hz (sq_nonneg s)]
  have U₀ : 0≤U := by norm_num [U,comparisonRadius,comparisonQ]
  have H := (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) hp) hs) (mul_nonneg (by norm_num) U₀)).mp hsq
  by_contra! large
  have hm : (3313/10000:ℝ)≤u := by dsimp only [u]; linarith only [large,Real.pi_gt_d20]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤3313/10000)
    hπ hm
  have low := (Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤3313/10000)).trans hsin
  change _≤s at low
  norm_num [U,comparisonRadius,comparisonQ] at H
  linarith only [H,low]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem common_dot (hR : R≤comparisonRadius) (i : Fin D.B) (f : VoronoiFace D.center)
    (hi : D.boundary.owner i∈f.val) : 0<dot (D.witness f) (p D i) := by
  have rad := D.rho_lt.le.trans hR
  have hmin := boundary_center_far D.covering (D.boundary.owner_boundary i)
  have hdelta : D.rho<length (p D i) := by linarith only [hmin,rad,comparison_lt_quarter]
  have hl := mul_pos (sub_pos.mpr hdelta) (by linarith [D.radius_nonneg] : 0<length (p D i)+D.rho)
  have hrd := D.witness_rods f hi
  change sqDist (D.witness f) (p D i)≤D.rho^2 at hrd
  rw [sqdist] at hrd
  nlinarith only [hrd,hl,sq_nonneg (length (D.witness f))]

theorem two_step (hR : R≤comparisonRadius) (i : Fin D.B) (f : VoronoiFace D.center)
    (ha : D.boundary.owner i∈f.val) (hb : D.boundary.owner (D.boundary.next i)∈f.val)
    (hc : D.boundary.owner (D.boundary.next (D.boundary.next i))∈f.val) :
    gap D i+gap D (D.boundary.next i)≤211/1000*Real.pi := by
  let j := D.boundary.next i
  let k := D.boundary.next j
  have sum := Geometry.Basic.SignedAngle.value_add_of_halfPlane (common_dot D hR i f ha)
    (common_dot D hR j f hb) (common_dot D hR k f hc)
  have rad := D.rho_lt.le.trans hR
  have lower (t : Fin D.B) : 1-comparisonRadius≤length (p D t) := by
    linarith only [rad,boundary_center_far D.covering (D.boundary.owner_boundary t)]
  have arc := edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f ha) (D.witness_rods f hc)
  have len : length (vsub (p D i) (p D k))≤2*comparisonRadius := arc.trans (by linarith only [rad])
  have hsq := (sq_le_sq₀ (length_nonneg _) ((length_nonneg _).trans len)).mpr len
  rw [length_sq] at hsq
  have bound := chord_angle (lower i) (lower k) hsq
  change Geometry.Basic.SignedAngle.value (p D i) (p D j)+Geometry.Basic.SignedAngle.value (p D j) (p D k)≤_
  exact (le_of_eq sum).trans (((le_abs_self _).trans_eq (Geometry.Basic.SignedAngle.abs_value _ _)).trans bound)

/-- A triangle with two distinct exterior cycle edges has three consecutive
owners. This argument uses their original labels and works across the seam. -/
theorem collision {F : Fin D.B → VoronoiFace D.center}
    (rows : ∀ i,D.boundary.owner i∈(F i).val ∧ D.boundary.owner (D.boundary.next i)∈(F i).val)
    {i k : Fin D.B} (hik : i≠k) (same : F i=F k) :
    ∃ t : Fin D.B, D.boundary.owner t∈(F t).val ∧
      D.boundary.owner (D.boundary.next t)∈(F t).val ∧
      D.boundary.owner (D.boundary.next (D.boundary.next t))∈(F t).val := by
  have pos : 2≤D.B := by have H := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega
  have memi := rows i
  have memk := rows k
  by_cases h : D.boundary.next i=k
  · refine ⟨i,memi.1,memi.2,?_⟩
    rw [h,same]; exact memk.2
  by_cases h' : D.boundary.next k=i
  · refine ⟨k,memk.1,memk.2,?_⟩
    rw [h',←same]; exact memi.2
  have nr := D.boundary.next_injective.ne hik
  have sep (a b : Fin D.B) (hne : a≠b) : D.boundary.owner a ≠ D.boundary.owner b := D.owner_injective.ne hne
  let group : Finset (Fin D.m) := {D.boundary.owner i,D.boundary.owner (D.boundary.next i),
    D.boundary.owner k,D.boundary.owner (D.boundary.next k)}
  have card : group.card=4 := by
    simp [group,sep _ _ (D.boundary.next_ne_self pos i).symm,sep _ _ hik,sep _ _ (Ne.symm h'),
      sep _ _ h,sep _ _ nr,sep _ _ (D.boundary.next_ne_self pos k).symm]
  have sub : group⊆(F i).val := by
    rw [←same] at memk
    intro a hp
    simp only [group,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> first | exact memi.1 | exact memi.2 | exact memk.1 | exact memk.2
  have bad := Finset.card_le_card sub
  rw [card,(F i).card] at bad
  omega

end
end DiskCovering.N24.Lower.B14.M23Ear
