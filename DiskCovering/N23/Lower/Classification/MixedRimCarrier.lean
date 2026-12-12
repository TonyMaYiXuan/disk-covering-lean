module

public import DiskCovering.N23.Lower.Classification.EarBudget
public import DiskCovering.N23.Lower.Classification.FanZeros
public import DiskCovering.Geometry.Basic.CyclicCarrierWinding

@[expose] public section

/-! Actual mixed carriers of the original central rim. An edge
adjacent to a marked position uses its original supporting outer owner
and radius 2 U. Every other edge uses its original outside-face witness
and radius U. No smaller polygon, new face or independent center is
introduced. Both kinds contain the two endpoints of their original edge
and avoid the origin; the original signed rim turn is therefore carried
to this mixed list exactly.

For a marked genuine zero fan, its two neighboring carriers are the
same physical outer owner. Their intervening carrier turn is zero. The
construction accepts any set of marked positions; validity as zero fans
is needed only for this equality, not for the winding or rod transport.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def mixedCarrierMarked (Z : Finset (Fin D.centralBoundary.size)) :
    Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i=>i∈Z ∨ finRotate D.centralBoundary.size i∈Z)

def mixedCarrier (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) : Point :=
  if i∈D.mixedCarrierMarked Z then D.center (D.boundary.owner (D.supportOwner i))
  else D.witness (D.centralBoundary.outsideFace i)

def mixedCarrierFactor (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) : ℝ :=
  if i∈D.mixedCarrierMarked Z then 2 else 1

def mixedCarrierRadius (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) : ℝ := U*D.mixedCarrierFactor Z i

def mixedCarrierTurn (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (D.mixedCarrier Z i)
    (D.mixedCarrier Z (finRotate D.centralBoundary.size i))

theorem mem_mixedCarrierMarked (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) :
    i∈D.mixedCarrierMarked Z ↔ i∈Z ∨ finRotate D.centralBoundary.size i∈Z := by
  simp only [mixedCarrierMarked,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mixedCarrier_owner (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) (hi : i∈D.mixedCarrierMarked Z) :
    D.mixedCarrier Z i=D.center (D.boundary.owner (D.supportOwner i)) := by
  simp only [mixedCarrier,hi,ite_eq_left]

theorem mixedCarrier_witness (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) (hi : i∉D.mixedCarrierMarked Z) :
    D.mixedCarrier Z i=D.witness (D.centralBoundary.outsideFace i) := by
  simp only [mixedCarrier,hi,ite_false]

theorem mixedCarrier_factor_of_marked (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) (hi : i∈D.mixedCarrierMarked Z) :
    D.mixedCarrierFactor Z i=2 := by
  simp only [mixedCarrierFactor,hi,ite_eq_left]

theorem mixedCarrier_factor_of_unmarked (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) (hi : i∉D.mixedCarrierMarked Z) :
    D.mixedCarrierFactor Z i=1 := by
  simp only [mixedCarrierFactor,hi,ite_false]

theorem mixedCarrier_factor_cases (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) :
    D.mixedCarrierFactor Z i=1 ∨ D.mixedCarrierFactor Z i=2 := by
  unfold mixedCarrierFactor
  split_ifs <;> simp

theorem mixedCarrier_factor_bounds (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) :
    1≤D.mixedCarrierFactor Z i ∧ D.mixedCarrierFactor Z i≤2 := by
  rcases D.mixedCarrier_factor_cases Z i with h|h <;> rw [h] <;> norm_num

private theorem rim_owner_member (i : Fin D.centralBoundary.size) :
    D.boundary.owner (D.supportOwner i)∈(D.centralBoundary.outsideFace i).val := by
  rw [D.support_face_vertices]
  simp

private theorem rim_left_member (i : Fin D.centralBoundary.size) :
    D.centralBoundary.vertex i∈(D.centralBoundary.outsideFace i).val := by
  rw [D.support_face_vertices]
  simp

private theorem rim_right_member (i : Fin D.centralBoundary.size) :
    D.centralBoundary.vertex (finRotate D.centralBoundary.size i)∈
      (D.centralBoundary.outsideFace i).val := by
  rw [D.support_face_vertices]
  simp

private theorem rim_owner_rod_upper (i : Fin D.centralBoundary.size)
    {v : Fin D.m} (hv : v∈(D.centralBoundary.outsideFace i).val) :
    sqDist (D.center (D.boundary.owner (D.supportOwner i))) (D.center v)≤(2*U)^2 := by
  have hl := (D.face_edge_length (D.centralBoundary.outsideFace i)
    (D.rim_owner_member i) hv).trans (show 2*D.rho≤2*U by linarith [D.rho_lt])
  have hs := (sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le)).mpr hl
  have he := length_sq (vsub (D.center (D.boundary.owner (D.supportOwner i))) (D.center v))
  change length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
    (D.center v))^2=sqDist _ _ at he
  rwa [he] at hs

/-- The ordinary carrier is precisely the witness of the original
outside face. Its lower radial bound uses that face's owner rod.
-/
theorem rim_outside_witness_radius_lower (i : Fin D.centralBoundary.size) :
    U*(radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-1)≤
      length (D.witness (D.centralBoundary.outsideFace i)) := by
  let o := D.center (D.boundary.owner (D.supportOwner i))
  let w := D.witness (D.centralBoundary.outsideFace i)
  have hrod : sqDist o w≤U^2 := by
    simpa only [o,w,sqDist_swap] using
      D.witness_rod_upper (D.centralBoundary.outsideFace i) (D.rim_owner_member i)
  have hl := length_le_of_sq_le U_pos.le (show sqNorm (vsub o w) ≤ U^2 from hrod)
  have ht := length_vsub_triangle o w (0,0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  have ho := D.owner_radius_lower (D.supportOwner i)
  change U*radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))≤length o at ho
  change U*(radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-1)≤length w
  linarith only [hl,ht,ho]

theorem mixedCarrier_radial_lower (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) :
    U*(radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-(2-D.mixedCarrierFactor Z i))≤
      length (D.mixedCarrier Z i) := by
  by_cases hi : i∈D.mixedCarrierMarked Z
  · simpa only [mixedCarrier,mixedCarrierFactor,hi,ite_eq_left,sub_self,sub_zero]
      using D.owner_radius_lower (D.supportOwner i)
  · simpa only [mixedCarrier,mixedCarrierFactor,hi,ite_false,
      show (2 : ℝ)-1=1 by norm_num]
      using D.rim_outside_witness_radius_lower i

theorem mixedCarrier_radius_nonneg (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) : 0≤D.mixedCarrierRadius Z i := by
  exact mul_nonneg U_pos.le (by linarith [(D.mixedCarrier_factor_bounds Z i).1])

theorem mixedCarrier_radius_lt_norm (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) : D.mixedCarrierRadius Z i<length (D.mixedCarrier Z i) := by
  have hr := D.mixedCarrier_radial_lower Z i
  have ht := D.owner_radius_gt_three (D.supportOwner i)
  have hp := mul_pos U_pos
    (show 0<radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-2 by linarith only [ht])
  change U*D.mixedCarrierFactor Z i<length (D.mixedCarrier Z i)
  nlinarith only [hr,hp]

/-- Both original endpoints are contained in the same actual
carrier disk. No replacement of either rim endpoint is made.
-/
theorem mixedCarrier_rods (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) :
    sqDist (D.mixedCarrier Z i) (D.center (D.centralBoundary.vertex i))≤
        (D.mixedCarrierRadius Z i)^2 ∧
      sqDist (D.mixedCarrier Z i)
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))≤
          (D.mixedCarrierRadius Z i)^2 := by
  by_cases hi : i∈D.mixedCarrierMarked Z
  · have h₀ := D.rim_owner_rod_upper i (D.rim_left_member i)
    have h₁ := D.rim_owner_rod_upper i (D.rim_right_member i)
    simpa only [mixedCarrier,mixedCarrierRadius,mixedCarrierFactor,hi,ite_eq_left,mul_comm]
      using And.intro h₀ h₁
  · have h₀ := D.witness_rod_upper (D.centralBoundary.outsideFace i) (D.rim_left_member i)
    have h₁ := D.witness_rod_upper (D.centralBoundary.outsideFace i) (D.rim_right_member i)
    simpa only [mixedCarrier,mixedCarrierRadius,mixedCarrierFactor,hi,ite_false,mul_one]
      using And.intro h₀ h₁

theorem mixedCarrier_endpoint_dots (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) :
    0<dot (D.mixedCarrier Z i) (D.center (D.centralBoundary.vertex i)) ∧
      0<dot (D.mixedCarrier Z i)
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :=
  ⟨DiskCovering.Geometry.Basic.CyclicCarrierWinding.endpoint_dot_positive
    (D.mixedCarrier_radius_nonneg Z i) (D.mixedCarrier_radius_lt_norm Z i)
    (D.mixedCarrier_rods Z i).1,
    DiskCovering.Geometry.Basic.CyclicCarrierWinding.endpoint_dot_positive
      (D.mixedCarrier_radius_nonneg Z i) (D.mixedCarrier_radius_lt_norm Z i)
      (D.mixedCarrier_rods Z i).2⟩

/-- The original winding is transported on the unchanged central
rim index type. In particular the closing transition is included.
-/
theorem mixedCarrier_winding (Z : Finset (Fin D.centralBoundary.size)) :
    (∑ i,D.mixedCarrierTurn Z i)=1 := by
  exact (DiskCovering.Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks
    (finRotate D.centralBoundary.size)
    (fun i=>D.center (D.centralBoundary.vertex i)) (D.mixedCarrier Z)
    (D.mixedCarrierRadius Z) (D.mixedCarrier_radius_nonneg Z)
    (D.mixedCarrier_radius_lt_norm Z)
    (fun i=>(D.mixedCarrier_rods Z i).1)
    (fun i=>(D.mixedCarrier_rods Z i).2)).trans D.central_turn_one

theorem mixedCarrier_step_length (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) :
    length (vsub (D.mixedCarrier Z i)
      (D.mixedCarrier Z (finRotate D.centralBoundary.size i)))≤
        U*(D.mixedCarrierFactor Z i+
          D.mixedCarrierFactor Z (finRotate D.centralBoundary.size i)) := by
  have hh := DiskCovering.Geometry.Basic.CyclicCarrierWinding.step_length_le
    (finRotate D.centralBoundary.size)
    (fun i=>D.center (D.centralBoundary.vertex i)) (D.mixedCarrier Z)
    (D.mixedCarrierRadius Z) (D.mixedCarrier_radius_nonneg Z)
    (fun i=>(D.mixedCarrier_rods Z i).1)
    (fun i=>(D.mixedCarrier_rods Z i).2) i
  simpa only [mixedCarrierRadius,mul_add] using hh

theorem mixedCarrier_view_demand (Z : Finset (Fin D.centralBoundary.size)) :
    1≤∑ i,viewShare (D.mixedCarrier Z i)
      (D.mixedCarrier Z (finRotate D.centralBoundary.size i)) := by
  rw [←D.mixedCarrier_winding Z]
  apply Finset.sum_le_sum
  intro i _
  exact (le_abs_self (D.mixedCarrierTurn Z i)).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)

/-- The two marked edges at an actual zero fan retain precisely the
same physical supporter. This is the only step requiring a zero-fan
condition on the marked position.
-/
theorem mixedCarrier_same_at_zero (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size)) (i : Fin D.centralBoundary.size)
    (hi : i∈Z) (hzero : D.fanLength i=0) :
    D.mixedCarrier Z (previous D.centralBoundary i)=D.mixedCarrier Z i := by
  have hm : i∈D.mixedCarrierMarked Z :=
    (D.mem_mixedCarrierMarked Z i).mpr (Or.inl hi)
  have hp : previous D.centralBoundary i∈D.mixedCarrierMarked Z := by
    apply (D.mem_mixedCarrierMarked Z _).mpr
    exact Or.inr (by simpa only [next_previous] using hi)
  rw [D.mixedCarrier_owner Z _ hp,D.mixedCarrier_owner Z _ hm,
    (D.fan_zero_iff_support_repeat hq i).mp hzero]

theorem mixedCarrier_zero_transition (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size)) (i : Fin D.centralBoundary.size)
    (hi : i∈Z) (hzero : D.fanLength i=0) :
    D.mixedCarrierTurn Z (previous D.centralBoundary i)=0 := by
  have hsame := D.mixedCarrier_same_at_zero hq Z i hi hzero
  have hpos : 0<sqNorm (D.mixedCarrier Z i) :=
    DiskCovering.Geometry.Basic.SignedAngle.norm_pos_of_dot_pos (D.mixedCarrier_endpoint_dots Z i).1
  simpa only [mixedCarrierTurn,next_previous,hsame] using
    DiskCovering.Geometry.Basic.CyclicCarrierWinding.repeated_step_turn_zero hpos

/-- Marking a vertex marks exactly its incoming and outgoing original
rim edges. This identity does not reorder or contract the rim.
-/
theorem mixedCarrierMarked_eq (Z : Finset (Fin D.centralBoundary.size)) :
    D.mixedCarrierMarked Z=Z∪Z.image (previous D.centralBoundary) := by
  ext i
  rw [D.mem_mixedCarrierMarked,Finset.mem_union]
  constructor
  · rintro (hi|hi)
    · exact Or.inl hi
    · refine Or.inr (Finset.mem_image.mpr ⟨finRotate D.centralBoundary.size i,hi,?_⟩)
      exact (finRotate D.centralBoundary.size).symm_apply_apply i
  · rintro (hi|hi)
    · exact Or.inl hi
    · obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
      right
      simpa only [←hji,next_previous] using hj

theorem mixedCarrierMarked_card (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) :
    (D.mixedCarrierMarked Z).card=2*Z.card := by
  have hdis : Disjoint Z (Z.image (previous D.centralBoundary)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hp
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hp
    have hnext : finRotate D.centralBoundary.size i=j := by
      rw [←hji,next_previous]
    exact D.no_adjacent_zero_fans hq i (hZ i hi) (by rw [hnext];exact hZ j hj)
  rw [D.mixedCarrierMarked_eq Z,Finset.card_union_of_disjoint hdis]
  have hi : Function.Injective (previous D.centralBoundary) := by
    intro i j hij
    simpa only [next_previous] using congrArg (finRotate D.centralBoundary.size) hij
  rw [Finset.card_image_of_injective _ hi]
  omega

/-- In the original eight-rim domain two genuine marked zero fans
leave precisely four ordinary witness carriers. The eight indices and
the two zero transitions remain present in the winding theorem.
-/
theorem mixedCarrier_unmarked_card_two (hq : D.outsideCentral.card=0)
    (hs : D.centralShell.card=8) (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) (hcard : Z.card=2) :
    ((Finset.univ : Finset (Fin D.centralBoundary.size))\D.mixedCarrierMarked Z).card=4 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,D.mixedCarrierMarked_card hq Z hZ,hcard,
    D.centralBoundary_size,hs]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
