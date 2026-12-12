module

public import DiskCovering.N23.Lower.Classification.EarBudget
public import DiskCovering.N23.Lower.Classification.FanZeros
public import DiskCovering.N23.Lower.Geometry.LongPatchRepeatedOwnerPrice

@[expose] public section

/-! Two actual zero fans cannot occur on the seven-vertex central rim.
The two oriented edges at each zero fan share one physical outer owner.
Its three original rods put all three shallow points in one open
half-plane, so their signed turns telescope before the NN bound is used.
The two pairs of rim edges are disjoint; the other three original rim
edges each have E capacity at most one sixth.  The resulting upper
bound 49/50 contradicts the actual central-rim turn of one.

No origin-star root degree, patch count, cap count, complete charge
premise, or independent phase resource is used.  The original signed
turns are retained, including possible negative individual turns.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def centralRimTurn (i : Fin D.centralBoundary.size) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (D.centralBoundary.vertex i))
    (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))

theorem centralRimTurn_sum : (∑ i, D.centralRimTurn i)=1 := D.central_turn_one

/-- One original rim edge at its own physical support arc. -/
theorem centralRimTurn_le_normal (i : Fin D.centralBoundary.size) :
    D.centralRimTurn i≤pricedEnvelope .E U 0 ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) := by
  have hv : D.centralRimTurn i≤
      viewShare (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :=
    (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  have he := EarStar.rim_E D i
  have hphase : EarStar.phaseOf (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))∈
        Set.Icc (0 : ℝ) (1/2) := DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem U_pos _ _
  have hmax := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (D.physical_arc (D.supportOwner i))
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) hphase
  simp only [zero_mul,sub_zero] at hmax
  exact hv.trans (he.trans hmax)

theorem centralRimTurn_le_sixth (i : Fin D.centralBoundary.size) :
    D.centralRimTurn i≤1/6 := by
  have hv : D.centralRimTurn i≤
      viewShare (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :=
    (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  have he := EarStar.rim_E D i
  have hphase : EarStar.phaseOf (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))∈
        Set.Icc (0 : ℝ) (1/2) := DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem U_pos _ _
  exact hv.trans (he.trans (DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.normal_le_sixth
    (D.physical_arc (D.supportOwner i)) hphase))

private theorem rim_owner_rod (i : Fin D.centralBoundary.size) {v : Fin D.m}
    (hv : v∈(D.centralBoundary.outsideFace i).val) :
    sqDist (D.center (D.boundary.owner (D.supportOwner i))) (D.center v)≤(2*U)^2 := by
  have ho : D.boundary.owner (D.supportOwner i)∈
      (D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp
  have hh := (D.face_edge_length (D.centralBoundary.outsideFace i) ho hv).trans
    (show 2*D.rho≤2*U by linarith [D.rho_lt])
  have hs := (sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le)).mpr hh
  have he := length_sq (vsub
    (D.center (D.boundary.owner (D.supportOwner i))) (D.center v))
  change length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
    (D.center v))^2=sqDist _ _ at he
  rwa [he] at hs

/-- The pair keeps one original support arc.  In particular this is
not a bound for the sum of two absolute views.  The shared-owner
half-plane is supplied internally by the three real radius-2U rods.
-/
theorem zero_fan_rim_pair_bound (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    D.centralRimTurn (previous D.centralBoundary i)+D.centralRimTurn i≤
      DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) := by
  have hs := (D.fan_zero_iff_support_repeat hq i).mp hi
  have hnext : finRotate D.centralBoundary.size (previous D.centralBoundary i)=i :=
    (finRotate D.centralBoundary.size).apply_symm_apply i
  have hp := D.rim_owner_rod (previous D.centralBoundary i)
    (v:=D.centralBoundary.vertex (previous D.centralBoundary i))
    (by rw [D.support_face_vertices];simp)
  rw [hs] at hp
  have hm := D.rim_owner_rod i (v:=D.centralBoundary.vertex i)
    (by rw [D.support_face_vertices];simp)
  have hn := D.rim_owner_rod i
    (v:=D.centralBoundary.vertex (finRotate D.centralBoundary.size i))
    (by rw [D.support_face_vertices];simp)
  have hpair := DiskCovering.N23.Lower.Geometry.NNGeometry.two_turn_bound U_pos
    (D.owner_radius_gt_three (D.supportOwner i)) hp hm hn
    (D.owner_radius_lower (D.supportOwner i))
  have hphase := DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem
    (mul_pos (by norm_num : (0 : ℝ) < 2) U_pos)
    (D.center (D.centralBoundary.vertex (previous D.centralBoundary i)))
    (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
  have hmax := DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.maximum
    (D.physical_arc (D.supportOwner i))
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) hphase
  simp only [mul_zero,zero_mul,sub_zero] at hmax
  have hh := hpair.trans hmax
  simpa only [centralRimTurn,hnext] using hh

def zeroFanRimPair (i : Fin D.centralBoundary.size) : Finset (Fin D.centralBoundary.size) :=
  {previous D.centralBoundary i,i}

theorem zeroFanRimPair_card (i : Fin D.centralBoundary.size) :
    (D.zeroFanRimPair i).card=2 := by
  exact Finset.card_pair (D.previous_ne_self i)

theorem zeroFanRimPair_sum (i : Fin D.centralBoundary.size) :
    (∑ k∈D.zeroFanRimPair i,D.centralRimTurn k)=
      D.centralRimTurn (previous D.centralBoundary i)+D.centralRimTurn i :=
  Finset.sum_pair (D.previous_ne_self i)

theorem zeroFanRimPair_sum_le (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    (∑ k∈D.zeroFanRimPair i,D.centralRimTurn k)≤6/25 := by
  rw [D.zeroFanRimPair_sum]
  exact (D.zero_fan_rim_pair_bound hq i hi).trans
    (DiskCovering.N23.Lower.Geometry.LongPatchRepeatedOwnerPrice.zero_repeated_bound
      (D.physical_arc (D.supportOwner i)))

/-- Distinct zero fans are nonadjacent. Thus their actual two-edge
sets have four distinct indices, including the two predecessor indices.
-/
theorem zeroFanRimPair_disjoint (hq : D.outsideCentral.card=0)
    {i j : Fin D.centralBoundary.size} (hne : i≠j)
    (hi : D.fanLength i=0) (hj : D.fanLength j=0) :
    Disjoint (D.zeroFanRimPair i) (D.zeroFanRimPair j) := by
  apply Finset.disjoint_left.mpr
  intro k hk hl
  simp only [zeroFanRimPair,Finset.mem_insert,Finset.mem_singleton] at hk hl
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · exact hne ((finRotate D.centralBoundary.size).symm.injective (hk.symm.trans hl))
  · have he : i=finRotate D.centralBoundary.size j := by
      have hh := congrArg (finRotate D.centralBoundary.size) (hk.symm.trans hl)
      simpa only [previous,Equiv.apply_symm_apply] using hh
    exact D.no_adjacent_zero_fans hq j hj (he ▸ hi)
  · have he : j=finRotate D.centralBoundary.size i := by
      have hh := congrArg (finRotate D.centralBoundary.size) (hl.symm.trans hk)
      simpa only [previous,Equiv.apply_symm_apply] using hh
    exact D.no_adjacent_zero_fans hq i hi (he ▸ hj)
  · exact hne (hk.symm.trans hl)

/-- The complete physical seven-rim budget is 2*(6/25)+3*(1/6).
The individual signed turns need not be nonnegative.
-/
theorem b15_two_zero_fans_impossible (hB : D.B=15)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=0) (hj : D.fanLength j=0) : False := by
  have hc := D.fifteen_owner_central_counts hB
  have hq : D.outsideCentral.card=0 := hc.2.2
  have hsize : D.centralBoundary.size=7 := D.centralBoundary_size.trans hc.1
  have hdis := D.zeroFanRimPair_disjoint hq hne hi hj
  let K := D.zeroFanRimPair i∪D.zeroFanRimPair j
  let R : Finset (Fin D.centralBoundary.size) := Finset.univ\K
  have hK : K.card=4 := by
    dsimp only [K]
    rw [Finset.card_union_of_disjoint hdis,
      D.zeroFanRimPair_card,D.zeroFanRimPair_card]
  have hR : R.card=3 := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin,hK]
    omega
  have hsumK : (∑ k∈K,D.centralRimTurn k)≤12/25 := by
    dsimp only [K]
    rw [Finset.sum_union hdis]
    have hl := D.zeroFanRimPair_sum_le hq i hi
    have hr := D.zeroFanRimPair_sum_le hq j hj
    linarith only [hl,hr]
  have hsumR : (∑ k∈R,D.centralRimTurn k)≤1/2 := by
    have hh := Finset.sum_le_sum (s:=R) (fun k _=>D.centralRimTurn_le_sixth k)
    norm_num only [Finset.sum_const,hR,nsmul_eq_mul,Nat.cast_ofNat] at hh
    exact hh
  have hsum : (∑ k∈R,D.centralRimTurn k)+(∑ k∈K,D.centralRimTurn k)=1 := by
    dsimp only [R]
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _),sub_add_cancel]
    exact D.centralRimTurn_sum
  linarith only [hsumK,hsumR,hsum]

theorem b15_zero_fan_count_le_one (hB : D.B=15) : D.zeroFans.card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  exact D.b15_two_zero_fans_impossible hB i j hne
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
