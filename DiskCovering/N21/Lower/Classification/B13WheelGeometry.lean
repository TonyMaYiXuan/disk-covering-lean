module

public import DiskCovering.N21.Lower.Classification.CompleteWheel
public import DiskCovering.N21.Lower.Classification.B13WheelEnvelope
public import DiskCovering.N21.Lower.Classification.ActualCapacity
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget

@[expose] public section

/-! Actual E resources for a full wheel of any cycle length.  Central
arcsine resources come from distinct original Voronoi faces at the one
original deep site.  The outer E estimate uses each same actual IIO witness
and the original owner's responsibility arc.  The N21 range is treated
directly; no 17 U² ≤ 1 theorem is applied. -/

namespace DiskCovering.N21.Lower.Classification.WheelGeometry
open Geometry.Basic (length length_le_of_sq_le sqNorm vsub)

open scoped BigOperators
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N21.Lower.Classification.Capacity
noncomputable section

/-- Both components of a unit first-quadrant vector have sum below 3/2.
This supplies the strict midpoint condition throughout N21's E domain. -/
theorem root_plus_half_lt {ℓ : ℝ} (hℓ : ℓ∈Set.Icc (0 : ℝ) 2) :
    lengthRoot ℓ+ℓ/2<3/2 := by
  have hroot := lengthRoot_sq hℓ
  have hr0 : 0≤lengthRoot ℓ := Real.sqrt_nonneg _
  have hs := sq_nonneg (lengthRoot ℓ-ℓ/2)
  by_contra h
  have hbad : 3/2≤lengthRoot ℓ+ℓ/2 := le_of_not_gt h
  nlinarith [sq_nonneg (lengthRoot ℓ+ℓ/2-3/2)]

/-- The midpoint derivation for the actual N21 radial range.  The common
witness is the same point in all three distances. -/
theorem segment_E {O w p q : Point} {r T : ℝ}
    (hr : 0<r) (hT : 5/2≤T) (hO : r*T≤length O)
    (hw : sqDist w O≤r^2) (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    viewShare p q≤lengthCapacity .E T (normalizedLength r p q) := by
  let ℓ := normalizedLength r p q
  have hℓ := normalizedLength_mem hr hp hq
  have hunit := root_plus_half_lt hℓ
  have hnearO : length (vsub O w)≤r := by
    apply length_le_of_sq_le hr.le
    calc
      sqNorm (vsub O w) = sqDist w O := by dsimp [sqNorm,vsub,sqDist]; ring
      _ ≤ r^2 := hw
  have hwfar := length_lower_of_near hO hnearO
  have hnear := midpoint_lens hr hp hq
  have hmid := length_lower_of_near hwfar hnear
  have hmid' : r*(T-1-lengthRoot ℓ)≤length (edgeMidpoint p q) := by
    change r*T-r-r*lengthRoot ℓ≤length (edgeMidpoint p q) at hmid
    nlinarith
  have hsmall : ℓ/2<T-1-lengthRoot ℓ := by linarith
  have hfar : edgeLength p q/2<r*(T-1-lengthRoot ℓ) := by
    have hh := mul_lt_mul_of_pos_left hsmall hr
    have he : r*(ℓ/2)=edgeLength p q/2 := by
      dsimp [ℓ,normalizedLength]
      field_simp [hr.ne']
    rwa [he] at hh
  have hang := angle_le_of_midpoint_lower hfar hmid'
  have hden : 0<T-1-lengthRoot ℓ :=
    (div_nonneg hℓ.1 (by norm_num)).trans_lt hsmall
  have hratio : (edgeLength p q/2)/(r*(T-1-lengthRoot ℓ)) =
      (ℓ/2)/(T-1-lengthRoot ℓ) := by
    dsimp [ℓ,normalizedLength]
    field_simp [hr.ne', hden.ne']
  rw [hratio] at hang
  calc
    viewShare p q≤(2*Real.arctan ((ℓ/2)/(T-1-lengthRoot ℓ)))/(2*Real.pi) :=
      div_le_div_of_nonneg_right hang (by positivity)
    _ = lengthCapacity .E T ℓ := by
      unfold lengthCapacity
      field_simp [Real.pi_ne_zero]

end
end DiskCovering.N21.Lower.Classification.WheelGeometry

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.CompleteWheel
open Geometry.Basic (length length_vsub_swap vsub)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N21.Lower.Classification.Capacity
noncomputable section

variable {R : ℝ} {D : StrictVoronoiCover R} {C : D.ActualAngularCycle}
    (W : C.CompleteWheel)

noncomputable def centralFace (i : Fin C.cycle.length) : IncidentFace D.center W.deep :=
  ⟨(C.support i).inside, by rw [W.inside_eq i]; simp⟩

/-- The two surviving cycle vertices uniquely identify each original
central face.  A reversal would put both directions of one edge in the
reduced III boundary, which the actual boundary theorem forbids. -/
theorem centralFace_injective : Function.Injective W.centralFace := by
  intro i j hij
  have heq : (C.support i).inside.val=(C.support j).inside.val :=
    congrArg (fun f : IncidentFace D.center W.deep => f.val.val) hij
  rw [W.inside_eq i, W.inside_eq j] at heq
  have hi : C.cycle.vertex i=C.cycle.vertex j ∨
      C.cycle.vertex i=C.cycle.vertex (finRotate C.cycle.length j) := by
    have hm : C.cycle.vertex i∈
        ({C.cycle.vertex j,C.cycle.vertex (finRotate C.cycle.length j),W.deep} : Finset _) := by
      rw [← heq]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton,
      (W.deep_off i).symm,or_false] using hm
  rcases hi with hi | hi
  · exact C.cycle.vertex_injective hi
  · have hn : C.cycle.vertex (finRotate C.cycle.length i)=C.cycle.vertex j ∨
        C.cycle.vertex (finRotate C.cycle.length i)=
          C.cycle.vertex (finRotate C.cycle.length j) := by
      have hm : C.cycle.vertex (finRotate C.cycle.length i)∈
          ({C.cycle.vertex j,C.cycle.vertex (finRotate C.cycle.length j),W.deep} : Finset _) := by
        rw [← heq]
        simp
      simpa only [Finset.mem_insert,Finset.mem_singleton,
        (W.deep_off (finRotate C.cycle.length i)).symm,or_false] using hm
    rcases hn with hn | hn
    · have hrev : (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i)).swap∈
          (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) := by
        simpa only [Prod.swap,hi,hn] using C.cycle.edge_mem j
      exact False.elim (((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).2 _ (C.cycle.edge_mem i)) hrev)
    · exact False.elim ((C.support i).edge_ne (hi.trans hn.symm))

theorem opposite_length (i : Fin C.cycle.length) :
    oppositeLength (W.centralFace i)=
      length (vsub (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i)))) := by
  have hm (h : Fin 2) : other (W.centralFace i) h=C.cycle.vertex i ∨
      other (W.centralFace i) h=C.cycle.vertex (finRotate C.cycle.length i) := by
    have hh := other_mem (W.centralFace i) h
    change other (W.centralFace i) h∈(C.support i).inside.val at hh
    rw [W.inside_eq i] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton,
      other_ne (W.centralFace i) h,or_false] using hh
  rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1
  · exact False.elim (other_distinct (W.centralFace i) (h0.trans h1.symm))
  · simp only [oppositeLength,h0,h1]
  · simp only [oppositeLength,h0,h1]
    exact length_vsub_swap _ _
  · exact False.elim (other_distinct (W.centralFace i) (h0.trans h1.symm))

noncomputable def phase (i : Fin C.cycle.length) : ℝ :=
  Real.arcsin (oppositeLength (W.centralFace i)/(2*U))/Real.pi

theorem phase_mem (hR : R≤(upperRadius : ℝ)) (i : Fin C.cycle.length) :
    W.phase i∈Set.Icc (0 : ℝ) (1/2) := by
  have hU : 0<U := by norm_num [U]
  have hrU : D.rho≤U := by rw [U_eq_upperRadius]; exact (D.rho_lt.trans_le hR).le
  have h := Geometry.UnitDiskVoronoi.VoronoiStarBudget.phase_mem D.normalizedCover hU hrU (W.centralFace i)
  simpa only [W.opposite_length i,phase] using h

/-- The resource is obtained by injecting the actual central faces into
all faces at the same deep site.  It needs no assumed order of that star. -/
theorem phase_sum (hR : R≤(upperRadius : ℝ)) : (∑ i, W.phase i)≤2 := by
  classical
  have hU : 0<U := by norm_num [U]
  have hrU : D.rho≤U := by rw [U_eq_upperRadius]; exact (D.rho_lt.trans_le hR).le
  let f : IncidentFace D.center W.deep → ℝ := fun g =>
    Real.arcsin (oppositeLength g/(2*U))/Real.pi
  let S : Finset (IncidentFace D.center W.deep) := Finset.univ.image W.centralFace
  have hsum : (∑ i, W.phase i)=∑ g∈S, f g := by
    dsimp [S]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [f,W.opposite_length,phase]
    · intro i _ j _ hij
      exact W.centralFace_injective hij
  calc
    (∑ i, W.phase i) = ∑ g∈S, f g := hsum
    _ ≤ ∑ g, f g := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun g _ _ => (Geometry.UnitDiskVoronoi.VoronoiStarBudget.phase_mem D.normalizedCover hU hrU g).1)
    _ ≤ 2 := Geometry.UnitDiskVoronoi.VoronoiStarBudget.phase_budget D.normalizedCover hU hrU W.deep

/-- The single actual IIO witness gives the E bound for its original owner
arc and the same edge length consumed by the central star. -/
theorem edge_E (hR : R≤(upperRadius : ℝ)) (i : Fin C.cycle.length) :
    viewShare (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≤
      Energy.SupportCapacity.E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) (W.phase i) := by
  have hU : 0<U := by norm_num [U]
  have hrU : D.rho≤U := by rw [U_eq_upperRadius]; exact (D.rho_lt.trans_le hR).le
  have hsq : D.rho^2≤U^2 := pow_le_pow_left₀ D.radius_nonneg hrU 2
  obtain ⟨hp,hq,hO⟩ := C.actual_support_three_rods i
  have h := DiskCovering.N21.Lower.Classification.WheelGeometry.segment_E hU (D.actual_ownerDistance_lower hR (C.support i).owner)
    (D.actual_owner_radial_lower hR (C.support i).owner)
    (hO.trans hsq) (hp.trans hsq) (hq.trans hsq)
  have hm := Energy.SupportCapacity.SupportCapacityGeometry.normalizedLength_mem hU (hp.trans hsq) (hq.trans hsq)
  rw [Energy.SupportCapacity.lengthCapacity_eq_chord .E _ hm] at h
  have he : Energy.SupportCapacity.SupportCapacityGeometry.normalizedLength U
      (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i)))/2 =
      length (vsub (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))))/(2*U) := by
    unfold Energy.SupportCapacity.SupportCapacityGeometry.normalizedLength Energy.SupportCapacity.SupportCapacityGeometry.edgeLength
    ring
  simpa only [he,phase,W.opposite_length i,Energy.SupportCapacity.E,Energy.SupportCapacity.chordCapacity,
    Energy.SupportCapacity.radialT,Energy.SupportCapacity.outerRadius,Energy.SupportCapacity.radialRoot,
    ownerDistance] using h

/-- The original angular winding resource is retained.  Negative edge
increments are bounded by their unoriented view; convexity is not assumed. -/
theorem actual_E_capacity (hR : R≤(upperRadius : ℝ)) :
    1≤∑ i, Energy.SupportCapacity.E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) (W.phase i) := by
  have hangle := C.origin_angular_lower_explicit hR
  have hview : (2*Real.pi)≤∑ i : Fin C.cycle.length,
      Geometry.Basic.VectorAngle.angle (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) := by
    apply hangle.trans
    apply Finset.sum_le_sum
    intro i _
    have hn := (Geometry.Basic.VectorAngle.angle_mem_Icc (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i)))).1
    unfold signedAngle
    split_ifs <;> linarith
  have hnorm : (1 : ℝ)≤∑ i : Fin C.cycle.length,
      viewShare (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) := by
    unfold viewShare
    rw [← Finset.sum_div]
    exact (le_div_iff₀ (by positivity : 0<2*Real.pi)).mpr (by simpa using hview)
  exact hnorm.trans (Finset.sum_le_sum (fun i _ => W.edge_E hR i))

include W in
/-- Full continuous wheel resource at price 1/8, valid for any cycle length.
It simultaneously spends the actual responsibility arcs and actual central
arcsine lengths, preserving their common edge labels. -/
theorem envelope_resource (hR : R≤(upperRadius : ℝ)) :
    1≤(∑ i, DiskCovering.N21.Lower.Classification.B13WheelEnvelope.envelope ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner))+
      2*DiskCovering.N21.Lower.Classification.B13WheelEnvelope.eta := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    DiskCovering.N21.Lower.Classification.B13WheelEnvelope.E_le_envelope (D.actual_arc_capacity_domain hR (C.support i).owner)
      (W.phase_mem hR i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hphase := mul_le_mul_of_nonneg_left (W.phase_sum hR)
    (by norm_num [DiskCovering.N21.Lower.Classification.B13WheelEnvelope.eta] : 0≤DiskCovering.N21.Lower.Classification.B13WheelEnvelope.eta)
  have hcapacity := W.actual_E_capacity hR
  linarith

end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.CompleteWheel
