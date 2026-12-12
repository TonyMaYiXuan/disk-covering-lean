module

public import DiskCovering.N22.Lower.Classification.FullWheelChord
public import DiskCovering.N22.Lower.Classification.ActualEdgeAngles
public import DiskCovering.N22.Lower.Residual.Compact.Certificates.FullWheelChordRectangles

@[expose] public section

/-! D1 complete eight-wheel exclusion.  The finite rational checker is
bound to each actual edge, its actual outside Voronoi witness, and its
physical owner arc.  The K=7 branch retains the same repeated owner in
both of its edge inequalities; its G resource is the actual owner cone.
The only wheel hypothesis is presence of the corresponding actual faces. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length vsmul)

open DiskCovering.N22.Lower.Residual Residual.Compact.ChordRectangleCertificate
open Residual.Compact.Certificates.FullWheelChordRectangles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem chord_support_of_check (p : Parameters) (tree : Tree)
    (hcheck : check p tree=true) (i : Fin C.cycle.length) :
    (p.edgeWeight:ℝ)*C.edgeAngularCapacity i+
      (p.ownerWeight:ℝ)*capacity .repeated ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)+
      (p.arcPrice:ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner-
        (p.chordPrice:ℝ)*C.edgeChordTurn i≤(p.intercept:ℝ) := by
  have hu : 0<U := by norm_num [U]
  have hi : 0<1/U := by positivity
  have rods := C.outside_witness_rods i
  have hnorm {p : Point} (hp : sqDist p (C.outsideWitness i)≤U^2) :
      sqDist (vsmul (1/U) p) (vsmul (1/U) (C.outsideWitness i))≤1 := by
    rw [DiskCovering.Geometry.CentralPatch.DiskRayCone.sqDist_smul]
    calc
      _ ≤ (1/U)^2*U^2 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = 1 := by field_simp [hu.ne']
  have hw : ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1≤
      length (vsmul (1/U) (C.outsideWitness i)) := by
    rw [DiskCovering.Geometry.Wheel.RelativeLiftAngle.length_smul hi.le]
    have h := mul_le_mul_of_nonneg_left (C.outside_witness_length_lower i) hi.le
    have he : (1/U)*(U*(ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1))=
        ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1 := by field_simp [hu.ne']
    rwa [he] at h
  have h := Residual.Compact.ChordRectangleCertificate.check_sound p tree hcheck
    (D.physical_capacity_domain (C.support i).owner)
    (hnorm rods.1) (hnorm rods.2.1) hw
  rw [DiskCovering.Geometry.Wheel.RelativeLiftAngle.angle_smul hi hi (C.edge_endpoint_lengths_positive i).1
    (C.edge_endpoint_lengths_positive i).2,
    DiskCovering.N22.Lower.Geometry.ChordAngleCone.normalized_turn U hu] at h
  exact h

theorem eight_chord_support (i : Fin C.cycle.length) :
    C.edgeAngularCapacity i+(77/50:ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner-
      (1/5:ℝ)*C.edgeChordTurn i≤1889/10000 := by
  have h := C.chord_support_of_check eightParameters eightTree eight_check i
  norm_num [eightParameters] at h
  exact sub_le_iff_le_add.mpr h

theorem seven_single_chord_support (i : Fin C.cycle.length) :
    C.edgeAngularCapacity i+(3/2:ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner-
      (7/50:ℝ)*C.edgeChordTurn i≤101/500 := by
  have h := C.chord_support_of_check sevenSingleParameters sevenSingleTree sevenSingle_check i
  norm_num [sevenSingleParameters] at h
  exact sub_le_iff_le_add.mpr h

theorem seven_repeat_chord_support (i : Fin C.cycle.length) :
    (3/5:ℝ)*C.edgeAngularCapacity i+
      (7/10:ℝ)*capacity .repeated ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)+
      (3/2:ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner-
        (7/25:ℝ)*C.edgeChordTurn i≤53/200 := by
  have h := C.chord_support_of_check sevenRepeatParameters sevenRepeatTree sevenRepeat_check i
  norm_num [sevenRepeatParameters] at h
  exact sub_le_iff_le_add.mpr h

theorem eight_owner_chord_support (hcount : C.cycle.length=C.K) (j : Fin C.K) :
    C.ownerEdgeCapacity j+(77/50:ℝ)*C.arcPartition.usedArc j-
      (1/5:ℝ)*C.ownerChordTurn j≤1889/10000 := by
  have h := C.eight_chord_support (C.representativeEdge j)
  rw [C.representativeEdge_owner] at h
  simpa only [C.ownerEdgeCapacity_single (C.multiplicity_one_of_equal_count hcount j),
    C.ownerChordTurn_single (C.multiplicity_one_of_equal_count hcount j),
    C.arcPartition_used] using h

theorem seven_single_owner_chord_support {j : Fin C.K} (hj : C.multiplicity j=1) :
    C.ownerEdgeCapacity j+(3/2:ℝ)*C.arcPartition.usedArc j-
      (7/50:ℝ)*C.ownerChordTurn j≤101/500 := by
  have h := C.seven_single_chord_support (C.representativeEdge j)
  rw [C.representativeEdge_owner] at h
  simpa only [C.ownerEdgeCapacity_single hj,C.ownerChordTurn_single hj,
    C.arcPartition_used] using h

/-- Summation occurs inside the actual two-element fiber.  In particular
the two arc terms are equal because the physical owner is the same. -/
theorem seven_double_owner_chord_support {j : Fin C.K} (hj : C.multiplicity j=2) :
    (3/10:ℝ)*C.ownerEdgeCapacity j+
      (7/10:ℝ)*capacity .repeated (C.arcPartition.usedArc j)+
      (3/2:ℝ)*C.arcPartition.usedArc j-
        (7/50:ℝ)*C.ownerChordTurn j≤53/200 := by
  have hsum := Finset.sum_le_sum (s := C.supportFiber j) (fun i hi => by
    have h := C.seven_repeat_chord_support i
    rw [(C.mem_supportFiber i j).mp hi] at h
    exact h)
  have hcard : (C.supportFiber j).card=2 := hj
  have heq : (∑ i ∈ C.supportFiber j,
      ((3/5:ℝ)*C.edgeAngularCapacity i+
        (7/10:ℝ)*capacity .repeated ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))+
        (3/2:ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)-(7/25:ℝ)*C.edgeChordTurn i))=
      (3/5:ℝ)*C.ownerEdgeCapacity j+
        2*((7/10:ℝ)*capacity .repeated (C.arcPartition.usedArc j))+
        2*((3/2:ℝ)*C.arcPartition.usedArc j)-(7/25:ℝ)*C.ownerChordTurn j := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,hcard,nsmul_eq_mul,ownerEdgeCapacity,ownerChordTurn,
      arcPartition_used]
    norm_num
    ring
  rw [heq] at hsum
  simp only [Finset.sum_const,hcard,nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

theorem d1_eight_owner_full_wheel_impossible (hB : D.B=13) (hk : C.cycle.length=8)
    (hK : C.K=8) (hWheel : C.FullWheel) : False := by
  have hcount : C.cycle.length=C.K := hk.trans hK.symm
  have hsum := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin C.K))) =>
    C.eight_owner_chord_support hcount j)
  have heq : (∑ j : Fin C.K,
      (C.ownerEdgeCapacity j+(77/50:ℝ)*C.arcPartition.usedArc j-
        (1/5:ℝ)*C.ownerChordTurn j))=
      (∑ j : Fin C.K,C.ownerEdgeCapacity j)+
      (77/50:ℝ)*(∑ j : Fin C.K,C.arcPartition.usedArc j)-
      (1/5:ℝ)*(∑ j : Fin C.K,C.ownerChordTurn j) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  rw [heq] at hsum
  have hrhs : (∑ _j : Fin C.K,(1889/10000:ℝ))=8*(1889/10000:ℝ) := by simp [hK]
  rw [hrhs] at hsum
  have hangle := C.one_le_sum_ownerEdgeCapacity
  have harc := C.actual_used_arc_lower
  have hUnused : D.B - C.K = 13 - 8 := by omega
  rw [hUnused] at harc
  change 1-((13-8:ℕ):ℝ)*arcCap≤∑ j : Fin C.K,C.arcPartition.usedArc j at harc
  norm_num [arcCap] at harc
  have hchord : (∑ j : Fin C.K,C.ownerChordTurn j)≤2 := by
    rw [C.ownerChordTurn_sum]
    exact C.d1_full_wheel_chord_budget hB hk hWheel
  linarith

theorem d1_seven_owner_full_wheel_impossible (hB : D.B=13) (hk : C.cycle.length=8)
    (hK : C.K=7) (hWheel : C.FullWheel) : False := by
  classical
  obtain ⟨j,hj,hsingle⟩ := C.unique_double_of_one_extra (by omega)
  let W : Fin C.K → ℝ := fun k => if k=j then
    (3/10:ℝ)*C.ownerEdgeCapacity k+(7/10:ℝ)*capacity .repeated (C.arcPartition.usedArc k)
    else C.ownerEdgeCapacity k
  have hline (k : Fin C.K) :
      W k+(3/2:ℝ)*C.arcPartition.usedArc k-(7/50:ℝ)*C.ownerChordTurn k≤
        if k=j then (53/200:ℝ) else 101/500 := by
    by_cases hk : k=j
    · subst k
      simpa only [W,eq_self,ite_true] using C.seven_double_owner_chord_support hj
    · simpa only [W,ite_eq_right hk] using C.seven_single_owner_chord_support (hsingle k hk)
  have hsum := Finset.sum_le_sum (fun k (_ : k∈(Finset.univ : Finset (Fin C.K))) => hline k)
  have heq : (∑ k : Fin C.K,(W k+(3/2:ℝ)*C.arcPartition.usedArc k-
      (7/50:ℝ)*C.ownerChordTurn k))=
      (∑ k : Fin C.K,W k)+(3/2:ℝ)*(∑ k : Fin C.K,C.arcPartition.usedArc k)-
        (7/50:ℝ)*(∑ k : Fin C.K,C.ownerChordTurn k) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  rw [heq] at hsum
  have hrhs : (∑ k : Fin C.K,if k=j then (53/200:ℝ) else 101/500)=
      6*(101/500:ℝ)+53/200 := by
    have hterm (k : Fin C.K) : (if k=j then (53/200:ℝ) else 101/500)=
        (101/500:ℝ)+(if k=j then (63/1000:ℝ) else 0) := by
      by_cases hk : k=j <;> norm_num [hk]
    simp only [hterm,Finset.sum_add_distrib]
    simp [hK]
    norm_num
  rw [hrhs] at hsum
  have hangle : 1≤∑ k : Fin C.K,W k := C.one_le_sum_weightedOwnerCapacity j hsingle
  have harc := C.actual_used_arc_lower
  have hUnused : D.B - C.K = 13 - 7 := by omega
  rw [hUnused] at harc
  change 1-((13-7:ℕ):ℝ)*arcCap≤∑ k : Fin C.K,C.arcPartition.usedArc k at harc
  norm_num [arcCap] at harc
  have hchord : (∑ k : Fin C.K,C.ownerChordTurn k)≤2 := by
    rw [C.ownerChordTurn_sum]
    exact C.d1_full_wheel_chord_budget hB hk hWheel
  linarith

/-- Neither physical owner count of D1 admits a complete eight-wheel.
There is no assumed angular optimization bound in this interface. -/
theorem d1_full_wheel_impossible (hB : D.B=13) (hk : C.cycle.length=8)
    (hWheel : C.FullWheel) : False := by
  have hc := C.actual_scalar_census
  unfold Residual.CountClassification.Survives at hc
  have hKr : 7≤C.K ∧ C.K≤8 := by omega
  have hcases : C.K=7 ∨ C.K=8 := by omega
  rcases hcases with hK | hK
  · exact C.d1_seven_owner_full_wheel_impossible hB hk hK hWheel
  · exact C.d1_eight_owner_full_wheel_impossible hB hk hK hWheel

end StrictVoronoiCover.ActualAngularCycle


end
end DiskCovering.N22.Lower.Classification
