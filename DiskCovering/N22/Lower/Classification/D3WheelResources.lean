module

public import DiskCovering.N22.Lower.Classification.FullWheelExclusion
public import DiskCovering.N22.Lower.Classification.OwnerSelection
public import DiskCovering.N22.Lower.Classification.BoundaryChordCapacity
public import DiskCovering.N22.Lower.Residual.Compact.Certificates.D3WheelChordRectangles

@[expose] public section

/-! Complete seven-wheel outer-ear resources at the exact fixed upper
radius.  Each line is an actual chord inequality accepted over its whole
arc/chord domain. The selected owner sets retain their original arcs.
The concluding interfaces use actual faces and actual common-vertex fans. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N22.Lower.Residual Residual.Compact.ChordRectangleCertificate
open Residual.Compact.Certificates.D3WheelChordRectangles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def ownerWheelDeficit (j : Fin C.K) : ℝ :=
  C.ownerEdgeCapacity j-(1/8:ℝ)*C.ownerChordTurn j

theorem owner_wheel_line_of_check (hcount : C.cycle.length=C.K)
    (price cap : ℚ) (tree : Tree)
    (hc : check ⟨1,0,price,1/8,cap⟩ tree=true) (j : Fin C.K) :
    C.ownerWheelDeficit j+(price:ℝ)*C.arcPartition.usedArc j≤(cap:ℝ) := by
  have hj := C.multiplicity_one_of_equal_count hcount j
  have h := C.chord_support_of_check ⟨1,0,price,1/8,cap⟩ tree hc (C.representativeEdge j)
  rw [C.representativeEdge_owner] at h
  norm_num at h
  dsimp [ownerWheelDeficit]
  rw [C.ownerEdgeCapacity_single hj,C.ownerChordTurn_single hj,C.arcPartition_used]
  linarith

theorem wheel_unpriced_line (hcount : C.cycle.length=C.K) (j : Fin C.K) :
    C.ownerWheelDeficit j≤269/2000 := by
  have h := C.owner_wheel_line_of_check hcount 0 (269/2000) unpricedTree unpriced_check j
  simpa using h

theorem wheel_single_ear_line (hcount : C.cycle.length=C.K) (j : Fin C.K) :
    C.ownerWheelDeficit j+(5/4:ℝ)*C.arcPartition.usedArc j≤1879/10000 := by
  have h := C.owner_wheel_line_of_check hcount _ _ singleEarTree singleEar_check j
  norm_num at h
  exact h

theorem wheel_double_ear_line (hcount : C.cycle.length=C.K) (j : Fin C.K) :
    C.ownerWheelDeficit j+(11/4:ℝ)*C.arcPartition.usedArc j≤757/2500 := by
  have h := C.owner_wheel_line_of_check hcount _ _ doubleEarTree doubleEar_check j
  norm_num at h
  exact h

theorem wheel_far_ear_line (hcount : C.cycle.length=C.K) (j : Fin C.K) :
    C.ownerWheelDeficit j+(3/5:ℝ)*C.arcPartition.usedArc j≤299/2000 := by
  have h := C.owner_wheel_line_of_check hcount _ _ farEarTree farEar_check j
  norm_num at h
  exact h

theorem wheel_far_fan_line (hcount : C.cycle.length=C.K) (j : Fin C.K) :
    C.ownerWheelDeficit j+(4/5:ℝ)*C.arcPartition.usedArc j≤1591/10000 := by
  have h := C.owner_wheel_line_of_check hcount _ _ farFanTree farFan_check j
  norm_num at h
  exact h

theorem wheel_far_other_line (hcount : C.cycle.length=C.K) (j : Fin C.K) :
    C.ownerWheelDeficit j+(15/8:ℝ)*C.arcPartition.usedArc j≤1171/5000 := by
  have h := C.owner_wheel_line_of_check hcount _ _ farOtherTree farOther_check j
  norm_num at h
  exact h

theorem d3_wheel_deficit_lower (hB : D.B=14) (hk : C.cycle.length=7)
    (hWheel : C.FullWheel) : (3/4:ℝ)≤∑ j : Fin C.K,C.ownerWheelDeficit j := by
  have hangle := C.one_le_sum_ownerEdgeCapacity
  have hchord : (∑ j : Fin C.K,C.ownerChordTurn j)≤2 := by
    rw [C.ownerChordTurn_sum]
    exact C.d3_full_wheel_chord_budget hB hk hWheel
  simp only [ownerWheelDeficit,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith

theorem d3_seven_owner_count (hB : D.B=14) (hk : C.cycle.length=7) : C.K=7 := by
  have h := C.actual_scalar_census
  unfold Residual.CountClassification.Survives at h
  omega

theorem wheel_two_class_budget (T : Finset (Fin C.K)) {c₀ c₁ p : ℝ}
    (h0 : ∀ j∈T,C.ownerWheelDeficit j≤c₀)
    (h1 : ∀ j∈Finset.univ\T,C.ownerWheelDeficit j+p*C.arcPartition.usedArc j≤c₁) :
    (∑ j : Fin C.K,C.ownerWheelDeficit j)≤
      (T.card:ℝ)*c₀+((C.K-T.card:ℕ):ℝ)*c₁-
        p*(∑ j∈Finset.univ\T,C.arcPartition.usedArc j) := by
  have hinside := Finset.sum_le_sum h0
  have houtside := Finset.sum_le_sum h1
  have hcard : (Finset.univ\T).card=C.K-T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  simp only [Finset.sum_const,nsmul_eq_mul] at hinside
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at houtside
  simp only [Finset.sum_const,hcard,nsmul_eq_mul] at houtside
  have hsum := Finset.sum_sdiff_eq_sub (f := C.ownerWheelDeficit) (Finset.subset_univ T)
  linarith

/-- A three-owner physical ear cannot contain fewer than two support
owners once the actual central seven-wheel is present. -/
theorem d3_wheel_sparse_ear_resource_impossible (hB : D.B=14) (hk : C.cycle.length=7)
    (hWheel : C.FullWheel) (S : Finset (Fin D.B)) (hS : S.card=3)
    (hused : (S∩C.supportOwners).card≤1)
    (harc : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(chordArcCap:ℝ)) : False := by
  have hK := C.d3_seven_owner_count hB hk
  have hcount : C.cycle.length=C.K := by omega
  have hsel : (C.ownerSelection S).card≤1 := by rw [C.ownerSelection_card S]; exact hused
  have hbudget := C.wheel_two_class_budget (C.ownerSelection S)
    (fun j _ => C.wheel_unpriced_line hcount j)
    (fun j _ => C.wheel_single_ear_line hcount j)
  have hlow := C.d3_wheel_deficit_lower hB hk hWheel
  have hout := C.complement_support_arc_lower S
  have hcases : (C.ownerSelection S).card=0 ∨ (C.ownerSelection S).card=1 := by omega
  rcases hcases with ht | ht
  · norm_num [hB,hK,hS,ht,arcCap,chordArcCap] at hbudget hout harc
    linarith
  · norm_num [hB,hK,hS,ht,arcCap,chordArcCap] at hbudget hout harc
    linarith

theorem d3_wheel_sparse_ear_impossible (hB : D.B=14) (hk : C.cycle.length=7)
    (hWheel : C.FullWheel) (f : D.Face) (S : Finset (Fin D.B)) (hS : S.card=3)
    (hf : ∀ o∈S,D.boundary.owner o∈f.val)
    (hused : (S∩C.supportOwners).card≤1) : False :=
  C.d3_wheel_sparse_ear_resource_impossible hB hk hWheel S hS hused
    (D.face_owner_arc_sum_le f S hf)

theorem d3_wheel_ear_has_two_supports (hB : D.B=14) (hk : C.cycle.length=7)
    (hWheel : C.FullWheel) (f : D.Face) (S : Finset (Fin D.B)) (hS : S.card=3)
    (hf : ∀ o∈S,D.boundary.owner o∈f.val) : 2≤(S∩C.supportOwners).card := by
  by_contra hnot
  exact C.d3_wheel_sparse_ear_impossible hB hk hWheel f S hS hf (by omega)

theorem d3_wheel_double_ear_resource_impossible (hB : D.B=14) (hk : C.cycle.length=7)
    (hWheel : C.FullWheel) (S : Finset (Fin D.B)) (hS : S.card=5)
    (hused : (S∩C.supportOwners).card=3)
    (harc : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(fanArcCap:ℝ)) : False := by
  have hK := C.d3_seven_owner_count hB hk
  have hcount : C.cycle.length=C.K := by omega
  have hsel : (C.ownerSelection S).card=3 := by rw [C.ownerSelection_card S]; exact hused
  have hbudget := C.wheel_two_class_budget (C.ownerSelection S)
    (fun j _ => C.wheel_unpriced_line hcount j)
    (fun j _ => C.wheel_double_ear_line hcount j)
  have hlow := C.d3_wheel_deficit_lower hB hk hWheel
  have hout := C.complement_support_arc_lower S
  norm_num [hB,hK,hS,hsel,arcCap,fanArcCap] at hbudget hout harc
  linarith

/-- The two actual outer ears sharing an owner have a common physical
five-owner fan. This interface keeps that common owner and every true face. -/
theorem d3_wheel_double_ear_impossible (hB : D.B=14) (hk : C.cycle.length=7)
    (hWheel : C.FullWheel) (o : Fin D.B) (S : Finset (Fin D.B)) (hS : S.card=5)
    (hused : (S∩C.supportOwners).card=3)
    (hfan : D.OwnerFanAt (D.boundary.owner o) S) : False := by
  have hx : 0<length (D.center (D.boundary.owner o)) :=
    (by norm_num [U] : (0:ℝ)<2*U).trans (D.owner_length_gt_two_U o)
  exact C.d3_wheel_double_ear_resource_impossible hB hk hWheel S hS hused
    (D.owner_fan_arc_sum_le hx hfan)

theorem wheel_three_class_budget (T₀ T₁ : Finset (Fin C.K)) (hdis : Disjoint T₀ T₁)
    {c₀ c₁ c₂ p₀ p₁ p₂ : ℝ}
    (h0 : ∀ j∈T₀,C.ownerWheelDeficit j+p₀*C.arcPartition.usedArc j≤c₀)
    (h1 : ∀ j∈T₁,C.ownerWheelDeficit j+p₁*C.arcPartition.usedArc j≤c₁)
    (h2 : ∀ j∈Finset.univ\(T₀∪T₁),C.ownerWheelDeficit j+p₂*C.arcPartition.usedArc j≤c₂) :
    (∑ j : Fin C.K,C.ownerWheelDeficit j)+
      p₀*(∑ j∈T₀,C.arcPartition.usedArc j)+p₁*(∑ j∈T₁,C.arcPartition.usedArc j)+
      p₂*(∑ j∈Finset.univ\(T₀∪T₁),C.arcPartition.usedArc j)≤
      (T₀.card:ℝ)*c₀+(T₁.card:ℝ)*c₁+((C.K-T₀.card-T₁.card:ℕ):ℝ)*c₂ := by
  have hh0 := Finset.sum_le_sum h0
  have hh1 := Finset.sum_le_sum h1
  have hh2 := Finset.sum_le_sum h2
  have hcard : (Finset.univ\(T₀∪T₁)).card=C.K-T₀.card-T₁.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint hdis]
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh0 hh1 hh2
  simp only [Finset.sum_const,nsmul_eq_mul,hcard] at hh0 hh1 hh2
  have hsum := Finset.sum_sdiff_eq_sub (f := C.ownerWheelDeficit)
    (Finset.subset_univ (T₀∪T₁))
  rw [Finset.sum_union hdis] at hsum
  linarith

theorem d3_wheel_ear_far_fan_resources_impossible (hB : D.B=14) (hk : C.cycle.length=7)
    (hWheel : C.FullWheel) (S T : Finset (Fin D.B))
    (hS : S.card=3) (hT : T.card=4) (hdis : Disjoint S T)
    (hsused : (S∩C.supportOwners).card=2) (htused : (T∩C.supportOwners).card=2)
    (hsarc : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(chordArcCap:ℝ))
    (htarc : (∑ o∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(fanArcCap:ℝ)) : False := by
  have hK := C.d3_seven_owner_count hB hk
  have hcount : C.cycle.length=C.K := by omega
  have hSc : (C.ownerSelection S).card=2 := by rw [C.ownerSelection_card S]; exact hsused
  have hTc : (C.ownerSelection T).card=2 := by rw [C.ownerSelection_card T]; exact htused
  have hselDis := C.ownerSelection_disjoint hdis
  have hbudget := C.wheel_three_class_budget (C.ownerSelection S) (C.ownerSelection T) hselDis
    (fun j _ => C.wheel_far_ear_line hcount j)
    (fun j _ => C.wheel_far_fan_line hcount j)
    (fun j _ => C.wheel_far_other_line hcount j)
  have hlow := C.d3_wheel_deficit_lower hB hk hWheel
  have hSr := C.selected_omitted_arc_bound S
  have hTr := C.selected_omitted_arc_bound T
  have hSsum := C.selected_arc_decomposition S
  have hTsum := C.selected_arc_decomposition T
  have hUcard : (S∪T).card=7 := by rw [Finset.card_union_of_disjoint hdis,hS,hT]
  have hselcard : (C.ownerSelection (S∪T)).card=4 := by
    rw [C.ownerSelection_union,Finset.card_union_of_disjoint hselDis,hSc,hTc]
  norm_num [hB,hK,hSc,hTc,hS,hT,arcCap] at hbudget hSr hTr
  have hout' := C.complement_support_arc_lower (S∪T)
  have hmissing : D.B-(7+C.K-4)=4 := by omega
  rw [hUcard,hselcard,hmissing,Finset.sum_union hdis,C.ownerSelection_union] at hout'
  norm_num [arcCap] at hout'
  norm_num [chordArcCap,fanArcCap] at hsarc htarc
  linarith

/-- A genuine outer owner face and a disjoint genuine gap-two fan cannot
coexist with the full seven-wheel. Their support pairs are not relabeled. -/
theorem d3_wheel_ear_far_fan_impossible (hB : D.B=14) (hk : C.cycle.length=7)
    (hWheel : C.FullWheel) (f : D.Face) (i : Fin C.cycle.length)
    (S T : Finset (Fin D.B)) (hS : S.card=3) (hT : T.card=4)
    (hdis : Disjoint S T) (hsface : ∀ o∈S,D.boundary.owner o∈f.val)
    (htfan : D.OwnerFanAt (C.cycle.vertex i) T)
    (hsused : (S∩C.supportOwners).card=2) (htused : (T∩C.supportOwners).card=2) : False :=
  C.d3_wheel_ear_far_fan_resources_impossible hB hk hWheel S T hS hT hdis hsused htused
    (D.face_owner_arc_sum_le f S hsface)
    (D.owner_fan_arc_sum_le (C.vertex_length_pos i) htfan)

end StrictVoronoiCover.ActualAngularCycle


end
end DiskCovering.N22.Lower.Classification
