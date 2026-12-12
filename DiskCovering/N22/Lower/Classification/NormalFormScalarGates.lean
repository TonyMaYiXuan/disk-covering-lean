module

public import DiskCovering.N22.Lower.Classification.OwnerSelection
public import DiskCovering.N22.Lower.Classification.BoundaryChordCapacity
public import DiskCovering.N22.Lower.Residual.ScalarLines

@[expose] public section

/-!
The remaining elementary ear/fan exclusions use existing proved full-domain
F lines.  The relatively loose rational lines already leave strict slack;
no additional floating point evaluation or Jensen premise is necessary.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N22.Lower.Residual
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem all_single_capacity (hcount : C.cycle.length=C.K) :
    1≤∑ j : Fin C.K,capacity .single (C.arcPartition.usedArc j) := by
  have h := C.actual_capacity
  simpa only [C.multiplicity_one_of_equal_count hcount,Residual.ScalarReduction.groupKind,ite_true] using h

theorem actual_single_line {p b : ℝ} (hline : CapacityLine .single p b) (j : Fin C.K) :
    capacity .single (C.arcPartition.usedArc j)+p*C.arcPartition.usedArc j≤b := by
  apply hline
  exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,D.arc_le_arcsin_U _,by simp⟩

theorem selected_single_budget (S : Finset (Fin C.K)) {c₀ c₁ p : ℝ}
    (h0 : ∀ j∈S,capacity .single (C.arcPartition.usedArc j)≤c₀)
    (h1 : ∀ j∈Finset.univ\S,
      capacity .single (C.arcPartition.usedArc j)+p*C.arcPartition.usedArc j≤c₁) :
    (∑ j : Fin C.K,capacity .single (C.arcPartition.usedArc j))≤
      (S.card:ℝ)*c₀+((C.K-S.card:ℕ):ℝ)*c₁-
        p*(∑ j∈Finset.univ\S,C.arcPartition.usedArc j) := by
  have hs := Finset.sum_le_sum h0
  have hc := Finset.sum_le_sum h1
  have hcard : (Finset.univ\S).card=C.K-S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hc
  simp only [Finset.sum_const,hcard,nsmul_eq_mul] at hc
  have ht := Finset.sum_sdiff_eq_sub
    (f:=fun j => capacity .single (C.arcPartition.usedArc j)) (Finset.subset_univ S)
  linarith

theorem d3_ear_all_unused_impossible (hB : D.B=14)
    (hk : C.cycle.length=7) (hK : C.K=7)
    (f : D.Face) (S : Finset (Fin D.B)) (hS : S.card=3)
    (hf : ∀ o∈S,D.boundary.owner o∈f.val)
    (hused : Disjoint S C.supportOwners) : False := by
  have hcard : (C.ownerSelection S).card=0 := by
    rw [C.ownerSelection_card S,Finset.disjoint_iff_inter_eq_empty.mp hused]
    simp
  have hempty : C.ownerSelection S=∅ := Finset.card_eq_zero.mp hcard
  have hcap := C.all_single_capacity (by omega)
  have harc := D.face_owner_arc_sum_le f S hf
  have hout := C.complement_support_arc_lower S
  rw [hempty] at hout
  simp only [Finset.card_empty,Finset.sdiff_empty] at hout
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => C.actual_single_line Residual.ScalarLines.top13_F j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  norm_num [hB,hK,hS,arcCap,chordArcCap] at hsum hout harc
  linarith

/-- A genuine five-owner fan with two supporting owners would force too
much responsibility onto the other five single supports. -/
theorem d3_three_gap_fan_impossible (hB : D.B=14)
    (hk : C.cycle.length=7) (hK : C.K=7)
    (i : Fin C.cycle.length) (S : Finset (Fin D.B)) (hS : S.card=5)
    (hused : (S∩C.supportOwners).card=2)
    (hfan : D.OwnerFanAt (C.cycle.vertex i) S) : False := by
  have hsel : (C.ownerSelection S).card=2 := by rw [C.ownerSelection_card S]; exact hused
  have hcap := C.all_single_capacity (by omega)
  have harc := D.owner_fan_arc_sum_le (C.vertex_length_pos i) hfan
  have hout := C.complement_support_arc_lower S
  have hbudget := C.selected_single_budget (C.ownerSelection S)
    (c₀:=1868873/10000000) (c₁:=444319/1000000) (p:=4)
    (by
      intro j _
      have h := C.actual_single_line Residual.ScalarLines.top15_F j
      have ha := C.arcPartition.used_nonneg j
      linarith)
    (fun j _ => C.actual_single_line Residual.ScalarLines.mark13_F j)
  norm_num [hB,hK,hS,hsel,arcCap,fanArcCap] at harc hout hbudget
  linarith

end StrictVoronoiCover.ActualAngularCycle

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem three_disjoint_four_owner_fans_impossible (hB : D.B=14)
    (x y z : Fin D.m) (hx : 0<length (D.center x))
    (hy : 0<length (D.center y)) (hz : 0<length (D.center z))
    (S T V : Finset (Fin D.B)) (hS : S.card=4) (hT : T.card=4) (hV : V.card=4)
    (hST : Disjoint S T) (hSV : Disjoint S V) (hTV : Disjoint T V)
    (hs : D.OwnerFanAt x S) (ht : D.OwnerFanAt y T) (hv : D.OwnerFanAt z V) : False := by
  have hUV : Disjoint (S∪T) V := Finset.disjoint_union_left.mpr ⟨hSV,hTV⟩
  have hcard : ((S∪T)∪V).card=12 := by
    rw [Finset.card_union_of_disjoint hUV,Finset.card_union_of_disjoint hST,hS,hT,hV]
  have hl := D.fan_selected_arc_lower ((S∪T)∪V)
  have hrest : D.B - ((S∪T)∪V).card = 2 := by omega
  rw [hrest,Finset.sum_union hUV,Finset.sum_union hST] at hl
  have hsa := D.owner_fan_arc_sum_le hx hs
  have hta := D.owner_fan_arc_sum_le hy ht
  have hva := D.owner_fan_arc_sum_le hz hv
  norm_num [arcCap,fanArcCap] at hl hsa hta hva
  linarith

end StrictVoronoiCover


end
end DiskCovering.N22.Lower.Classification
