module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusWord
public import DiskCovering.N21.Lower.Classification.MixedArcWeights

@[expose] public section

/-!
Integral original-owner weights on the complete actual mixed annulus.
One common direction is chosen only after the actual fan boundary proof.
An active edge contributes the number of original responsibility intervals
which it crosses, retaining every owner deleted inside its true BBB cap.
The total of the real fan steps is therefore the original owner count B.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
variable (hR : R≤(upperRadius : ℝ)) (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)

structure AnnulusDirection where
  reversed : Bool
  ranked_edges : C.rankedAnnulusEdges hR hB=Finset.univ.image
    (fun k : Fin D.activeCount=>if reversed then (finRotate D.activeCount k,k)
      else (k,finRotate D.activeCount k))

theorem actual_annulus_direction : Nonempty (C.AnnulusDirection hR hB) := by
  rcases C.annulus_ring_eq hR hB with he | he
  · exact ⟨⟨false,by simpa using he⟩⟩
  · exact ⟨⟨true,by simpa using he⟩⟩

def annulusDirection : C.AnnulusDirection hR hB :=
  Classical.choice (C.actual_annulus_direction hR hB)

namespace AnnulusDirection

variable {C hR hB} (A : C.AnnulusDirection hR hB)

theorem pair_rank (i : Fin C.cycle.length) (a b : Fin D.B)
    (hab : (a,b)∈C.fanEdges hR hB i) :
    if A.reversed then C.annulusRank hR hB a=
      finRotate D.activeCount (C.annulusRank hR hB b)
    else C.annulusRank hR hB b=
      finRotate D.activeCount (C.annulusRank hR hB a) := by
  have hm : (C.annulusRank hR hB a,C.annulusRank hR hB b)∈
      C.rankedAnnulusEdges hR hB := Finset.mem_image.mpr
    ⟨(a,b),Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hab⟩,rfl⟩
  rw [A.ranked_edges] at hm
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
  cases hr : A.reversed
  · simp only [hr,Bool.false_eq_true,ite_false,Prod.mk.injEq] at hk ⊢
    exact hk.2.symm.trans (congrArg (finRotate D.activeCount) hk.1)
  · simp only [hr,ite_true,Prod.mk.injEq] at hk ⊢
    exact hk.1.symm.trans (congrArg (finRotate D.activeCount) hk.2)

def rankWeight (e : Fin D.activeCount×Fin D.activeCount) : ℕ :=
  D.activeStep (if A.reversed then e.2 else e.1)

def edgeWeight (e : Fin D.B×Fin D.B) : ℕ :=
  A.rankWeight (C.rankedEdge hR hB e)

def step (i : Fin C.cycle.length) : ℕ :=
  ∑ e∈C.fanEdges hR hB i,A.edgeWeight e

/-- Every weighted edge is the exact original cyclic owner distance in
the same physical direction.  It is not merely the number of active edges. -/
theorem edgeWeight_cyclicStep (i : Fin C.cycle.length) (a b : Fin D.B)
    (hab : (a,b)∈C.fanEdges hR hB i) :
    A.edgeWeight (a,b)=if A.reversed then DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep b a
      else DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep a b := by
  have hactive := C.fan_edge_active hR hB i hab
  have hdir := A.pair_rank i a b hab
  cases hr : A.reversed
  · simp only [hr,Bool.false_eq_true,ite_false] at hdir
    simp only [edgeWeight,rankWeight,rankedEdge,hr,Bool.false_eq_true,ite_false]
    rw [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.activeStep,←hdir,
      C.annulusRank_inverse hR hB hactive.1,C.annulusRank_inverse hR hB hactive.2]
  · simp only [hr,ite_true] at hdir
    simp only [edgeWeight,rankWeight,rankedEdge,hr,ite_true]
    rw [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.activeStep,←hdir,
      C.annulusRank_inverse hR hB hactive.2,C.annulusRank_inverse hR hB hactive.1]

theorem edgeWeight_pos (i : Fin C.cycle.length) {a b : Fin D.B}
    (hab : (a,b)∈C.fanEdges hR hB i) : 0<A.edgeWeight (a,b) := by
  rw [A.edgeWeight_cyclicStep i a b hab]
  have hne := C.fan_edge_ne hR hB i hab
  split_ifs
  · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep_pos b a hne.symm
  · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep_pos a b hne

theorem step_zero_of_no_edges (i : Fin C.cycle.length)
    (hi : C.fanEdges hR hB i=∅) : A.step i=0 := by simp [step,hi]

theorem no_edges_of_step_zero (i : Fin C.cycle.length) (hi : A.step i=0) :
    C.fanEdges hR hB i=∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨⟨a,b⟩,hab⟩
  have hpos := A.edgeWeight_pos i hab
  have hle : A.edgeWeight (a,b)≤A.step i :=
    Finset.single_le_sum (fun e _=>Nat.zero_le (A.edgeWeight e)) hab
  omega

theorem step_eq_zero_iff (i : Fin C.cycle.length) :
    A.step i=0 ↔ C.fanEdges hR hB i=∅ :=
  ⟨A.no_edges_of_step_zero i,A.step_zero_of_no_edges i⟩

/-- All B original intervals are counted, including every interval whose
owner lies inside an omitted outer cap. -/
theorem step_sum : (∑ i : Fin C.cycle.length,A.step i)=D.B := by
  classical
  have hall : (∑ i : Fin C.cycle.length,A.step i)=
      ∑ e∈C.annulusEdges hR hB,A.edgeWeight e := by
    unfold step DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.annulusEdges
    exact (Finset.sum_biUnion (C.fan_edges_disjoint hR hB)).symm
  have hrank : (∑ e∈C.annulusEdges hR hB,A.edgeWeight e)=
      ∑ e∈C.rankedAnnulusEdges hR hB,A.rankWeight e := by
    rw [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.rankedAnnulusEdges,
      Finset.sum_image (C.rankedEdge_injective hR hB)]
    rfl
  have hinj : Function.Injective (fun k : Fin D.activeCount=>
      if A.reversed then (finRotate D.activeCount k,k) else (k,finRotate D.activeCount k)) := by
    intro i j hij
    cases hr : A.reversed
    · simpa only [hr,Bool.false_eq_true,ite_false] using congrArg Prod.fst hij
    · simpa only [hr,ite_true] using congrArg Prod.snd hij
  rw [hall,hrank,A.ranked_edges,Finset.sum_image hinj.injOn]
  have hweights (i : Fin D.activeCount) :
      A.rankWeight (if A.reversed then (finRotate D.activeCount i,i)
        else (i,finRotate D.activeCount i))=D.activeStep i := by
    cases hr : A.reversed <;> simp [rankWeight,hr]
  simp_rw [hweights]
  exact D.activeStep_sum (by have := C.active_count_six hR hB;omega)

theorem step_le_total (i : Fin C.cycle.length) : A.step i≤D.B := by
  rw [←A.step_sum]
  exact Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)

end AnnulusDirection
end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
