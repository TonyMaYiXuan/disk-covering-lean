module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusPrefix
public import DiskCovering.N21.Lower.Classification.MixedAnnulusNormalForm
public import DiskCovering.N21.Lower.Classification.AnnulusOffsets

@[expose] public section

/-!
The cumulative integer offsets of every original physical fan.  The
same frame reconstructs all of its original owner labels, and each
successive offset difference is the exact original owner distance of
that true BBI root.  The subsequent cap provider attaches the already
proved actual BBB decoration to this same physical root edge.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Fin.NatCast
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

theorem annulusOwner_eq_cast (frame : Fin D.B) (reversed : Bool) (p : ℕ) :
    D.annulusOwner frame reversed p=
      DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex frame reversed (p : Fin D.B) := by
  have he : (⟨p%D.B,Nat.mod_lt _ D.boundary.count_pos⟩ : Fin D.B)=(p : Fin D.B) := by
    apply Fin.ext
    rfl
  unfold annulusOwner
  rw [he]

theorem annulusOwner_add (frame : Fin D.B) (reversed : Bool) (p t : ℕ) :
    D.annulusOwner frame reversed (p+t)=D.annulusOwner frame reversed p+
      (if reversed then -(t : Fin D.B) else (t : Fin D.B)) := by
  have hcast : (↑(p+t) : Fin D.B) = (↑p : Fin D.B) + (↑t : Fin D.B) := by
    apply Fin.ext
    simp [Fin.val_natCast,Fin.val_add,Nat.add_mod]
  simp only [D.annulusOwner_eq_cast,hcast]
  cases reversed <;> simp only [DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,
    Bool.false_eq_true,ite_false,ite_true] <;> abel

namespace ActualAngularCycle.AnnulusDirection

variable {D} {C : D.ActualAngularCycle}
variable {hR : R≤(upperRadius : ℝ)} {hB : D.B=12 ∨ D.B=13 ∨ D.B=14}
variable (A : C.AnnulusDirection hR hB)

def markNat (i : Fin C.cycle.length) : ℕ :=
  ∑ j : Fin C.cycle.length,if 0 < j.val ∧ j.val ≤ i.val then A.step j else 0

def fanOwnerAt (i : Fin C.cycle.length) (t : ℕ) : Fin D.B :=
  D.annulusOwner A.frame A.reversed (A.markNat (C.fanPrev i)+t)

def annotation (i : Fin C.cycle.length) : List (Fin D.B×ℕ) :=
  DiskCovering.N21.Lower.Classification.AnnulusOffsets.annotate A.edgeWeight 0 (C.actualOuterFan hR hB i).owners

def offsets (i : Fin C.cycle.length) : List ℕ :=
  DiskCovering.N21.Lower.Classification.AnnulusOffsets.offsets A.edgeWeight 0 (C.actualOuterFan hR hB i).owners

theorem support_eq_nat (i : Fin C.cycle.length) :
    (C.support i).owner=D.annulusOwner A.frame A.reversed (A.markNat i) := by
  simpa only [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.annulusOwner,DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark,markNat]
    using A.support_eq i

theorem edge_owner_step (i : Fin C.cycle.length) (a b : Fin D.B)
    (hab : (a,b)∈C.fanEdges hR hB i) :
    b=a+(if A.reversed then -(A.edgeWeight (a,b) : Fin D.B)
      else (A.edgeWeight (a,b) : Fin D.B)) := by
  have hc : (A.edgeWeight (a,b) : Fin D.B)=
      if A.reversed then a-b else b-a := by
    rw [A.edgeWeight_cyclicStep i a b hab]
    cases hr : A.reversed
    · simp only [Bool.false_eq_true,ite_false]
      exact DiskCovering.N21.Lower.Classification.AnnulusPrefix.cyclicStep_cast hB a b
    · simp only [ite_true]
      exact DiskCovering.N21.Lower.Classification.AnnulusPrefix.cyclicStep_cast hB b a
  cases hr : A.reversed <;>
    simp only [hr,Bool.false_eq_true,ite_false,ite_true] at hc ⊢ <;>
    rw [hc] <;> abel

theorem fan_owner_next (i : Fin C.cycle.length) (a b : Fin D.B) (t : ℕ)
    (hab : (a,b)∈(C.actualOuterFan hR hB i).owners.zip
      (C.actualOuterFan hR hB i).owners.tail)
    (ha : a=A.fanOwnerAt i t) : b=A.fanOwnerAt i (t+A.edgeWeight (a,b)) := by
  have hp := A.edge_owner_step i a b ((C.mem_fanEdges hR hB i a b).mpr hab)
  calc
    b=a+(if A.reversed then -(A.edgeWeight (a,b) : Fin D.B)
      else (A.edgeWeight (a,b) : Fin D.B)) := hp
    _=D.annulusOwner A.frame A.reversed
        ((A.markNat (C.fanPrev i)+t)+A.edgeWeight (a,b)) := by
      rw [ha]
      exact (D.annulusOwner_add A.frame A.reversed
        (A.markNat (C.fanPrev i)+t) (A.edgeWeight (A.fanOwnerAt i t,b))).symm
    _=A.fanOwnerAt i (t+A.edgeWeight (a,b)) := by
      simp only [fanOwnerAt,Nat.add_assoc]

theorem fan_first_nat (i : Fin C.cycle.length) :
    (C.actualOuterFan hR hB i).owners.head?=some (A.fanOwnerAt i 0) := by
  rw [(C.actualOuterFan hR hB i).first,A.support_eq_nat]
  simp only [fanOwnerAt,Nat.add_zero]

theorem annotation_realizes (i : Fin C.cycle.length) :
    ∀ p∈A.annotation i,p.1=A.fanOwnerAt i p.2 :=
  DiskCovering.N21.Lower.Classification.AnnulusOffsets.annotate_realizes A.edgeWeight (A.fanOwnerAt i) 0
    (C.actualOuterFan hR hB i).owners (A.fan_first_nat i) (A.fan_owner_next i)

/-- All actual fan owners are recovered by the one common frame and
the cumulative original interval weights, in their original fan order. -/
theorem fan_eq (i : Fin C.cycle.length) :
    (C.actualOuterFan hR hB i).owners=(A.offsets i).map (A.fanOwnerAt i) :=
  DiskCovering.N21.Lower.Classification.AnnulusOffsets.original_eq_offsets_map A.edgeWeight (A.fanOwnerAt i) 0
    (C.actualOuterFan hR hB i).owners (A.fan_first_nat i) (A.fan_owner_next i)

theorem offsets_increasing (i : Fin C.cycle.length) :
    (A.offsets i).Pairwise (· < ·) := by
  apply DiskCovering.N21.Lower.Classification.AnnulusOffsets.offsets_increasing
  intro a b hab
  exact A.edgeWeight_pos i ((C.mem_fanEdges hR hB i a b).mpr hab)

theorem offsets_first (i : Fin C.cycle.length) : (A.offsets i).head?=some 0 :=
  DiskCovering.N21.Lower.Classification.AnnulusOffsets.offsets_first A.edgeWeight 0 (C.actualOuterFan hR hB i).nonempty

theorem offsets_last (i : Fin C.cycle.length) :
    (A.offsets i).getLast?=some (A.step i) := by
  have hh := DiskCovering.N21.Lower.Classification.AnnulusOffsets.offsets_last A.edgeWeight 0
    (C.actualOuterFan hR hB i).nonempty
  rw [DiskCovering.N21.Lower.Classification.AnnulusOffsets.total_eq_sum A.edgeWeight _ (C.actualOuterFan hR hB i).nodup,
    Nat.zero_add] at hh
  exact hh

theorem offsets_bounds (i : Fin C.cycle.length) (t : ℕ) (ht : t∈A.offsets i) :
    t≤A.step i := by
  obtain ⟨p,hp,hpt⟩ := List.mem_map.mp ht
  have hh := (DiskCovering.N21.Lower.Classification.AnnulusOffsets.annotate_bounds A.edgeWeight 0
    (C.actualOuterFan hR hB i).owners p hp).2
  rw [DiskCovering.N21.Lower.Classification.AnnulusOffsets.total_eq_sum A.edgeWeight _ (C.actualOuterFan hR hB i).nodup,
    Nat.zero_add,hpt] at hh
  exact hh

/-- Every successive integer offset pair is that same physical owner
pair, and its difference is the exact edge weight used in the total B. -/
theorem offsets_pair (i : Fin C.cycle.length) (a b : ℕ)
    (hab : (a,b)∈(A.offsets i).zip (A.offsets i).tail) :
    (A.fanOwnerAt i a,A.fanOwnerAt i b)∈C.fanEdges hR hB i ∧
      A.edgeWeight (A.fanOwnerAt i a,A.fanOwnerAt i b)=b-a := by
  change (a,b)∈((A.annotation i).map Prod.snd).zip ((A.annotation i).map Prod.snd).tail at hab
  rw [DiskCovering.N21.Lower.Classification.AnnulusOffsets.zip_map] at hab
  obtain ⟨⟨p,q⟩,hpq,hmap⟩ := List.mem_map.mp hab
  have ha : p.2=a := congrArg Prod.fst hmap
  have hb : q.2=b := congrArg Prod.snd hmap
  have hpqE : (p,q)∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges (A.annotation i) :=
    (DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.mem_edges _ _ _).mpr hpq
  have hp := (DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.endpoints_mem hpqE).1
  have hq := (DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.endpoints_mem hpqE).2
  have hpOwner : p.1=A.fanOwnerAt i a := by simpa only [ha] using A.annotation_realizes i p hp
  have hqOwner : q.1=A.fanOwnerAt i b := by simpa only [hb] using A.annotation_realizes i q hq
  have hreal := DiskCovering.N21.Lower.Classification.AnnulusOffsets.annotate_pair_original A.edgeWeight 0
    (C.actualOuterFan hR hB i).owners hpq
  have hweight := DiskCovering.N21.Lower.Classification.AnnulusOffsets.annotate_pair_step A.edgeWeight 0
    (C.actualOuterFan hR hB i).owners hpq
  rw [ha,hb,hpOwner,hqOwner] at hweight
  refine ⟨(C.mem_fanEdges hR hB i _ _).mpr ?_,by omega⟩
  simpa only [hpOwner,hqOwner] using hreal

end ActualAngularCycle.AnnulusDirection
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
