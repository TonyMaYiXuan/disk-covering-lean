module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusSteps
public import DiskCovering.N21.Lower.Classification.GuardWordReindex

@[expose] public section

/-!
Original physical guard labels are the prefixes of the actual fan steps.
The direction is the one common annular direction already derived from
the full covering.  Each path telescopes in the original cyclic owner
group, and then the actual inner cycle is traversed once from index zero.
One frame therefore transports every guard and both of its original pins.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles Fin.NatCast
open scoped BigOperators
noncomputable section

namespace AnnulusPrefix

def properPrefix {k : ℕ} (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun h => 0 < h.val ∧ h.val ≤ i.val)

theorem properPrefix_succ {k : ℕ} (i : Fin k) :
    properPrefix i.succ=insert i.succ (properPrefix i.castSucc) := by
  ext h
  simp only [properPrefix,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Fin.val_succ,Fin.val_castSucc]
  constructor
  · rintro ⟨hpos,hle⟩
    by_cases he : h.val=i.val+1
    · exact Or.inl (Fin.ext he)
    · exact Or.inr ⟨hpos,by omega⟩
  · rintro (rfl | ⟨hpos,hle⟩)
    · simpa only [Fin.val_succ] using
        (show 0 < i.val+1 ∧ i.val+1 ≤ i.val+1 from ⟨by omega,le_rfl⟩)
    · exact ⟨hpos,by omega⟩

theorem succ_not_mem_properPrefix {k : ℕ} (i : Fin k) :
    i.succ∉properPrefix i.castSucc := by
  simp [properPrefix]

/-- Ordinary finite induction on the original inner indices, with the
cyclic seam excluded from the prefix and retained in step zero. -/
theorem guard_prefix {W : Type*} [AddCommGroup W] {k : ℕ} (hk : 0<k)
    (guard increment : Fin k→W)
    (hnext : ∀ i,guard (finRotate k i)=guard i+increment (finRotate k i)) :
    ∀ i : Fin k,guard i=guard ⟨0,hk⟩+∑ h∈properPrefix i,increment h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  intro i
  refine Fin.induction ?_ ?_ i
  · have hzero : properPrefix (0 : Fin (n+1)) = ∅ := by
      ext x
      simpa [properPrefix] using (show 0 < x → x ≠ 0 from ne_of_gt)
    simp [hzero]
  · intro j ih
    have hrot : finRotate (n+1) j.castSucc=j.succ := by
      apply Fin.ext
      rw [finRotate_val]
      simp only [Fin.val_castSucc,Fin.val_succ]
      exact Nat.mod_eq_of_lt (by have := j.isLt;omega)
    have hh := hnext j.castSucc
    rw [hrot] at hh
    rw [hh,ih,properPrefix_succ,Finset.sum_insert (succ_not_mem_properPrefix j)]
    abel

theorem cyclicStep_cast {B : ℕ} [NeZero B]
    (hB : B=12 ∨ B=13 ∨ B=14) :
    ∀ a b : Fin B,(↑(DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep a b) : Fin B)=b-a := by
  rcases hB with rfl | rfl | rfl <;> intro a b <;> apply Fin.ext <;>
    simp only [Fin.val_natCast,Fin.val_sub,DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep] <;>
    split_ifs <;> have := a.isLt <;> have := b.isLt <;> omega

/-- Casting a finite natural sum to the cyclic owner group commutes with addition. -/
theorem fin_cast_sum {B : ℕ} [NeZero B] {α : Type*} (s : Finset α) (f : α → ℕ) :
    (↑(∑ x ∈ s, f x) : Fin B) = ∑ x ∈ s, (↑(f x) : Fin B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    apply Fin.ext
    simp [Fin.val_natCast, Fin.val_add, Nat.add_mod]

theorem mark_eq_sum {k B : ℕ} [NeZero B] (hB : 0<B)
    (s : Fin k→ℕ) (i : Fin k) :
    DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark B hB s i=
      (↑(∑ h∈properPrefix i,s h : ℕ) : Fin B) := by
  apply Fin.ext
  simp [DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark,properPrefix,Finset.sum_filter]

end AnnulusPrefix

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

theorem boundary_count_positive : 0<D.B := by
  have h := D.boundary.seven_le_count D.normalizedCover D.rho_half
  change 7 ≤ D.B at h
  omega

instance boundaryCountNeZero : NeZero D.B := ⟨D.boundary_count_positive.ne'⟩

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

instance cycleLengthNeZero : NeZero C.cycle.length := ⟨C.cycle.length_pos.ne'⟩

variable {hR : R≤(upperRadius : ℝ)} {hB : D.B=12 ∨ D.B=13 ∨ D.B=14}

namespace AnnulusDirection

variable {C} (A : C.AnnulusDirection hR hB)

def frame (_A : C.AnnulusDirection hR hB) : Fin D.B :=
  (C.support ⟨0,C.cycle.length_pos⟩).owner

/-- The exact recurrence between consecutive physical guards. -/
theorem guard_step (i : Fin C.cycle.length) :
    (C.support i).owner=(C.support (C.fanPrev i)).owner+
      (if A.reversed then -(↑(A.step i) : Fin D.B) else (↑(A.step i) : Fin D.B)) := by
  classical
  have hflux := DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.flux (fun o : Fin D.B=>o)
    (C.actualOuterFan hR hB i).owners (C.actualOuterFan hR hB i).nodup
  rw [(C.actualOuterFan hR hB i).first,(C.actualOuterFan hR hB i).last] at hflux
  change (∑ e∈C.fanEdges hR hB i,(e.1-e.2))=
    (C.support (C.fanPrev i)).owner-(C.support i).owner at hflux
  have hcast : (↑(A.step i) : Fin D.B)=
      ∑ e∈C.fanEdges hR hB i,(↑(A.edgeWeight e) : Fin D.B) := by
    exact DiskCovering.N21.Lower.Classification.AnnulusPrefix.fin_cast_sum _ _
  cases hr : A.reversed
  · simp only [Bool.false_eq_true,ite_false]
    have hedge (e : Fin D.B×Fin D.B) (he : e∈C.fanEdges hR hB i) :
        (↑(A.edgeWeight e) : Fin D.B)=e.2-e.1 := by
      rw [A.edgeWeight_cyclicStep i e.1 e.2 he]
      simp only [hr,Bool.false_eq_true,ite_false]
      exact DiskCovering.N21.Lower.Classification.AnnulusPrefix.cyclicStep_cast hB e.1 e.2
    have hsum : (↑(A.step i) : Fin D.B)=
        (C.support i).owner-(C.support (C.fanPrev i)).owner := by
      rw [hcast]
      calc
        _ = ∑ e∈C.fanEdges hR hB i,(e.2-e.1 : Fin D.B) :=
          Finset.sum_congr rfl hedge
        _ = -(∑ e∈C.fanEdges hR hB i,(e.1-e.2 : Fin D.B)) := by
          rw [←Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro e he
          abel
        _ = _ := by rw [hflux];abel
    rw [hsum]
    abel
  · simp only [ite_true]
    have hedge (e : Fin D.B×Fin D.B) (he : e∈C.fanEdges hR hB i) :
        (↑(A.edgeWeight e) : Fin D.B)=e.1-e.2 := by
      rw [A.edgeWeight_cyclicStep i e.1 e.2 he]
      simp only [hr,ite_true]
      exact DiskCovering.N21.Lower.Classification.AnnulusPrefix.cyclicStep_cast hB e.2 e.1
    have hsum : (↑(A.step i) : Fin D.B)=
        (C.support (C.fanPrev i)).owner-(C.support i).owner := by
      rw [hcast]
      calc
        _ = ∑ e∈C.fanEdges hR hB i,(e.1-e.2 : Fin D.B) :=
          Finset.sum_congr rfl hedge
        _ = _ := hflux
    rw [hsum]
    abel

/-- The certificate's prefix word labels the same physical guards.  This
includes zero fans, repeated guards, the original seam and one common
reflection; no per-face frame is chosen. -/
theorem support_eq (i : Fin C.cycle.length) :
    (C.support i).owner=DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex A.frame A.reversed
      (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark D.B D.boundary_count_positive A.step i) := by
  have hnext (j : Fin C.cycle.length) :
      (C.support (finRotate C.cycle.length j)).owner=(C.support j).owner+
        (if A.reversed then -(↑(A.step (finRotate C.cycle.length j)) : Fin D.B)
          else (↑(A.step (finRotate C.cycle.length j)) : Fin D.B)) := by
    have hh := A.guard_step (finRotate C.cycle.length j)
    rw [C.fanPrev_next] at hh
    exact hh
  have hp := DiskCovering.N21.Lower.Classification.AnnulusPrefix.guard_prefix C.cycle.length_pos
    (fun j=>(C.support j).owner)
    (fun j=>if A.reversed then -(↑(A.step j) : Fin D.B) else (↑(A.step j) : Fin D.B)) hnext i
  rw [DiskCovering.N21.Lower.Classification.AnnulusPrefix.mark_eq_sum D.boundary_count_positive A.step i,
    DiskCovering.N21.Lower.Classification.AnnulusPrefix.fin_cast_sum]
  cases hr : A.reversed
  · simp only [DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,hr,Bool.false_eq_true,ite_false] at hp ⊢
    exact hp
  · simp only [DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,hr,ite_true] at hp ⊢
    rw [Finset.sum_neg_distrib] at hp
    simpa only [frame,sub_eq_add_neg] using hp

/-- A single physical fan cannot traverse the full original owner circle:
that would identify its first and last guard, and nodup would make it a
one-vertex fan of weight zero. -/
theorem step_lt_total (i : Fin C.cycle.length) : A.step i<D.B := by
  by_contra hn
  have he : A.step i=D.B := le_antisymm (A.step_le_total i) (le_of_not_gt hn)
  have hcast : (↑D.B : Fin D.B)=0 := by
    apply Fin.ext
    simp
  have hg := A.guard_step i
  rw [he,hcast] at hg
  simp only [neg_zero,ite_self,add_zero] at hg
  have hsingle := DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.singleton_of_equal_endpoints
    (C.actualOuterFan hR hB i).nodup (C.actualOuterFan hR hB i).first
    (by simpa only [hg] using (C.actualOuterFan hR hB i).last)
  have hnone : C.fanEdges hR hB i=∅ := by
    simp only [fanEdges,hsingle,DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges_singleton]
  have hz := A.step_zero_of_no_edges i hnone
  have hp := D.boundary_count_positive
  omega

theorem support_owner_image :
    C.supportOwners=(Finset.univ.image
      (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark D.B D.boundary_count_positive A.step)).image
        (DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex A.frame A.reversed) := by
  ext o
  rw [C.mem_supportOwners]
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark D.B D.boundary_count_positive A.step i,⟨i,rfl⟩,?_⟩
    exact (A.support_eq i).symm.trans hi
  · rintro ⟨p,⟨i,rfl⟩,hp⟩
    exact ⟨i,(A.support_eq i).trans hp⟩

/-- The physical owner count equals the number of distinct prefix labels;
the numerical finite word theorem will identify this with positive steps. -/
theorem support_count_eq_marks :
    C.K=(Finset.univ.image
      (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark D.B D.boundary_count_positive A.step)).card := by
  have hinj : Function.Injective (DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex A.frame A.reversed) :=
    (DiskCovering.N21.Lower.Classification.GuardWordReindex.ringEquiv A.frame A.reversed).injective
  change C.supportOwners.card=_
  rw [A.support_owner_image,Finset.card_image_of_injective _ hinj]

end AnnulusDirection
end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
