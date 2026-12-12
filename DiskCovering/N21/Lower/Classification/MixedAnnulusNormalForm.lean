module

public import DiskCovering.N21.Lower.Classification.MixedInnerFan
public import DiskCovering.N21.Lower.Classification.MixedArcWeights
public import DiskCovering.N21.Lower.Classification.GuardWordReindex

@[expose] public section

/-!
Stable consumer interface for the actual mixed annulus.  The original
inner cycle and all original owner labels are retained.  A fan is a
strictly increasing list of original integer offsets; a missing offset
is represented by the original BBB cap faces on that root edge.

This file defines the output object and its direct accessors.  Its
existence is proved by the actual direction, prefix and footprint
providers; this record is never an additional hypothesis in the final
covering theorem.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

/-- One common original owner frame, including the original seam. -/
def annulusOwner (frame : Fin D.B) (reversed : Bool) (p : ℕ) : Fin D.B :=
  letI : NeZero D.B := ⟨Nat.ne_of_gt D.boundary.count_pos⟩
  DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex frame reversed
    ⟨p%D.B,Nat.mod_lt _ D.boundary.count_pos⟩

/-- A physical BBI root together with the full actual decoration on the
outer side.  Reflection reverses the cap's original orientation as a
whole; it does not relabel its witnesses independently. -/
structure AnnulusRoot (v : Fin D.m) (reversed : Bool) (a b : Fin D.B) where
  face : D.Face
  face_eq : face.val={v,D.boundary.owner a,D.boundary.owner b}
  cap : if reversed then D.RootCap b a else D.RootCap a b

def AnnulusRoot.step {v : Fin D.m} {reversed : Bool} {a b : Fin D.B}
    (F : D.AnnulusRoot v reversed a b) : ℕ := by
  by_cases h : reversed=true
  · exact (show D.RootCap b a from by simpa [h] using F.cap).step
  · exact (show D.RootCap a b from by simpa [h] using F.cap).step

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

/-- The complete original-label normal form consumed by every residual
source family.  `offsets` records all surviving owners of each actual
fan, including both guards.  The one-element list is the zero fan. -/
structure MixedAnnulusNormalForm
    (hR : R≤(upperRadius : ℝ)) (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) where
  step : Fin C.cycle.length→ℕ
  step_sum : (∑ i,step i)=D.B
  step_bound : ∀ i,step i+10≤D.B
  positive_count : DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount step=C.K
  frame : Fin D.B
  reversed : Bool
  support_eq : ∀ i,(C.support i).owner=
    D.annulusOwner frame reversed
      (∑ j : Fin C.cycle.length,if 0 < j.val ∧ j.val ≤ i.val then step j else 0)
  offsets : Fin C.cycle.length→List ℕ
  offsets_increasing : ∀ i,(offsets i).Pairwise (· < ·)
  offsets_first : ∀ i,(offsets i).head?=some 0
  offsets_last : ∀ i,(offsets i).getLast?=some (step i)
  fan_eq : ∀ i,(C.actualOuterFan hR hB i).owners=(offsets i).map (fun t=>
    D.annulusOwner frame reversed
      ((∑ j : Fin C.cycle.length,
        if 0 < j.val ∧ j.val ≤ (C.fanPrev i).val then step j else 0)+t))
  root : ∀ i a b,(a,b)∈(offsets i).zip (offsets i).tail→
    D.AnnulusRoot (C.cycle.vertex i) reversed
      (D.annulusOwner frame reversed
        ((∑ j : Fin C.cycle.length,
          if 0 < j.val ∧ j.val ≤ (C.fanPrev i).val then step j else 0)+a))
      (D.annulusOwner frame reversed
        ((∑ j : Fin C.cycle.length,
          if 0 < j.val ∧ j.val ≤ (C.fanPrev i).val then step j else 0)+b))
  root_step : ∀ i a b (hab : (a,b)∈(offsets i).zip (offsets i).tail),
    (root i a b hab).step=b-a

namespace MixedAnnulusNormalForm

variable {C} {hR : R≤(upperRadius : ℝ)}
    {hB : D.B=12 ∨ D.B=13 ∨ D.B=14} (N : C.MixedAnnulusNormalForm hR hB)

def mark (i : Fin C.cycle.length) : ℕ :=
  ∑ j : Fin C.cycle.length,if 0 < j.val ∧ j.val ≤ i.val then N.step j else 0

def owner (p : ℕ) : Fin D.B := D.annulusOwner N.frame N.reversed p

def guard (i : Fin C.cycle.length) : Fin D.B := N.owner (N.mark i)
def fanOwner (i : Fin C.cycle.length) (p : ℕ) : Fin D.B :=
  N.owner (N.mark (C.fanPrev i)+p)

@[simp] theorem support_owner (i : Fin C.cycle.length) :
    (C.support i).owner=N.guard i := N.support_eq i

theorem b12_step_le (h : D.B=12) (i : Fin C.cycle.length) : N.step i≤2 := by
  have hb:=N.step_bound i
  omega

theorem b13_step_le (h : D.B=13) (i : Fin C.cycle.length) : N.step i≤3 := by
  have hb:=N.step_bound i
  omega

theorem b14_step_le (h : D.B=14) (i : Fin C.cycle.length) : N.step i≤4 := by
  have hb:=N.step_bound i
  omega

theorem actual_root_face (i : Fin C.cycle.length) (a b : ℕ)
    (hab : (a,b)∈(N.offsets i).zip (N.offsets i).tail) :
    (N.root i a b hab).face.val=
      {C.cycle.vertex i,D.boundary.owner (N.fanOwner i a),
        D.boundary.owner (N.fanOwner i b)} := (N.root i a b hab).face_eq

end MixedAnnulusNormalForm
end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
