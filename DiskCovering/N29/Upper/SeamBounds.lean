module

public import DiskCovering.N29.Upper.SeamData
public import DiskCovering.N29.Upper.CoreFaces
meta import DiskCovering.N29.Upper.SeamData
meta import DiskCovering.N29.Upper.CoreFaces

@[expose] public section

namespace DiskCovering.N29.Upper
open Geometry.Basic (cross sqNorm)
open DiskCovering.N29.Upper.Root DiskCovering.N29.Root Exact.Interval

def seamLeft (i : Fin 17) := centerBox (owner i)
def seamRight (i : Fin 17) := centerBox (owner (next i))
def denB (i : Fin 17) : Bounds := distB (seamLeft i) (seamRight i)
def invDenB (i : Fin 17) : Bounds := ⟨(denB i).hi⁻¹, (denB i).lo⁻¹⟩
def normB (a : PairBox) : Bounds := addBounds (squareB a.1) (squareB a.2)
def halfB (i : Fin 17) : Bounds :=
  scaleBounds (subBounds (normB (seamRight i)) (normB (seamLeft i))) (1/2)
def radicandB (i : Fin 17) : Bounds := subBounds (denB i) (squareB (halfB i))

def outerB (i : Fin 17) : PairBox :=
  let u := minusB (seamRight i) (seamLeft i)
  let h := halfB i
  let s := sqrtBox i
  (mulBounds (addBounds (mulBounds h u.1) (mulBounds s u.2)) (invDenB i),
   mulBounds (subBounds (mulBounds h u.2) (mulBounds s u.1)) (invDenB i))

def SeamChecks (i : Fin 17) : Prop :=
  0 < (denB i).lo ∧ CheckInv (denB i) (invDenB i) ∧
  CheckSqrt (radicandB i) (sqrtBox i) ∧
  CheckSubset (outerB i).1 (anchorBox i).1 ∧ CheckSubset (outerB i).2 (anchorBox i).2

instance (i : Fin 17) : Decidable (SeamChecks i) := by unfold SeamChecks; infer_instance

def seamCheck : Bool := Finset.univ.checkAll (fun i => decide (SeamChecks i))

theorem seam_checked : seamCheck = true := by native_decide

theorem seam_checks (i : Fin 17) : SeamChecks i :=
  of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp seam_checked i (Finset.mem_univ _))

theorem norm_contains {b : PairBox} {p : Point} (hb : Encloses b p) :
    Contains (normB b) (sqNorm p) :=
  addBounds_contains (square_contains hb.1) (square_contains hb.2)

private theorem den_contains {z : State} (hb : InBox z) (i : Fin 17) :
    Contains (denB i) (sqDist (center z (owner i)) (center z (owner (next i)))) :=
  dist_contains (center_contains hb _) (center_contains hb _)

private theorem half_contains {z : State} (hb : InBox z) (i : Fin 17) :
    Contains (halfB i) ((sqNorm (center z (owner (next i))) - sqNorm (center z (owner i)))/2) := by
  have h := scaleBounds_contains
    (subBounds_contains (norm_contains (center_contains hb (owner (next i))))
      (norm_contains (center_contains hb (owner i)))) (1/2)
  simpa [halfB, seamRight, seamLeft, div_eq_mul_inv] using h

private theorem radicand_contains {z : State} (hb : InBox z) (i : Fin 17) :
    let a := center z (owner i)
    let b := center z (owner (next i))
    let h := (sqNorm b - sqNorm a)/2
    Contains (radicandB i) (sqDist a b - h*h) :=
  subBounds_contains (den_contains hb i) (mulBounds_contains (half_contains hb i) (half_contains hb i))

theorem anchor_contains {z : State} (hb : InBox z) (i : Fin 17) :
    Encloses (anchorBox i) (anchor z i) := by
  obtain ⟨_, hD, hS, hx, hy⟩ := seam_checks i
  have hs := Exact.Interval.sqrt hS (radicand_contains hb i)
  have hd := Exact.Interval.inv hD (den_contains hb i)
  have hh := half_contains hb i
  have hu := minus_contains (center_contains hb (owner (next i))) (center_contains hb (owner i))
  have h1 := mulBounds_contains (addBounds_contains (mulBounds_contains hh hu.1)
    (mulBounds_contains hs hu.2)) hd
  have h2 := mulBounds_contains (subBounds_contains (mulBounds_contains hh hu.2)
    (mulBounds_contains hs hu.1)) hd
  constructor
  · apply Exact.Interval.subset hx
    simpa only [anchor, outerPoint, outerB, seamLeft, seamRight, div_eq_mul_inv] using h1
  · apply Exact.Interval.subset hy
    simpa only [anchor, outerPoint, outerB, seamLeft, seamRight, div_eq_mul_inv] using h2

theorem anchor_incidence {z : State} (hb : InBox z) (hk : IsKKT z) (i : Fin 17) :
    sqNorm (anchor z i) = 1 ∧
    sqDist (anchor z i) (center z (owner i)) = (z 29)^2 ∧
    sqDist (anchor z i) (center z (owner (next i))) = (z 29)^2 := by
  have ok := seam_checks i
  have hn : (0 : ℝ) ≤ ((radicandB i).lo : ℝ) := by exact_mod_cast ok.2.2.1.1
  have h := outer_incidence _ _ (positive_of_lower ok.1 (den_contains hb i))
    (hn.trans (radicand_contains hb i).1)
  rw [seam_at_root z hk i] at h
  exact h

def turnCheck : Bool :=
  Finset.univ.checkAll (fun i => decide (0 < (crossB (anchorBox i) (anchorBox (next i))).lo)) &&
  decide (0 < (crossB (anchorBox 0) (anchorBox 6)).lo ∧
    0 < (crossB (anchorBox 6) (anchorBox 12)).lo ∧ 0 < (crossB (anchorBox 12) (anchorBox 0)).lo)

theorem turns_checked : turnCheck = true := by native_decide

theorem adjacent_positive {z : State} (hb : InBox z) (i : Fin 17) :
    0 < cross (anchor z i) (anchor z (next i)) :=
  positive_of_lower (of_decide_eq_true
    ((Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp turns_checked).1 i (Finset.mem_univ _)))
    (cross_contains (anchor_contains hb i) (anchor_contains hb (next i)))

theorem surrounding {z : State} (hb : InBox z) :
    0 < cross (anchor z 0) (anchor z 6) ∧ 0 < cross (anchor z 6) (anchor z 12) ∧
    0 < cross (anchor z 12) (anchor z 0) := by
  have h : 0 < (crossB (anchorBox 0) (anchorBox 6)).lo ∧
      0 < (crossB (anchorBox 6) (anchorBox 12)).lo ∧ 0 < (crossB (anchorBox 12) (anchorBox 0)).lo :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp turns_checked).2
  exact ⟨positive_of_lower h.1 (cross_contains (anchor_contains hb _) (anchor_contains hb _)),
    positive_of_lower h.2.1 (cross_contains (anchor_contains hb _) (anchor_contains hb _)),
    positive_of_lower h.2.2 (cross_contains (anchor_contains hb _) (anchor_contains hb _))⟩

end DiskCovering.N29.Upper
