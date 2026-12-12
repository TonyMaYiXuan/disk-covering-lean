module

public import DiskCovering.N23.Lower.Candidate.GeometryBounds
public import DiskCovering.N23.Lower.Candidate.ContactMechanics
public import DiskCovering.Exact.Interval.IntervalRounded
public import DiskCovering.Energy.Graph.IntervalMatrixPositive
meta import DiskCovering.N23.Lower.Candidate.GeometryBounds
meta import DiskCovering.N23.Lower.Candidate.ContactMechanics
meta import DiskCovering.Exact.Interval.IntervalRounded
meta import DiskCovering.Energy.Graph.IntervalMatrixPositive

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Small exact interval gates for the physical barycentric forces. All
coordinate intervals come from the same four-variable root DAG. -/
namespace DiskCovering.N23.Lower.Candidate.ContactBounds
open Root (boundaryAt centersAt faceWitnessAt)
open Geometry.Basic (cross dot vsub)
open Exact.Interval DiskCovering.N23.Lower.Candidate.GeometryBounds DiskCovering.N23.Lower.Candidate.ContactMechanics
open scoped BigOperators

def subPoint (a b : PointBox) : PointBox := (subBounds a.1 b.1,subBounds a.2 b.2)
def crossBox (a b : PointBox) : Bounds :=
  subBounds (mulBounds a.1 b.2) (mulBounds a.2 b.1)
def dotBox (a b : PointBox) : Bounds :=
  addBounds (mulBounds a.1 b.1) (mulBounds a.2 b.2)
def tangentBox (a : PointBox) : PointBox := (negBounds a.2,a.1)
def inverseBox (a : Bounds) : Bounds := ⟨a.hi⁻¹,a.lo⁻¹⟩

theorem subPoint_contains {a b : PointBox} {p q : Point}
    (hp : ContainsPoint a p) (hq : ContainsPoint b q) :
    ContainsPoint (subPoint a b) (vsub p q) :=
  ⟨subBounds_contains hp.1 hq.1,subBounds_contains hp.2 hq.2⟩
theorem crossBox_contains {a b : PointBox} {p q : Point}
    (hp : ContainsPoint a p) (hq : ContainsPoint b q) :
    Contains (crossBox a b) (cross p q) :=
  subBounds_contains (mulBounds_contains hp.1 hq.2) (mulBounds_contains hp.2 hq.1)
theorem dotBox_contains {a b : PointBox} {p q : Point}
    (hp : ContainsPoint a p) (hq : ContainsPoint b q) :
    Contains (dotBox a b) (dot p q) :=
  addBounds_contains (mulBounds_contains hp.1 hq.1) (mulBounds_contains hp.2 hq.2)
theorem tangentBox_contains {a : PointBox} {p : Point} (hp : ContainsPoint a p) :
    ContainsPoint (tangentBox a) (Energy.Graph.Stationarity.tangent p) :=
  ⟨negBounds_contains hp.2,hp.1⟩
theorem inverseBox_contains {a : Bounds} {x : ℝ}
    (ha : 0 < a.lo ∨ a.hi < 0) (hx : Contains a x) :
    Contains (inverseBox a) x⁻¹ := Exact.Interval.inv ⟨ha,le_rfl,le_rfl⟩ hx

def faceDen (f : Fin 23) : Bounds :=
  crossBox (subPoint (centerBox (faceOwner f 1)) (centerBox (faceOwner f 0)))
    (subPoint (centerBox (faceOwner f 2)) (centerBox (faceOwner f 0)))
def outerDen (b : Fin 15) : Bounds :=
  dotBox (subPoint (centerBox (boundaryOwner b 0)) (centerBox (boundaryOwner b 1)))
    (tangentBox (boundaryBox b))

def nonzeroCheck : Bool := decide (
  (∀ f, 0 < (faceDen f).lo ∨ (faceDen f).hi < 0) ∧
  (∀ b, 0 < (outerDen b).lo ∨ (outerDen b).hi < 0))

theorem nonzero_checked : nonzeroCheck = true := by native_decide

theorem faceDen_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (f : Fin 23) :
    Contains (faceDen f)
      (cross (vsub (centersAt z (faceOwner f 1)) (centersAt z (faceOwner f 0)))
        (vsub (centersAt z (faceOwner f 2)) (centersAt z (faceOwner f 0)))) :=
  crossBox_contains
    (subPoint_contains (centerBox_contains z hz _) (centerBox_contains z hz _))
    (subPoint_contains (centerBox_contains z hz _) (centerBox_contains z hz _))

theorem outerDen_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (b : Fin 15) :
    Contains (outerDen b)
      (dot (vsub (centersAt z (boundaryOwner b 0)) (centersAt z (boundaryOwner b 1)))
        (Energy.Graph.Stationarity.tangent (boundaryAt z b))) :=
  dotBox_contains
    (subPoint_contains (centerBox_contains z hz _) (centerBox_contains z hz _))
    (tangentBox_contains (boundaryBox_contains z hz _))

theorem face_nonzero (z : Root.Vector) (hz : z ∈ Root.RootBox) (f : Fin 23) :
    cross (vsub (centersAt z (faceOwner f 1)) (centersAt z (faceOwner f 0)))
      (vsub (centersAt z (faceOwner f 2)) (centersAt z (faceOwner f 0))) ≠ 0 :=
  Exact.Interval.ne_zero ((of_decide_eq_true nonzero_checked).1 f) (faceDen_contains z hz f)

theorem outer_nonzero (z : Root.Vector) (hz : z ∈ Root.RootBox) (b : Fin 15) :
    dot (vsub (centersAt z (boundaryOwner b 0)) (centersAt z (boundaryOwner b 1)))
      (Energy.Graph.Stationarity.tangent (boundaryAt z b)) ≠ 0 :=
  Exact.Interval.ne_zero ((of_decide_eq_true nonzero_checked).2 b) (outerDen_contains z hz b)

def faceBeta (f : Fin 23) : Bounds :=
  mulBounds (crossBox (subPoint (faceWitnessBox f) (centerBox (faceOwner f 0)))
    (subPoint (centerBox (faceOwner f 2)) (centerBox (faceOwner f 0))))
    (inverseBox (faceDen f))
def faceGamma (f : Fin 23) : Bounds :=
  mulBounds (crossBox (subPoint (centerBox (faceOwner f 1)) (centerBox (faceOwner f 0)))
    (subPoint (faceWitnessBox f) (centerBox (faceOwner f 0))))
    (inverseBox (faceDen f))
def facePriceBox (f : Fin 23) : Fin 3 → Bounds :=
  ![subBounds (subBounds (pointBounds 1) (faceBeta f)) (faceGamma f),faceBeta f,faceGamma f]

def outerAlpha (b : Fin 15) : Bounds :=
  mulBounds (negBounds (dotBox (centerBox (boundaryOwner b 1))
    (tangentBox (boundaryBox b)))) (inverseBox (outerDen b))
def outerPriceBox (b : Fin 15) : Fin 2 → Bounds :=
  ![outerAlpha b,subBounds (pointBounds 1) (outerAlpha b)]

def positiveCheck : Bool := decide (
  (∀ f j, 0 < (facePriceBox f j).lo) ∧ (∀ b j, 0 < (outerPriceBox b j).lo))

theorem positive_checked : positiveCheck = true := by native_decide

theorem facePrice_contains (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (f : Fin 23) (j : Fin 3) :
    Contains (facePriceBox f j) (facePrices (centersAt z) (faceWitnessAt z) f j) := by
  have hd := inverseBox_contains ((of_decide_eq_true nonzero_checked).1 f)
    (faceDen_contains z hz f)
  have hβ := mulBounds_contains
    (crossBox_contains
      (subPoint_contains (faceWitnessBox_contains z hz f) (centerBox_contains z hz (faceOwner f 0)))
      (subPoint_contains (centerBox_contains z hz (faceOwner f 2))
        (centerBox_contains z hz (faceOwner f 0)))) hd
  have hγ := mulBounds_contains
    (crossBox_contains
      (subPoint_contains (centerBox_contains z hz (faceOwner f 1))
        (centerBox_contains z hz (faceOwner f 0)))
      (subPoint_contains (faceWitnessBox_contains z hz f)
        (centerBox_contains z hz (faceOwner f 0)))) hd
  fin_cases j
  · simpa only [facePriceBox,facePrices,barycentric,div_eq_mul_inv,Rat.cast_one] using!
      subBounds_contains (subBounds_contains (pointBounds_contains 1) hβ) hγ
  · simpa only [facePriceBox,facePrices,barycentric,div_eq_mul_inv,Rat.cast_one] using! hβ
  · simpa only [facePriceBox,facePrices,barycentric,div_eq_mul_inv,Rat.cast_one] using! hγ

theorem outerPrice_contains (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (b : Fin 15) (j : Fin 2) :
    Contains (outerPriceBox b j) (outerPrices (centersAt z) (boundaryAt z) b j) := by
  have hd := inverseBox_contains ((of_decide_eq_true nonzero_checked).2 b)
    (outerDen_contains z hz b)
  have hα := mulBounds_contains
    (negBounds_contains (dotBox_contains (centerBox_contains z hz (boundaryOwner b 1))
      (tangentBox_contains (boundaryBox_contains z hz b)))) hd
  fin_cases j
  · simpa only [outerPriceBox,outerPrices,boundaryWeight,div_eq_mul_inv,Rat.cast_one] using! hα
  · simpa only [outerPriceBox,outerPrices,boundaryWeight,div_eq_mul_inv,Rat.cast_one] using!
      subBounds_contains (pointBounds_contains 1) hα

theorem facePrice_positive (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (f : Fin 23) (j : Fin 3) : 0 < facePrices (centersAt z) (faceWitnessAt z) f j := by
  have hb : (0 : ℝ) < (facePriceBox f j).lo := by
    exact_mod_cast ((of_decide_eq_true positive_checked).1 f j)
  exact hb.trans_le (facePrice_contains z hz f j).1

theorem outerPrice_positive (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (b : Fin 15) (j : Fin 2) : 0 < outerPrices (centersAt z) (boundaryAt z) b j := by
  have hb : (0 : ℝ) < (outerPriceBox b j).lo := by
    exact_mod_cast ((of_decide_eq_true positive_checked).2 b j)
  exact hb.trans_le (outerPrice_contains z hz b j).1

def starGradientBox {J : Type*} [Fintype J]
    (owner : J → Fin 23) (prices : J → Bounds) (q : PointBox) (i : Fin 23) : PointBox :=
  (Energy.Graph.IntervalMatrixPositive.sumBounds fun j => if owner j = i then
      mulBounds (scaleBounds (prices j) 2) (subBounds (centerBox i).1 q.1) else pointBounds 0,
   Energy.Graph.IntervalMatrixPositive.sumBounds fun j => if owner j = i then
      mulBounds (scaleBounds (prices j) 2) (subBounds (centerBox i).2 q.2) else pointBounds 0)

theorem starGradientBox_contains {J : Type*} [Fintype J]
    (owner : J → Fin 23) (prices : J → Bounds) (q : PointBox)
    (z : Root.Vector) (hz : z ∈ Root.RootBox) (α : J → ℝ) (Q : Point)
    (hα : ∀ j, Contains (prices j) (α j)) (hQ : ContainsPoint q Q) (i : Fin 23) :
    ContainsPoint (starGradientBox owner prices q i)
      (∑ j, if owner j = i then 2*α j*(centersAt z i).1-2*α j*Q.1 else 0,
       ∑ j, if owner j = i then 2*α j*(centersAt z i).2-2*α j*Q.2 else 0) := by
  constructor
  · apply Energy.Graph.IntervalMatrixPositive.sumBounds_contains
    intro j
    by_cases hj : owner j = i
    · simp only [hj,ite_true]
      have h := mulBounds_contains (scaleBounds_contains (hα j) 2)
        (subBounds_contains (centerBox_contains z hz i).1 hQ.1)
      convert h using 1; push_cast; ring
    · simp only [hj,ite_false]
      simpa only [Rat.cast_zero] using (pointBounds_contains 0)
  · apply Energy.Graph.IntervalMatrixPositive.sumBounds_contains
    intro j
    by_cases hj : owner j = i
    · simp only [hj,ite_true]
      have h := mulBounds_contains (scaleBounds_contains (hα j) 2)
        (subBounds_contains (centerBox_contains z hz i).2 hQ.2)
      convert h using 1; push_cast; ring
    · simp only [hj,ite_false]
      simpa only [Rat.cast_zero] using (pointBounds_contains 0)

def gradientBox (k : Fin 38) (i : Fin 23) : PointBox :=
  if h : k.val < 23 then
    starGradientBox (faceOwner ⟨k.val,h⟩) (facePriceBox ⟨k.val,h⟩)
      (faceWitnessBox ⟨k.val,h⟩) i
  else starGradientBox (boundaryOwner ⟨k.val-23,by omega⟩)
    (outerPriceBox ⟨k.val-23,by omega⟩) (boundaryBox ⟨k.val-23,by omega⟩) i

theorem gradientBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (k : Fin 38) (i : Fin 23) :
    ContainsPoint (gradientBox k i)
      (gradient (centersAt z) (faceWitnessAt z) (boundaryAt z) k i) := by
  unfold gradientBox gradient
  split_ifs with hk
  · exact starGradientBox_contains _ _ _ z hz _ _
      (facePrice_contains z hz ⟨k.val,hk⟩) (faceWitnessBox_contains z hz ⟨k.val,hk⟩) i
  · exact starGradientBox_contains _ _ _ z hz _ _
      (outerPrice_contains z hz ⟨k.val-23,by omega⟩)
      (boundaryBox_contains z hz ⟨k.val-23,by omega⟩) i

def flattenBox (b : Fin 23 → PointBox) (j : Fin 45) : Bounds :=
  let k := DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate j
  if k.val % 2 = 0 then (b ⟨k.val/2,by omega⟩).1 else (b ⟨k.val/2,by omega⟩).2

theorem flattenBox_contains (b : Fin 23 → PointBox) (p : Fin 23 → Point)
    (hp : ∀ i, ContainsPoint (b i) (p i)) (j : Fin 45) :
    Contains (flattenBox b j) (DiskCovering.N23.Lower.Candidate.Constraints.flatten p j) := by
  dsimp only [flattenBox, DiskCovering.N23.Lower.Candidate.Constraints.flatten]
  split_ifs
  · exact (hp _).1
  · exact (hp _).2

/-- Checked outward rounding keeps all matrix endpoints on one small
denominator, avoiding denominator growth in the 38-by-38 residual. -/
def augmentedBox (i : Fin 46) (k : Fin 38) : Bounds :=
  if h : i.val < 45 then Exact.Interval.Rounded.outward (10^60)
    (flattenBox (gradientBox k) ⟨i.val,h⟩) else pointBounds 1

theorem augmentedBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (i : Fin 46) (k : Fin 38) :
    Contains (augmentedBox i k) (augmented (centersAt z) (faceWitnessAt z) (boundaryAt z) i k) := by
  unfold augmentedBox augmented
  split_ifs with hi
  · exact Exact.Interval.Rounded.outward_contains _ _
      (flattenBox_contains _ _ (gradientBox_contains z hz k) ⟨i.val,hi⟩)
  · simpa only [Rat.cast_one] using (pointBounds_contains 1)

end DiskCovering.N23.Lower.Candidate.ContactBounds
