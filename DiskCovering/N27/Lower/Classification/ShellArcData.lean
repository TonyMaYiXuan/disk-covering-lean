module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import Mathlib.Data.ZMod.Basic

@[expose] public section


/-! Finite cyclic coordinates and the F₂ boundary of an arc closed by
one chord. These checks assert only arithmetic on at most twelve labels.
The complete quantified checks use audited native evaluation; the path,
endpoint and F₂ boundary predicates are unchanged.
The actual shell-size bound is supplied separately by the real budget. -/
namespace DiskCovering.N27.Lower.Classification.ShellArcData
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def point {n : ℕ} (start : Fin n) (j : ℕ) : Fin n :=
  (_root_.finRotate n)^[j] start

@[simp] theorem point_zero {n : ℕ} (start : Fin n) : point start 0 = start := rfl

theorem point_succ {n : ℕ} (start : Fin n) (j : ℕ) :
    point start (j+1) = _root_.finRotate n (point start j) :=
  Function.iterate_succ_apply' _ _ _

theorem point_add_sub {n : ℕ} (start : Fin n) {i j : ℕ} (hij : i ≤ j) :
    point (point start i) (j-i) = point start j := by
  unfold point
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij]

def position {n : ℕ} (start v : Fin n) : ℕ := (v.val+n-start.val)%n

def between {n : ℕ} (start : Fin n) (length : ℕ) (v : Fin n) : Prop :=
  0 < position start v ∧ position start v < length

instance {n : ℕ} (start : Fin n) (length : ℕ) (v : Fin n) :
    Decidable (between start length v) := inferInstanceAs (Decidable (_ ∧ _))

def vertices {n : ℕ} (start : Fin n) (length : ℕ) : Finset (Fin n) :=
  (Finset.range (length+1)).image (point start)

/-- Equality of unordered endpoint pairs, independent of edge representation. -/
def pairEq {n : ℕ} (a b u v : Fin n) : Prop :=
  (a=u ∧ b=v) ∨ (a=v ∧ b=u)

instance {n : ℕ} (a b u v : Fin n) : Decidable (pairEq a b u v) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def pathCoefficient {n : ℕ} (start u v : Fin n) : ℕ → ZMod 2
  | 0 => 0
  | length+1 => pathCoefficient start u v length +
      if pairEq (point start length) (point start (length+1)) u v then 1 else 0

def coefficient {n : ℕ} (start : Fin n) (length : ℕ) (u v : Fin n) : ZMod 2 :=
  pathCoefficient start u v length +
    if pairEq start (point start length) u v then 1 else 0

def coordinateCheck : Bool := decide
  (∀ n : Fin 13, ∀ start j : Fin n.val,
    position start (point start j.val)=j.val)

theorem coordinate_check : coordinateCheck = true := by native_decide

theorem position_point {n : ℕ} (hn : n ≤ 12) (start : Fin n) (j : Fin n) :
    position start (point start j.val)=j.val :=
  (of_decide_eq_true coordinate_check) ⟨n,by omega⟩ start j

theorem point_injective {n : ℕ} (hn : n ≤ 12) (start : Fin n) :
    Function.Injective (fun j : Fin n => point start j.val) := by
  intro i j he
  apply Fin.ext
  have h := congrArg (position start) he
  simpa only [position_point hn] using h

def arcCheck : Bool := decide
  (∀ n : Fin 13, 3 ≤ n.val → ∀ start length v : Fin n.val,
    (v ∈ vertices start length.val ↔
      v=start ∨ v=point start length.val ∨ between start length.val v) ∧
    (v≠start → v≠point start length.val →
      coefficient start length.val v (_root_.finRotate n.val v)=
        if between start length.val v then 1 else 0))

theorem arc_check : arcCheck = true := by native_decide

theorem mem_vertices_iff {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n)
    (start length v : Fin n) :
    v ∈ vertices start length.val ↔
      v=start ∨ v=point start length.val ∨ between start length.val v :=
  ((of_decide_eq_true arc_check) ⟨n,by omega⟩ hn3 start length v).1

theorem boundary_coefficient {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n)
    (start length v : Fin n) (hv0 : v≠start) (hvl : v≠point start length.val) :
    coefficient start length.val v (_root_.finRotate n v)=
      if between start length.val v then 1 else 0 :=
  ((of_decide_eq_true arc_check) ⟨n,by omega⟩ hn3 start length v).2 hv0 hvl

/-- A shell path uses precisely the half-open cyclic interval of rim
edges; both endpoint cases are included. -/
def pathCheck : Bool := decide
  (∀ n : Fin 13, 3 ≤ n.val → ∀ start length v : Fin n.val,
    pathCoefficient start v (_root_.finRotate n.val v) length.val =
      if position start v < length.val then 1 else 0)

theorem path_check : pathCheck = true := by native_decide

theorem path_boundary_coefficient {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n)
    (start length v : Fin n) :
    pathCoefficient start v (_root_.finRotate n v) length.val =
      if position start v < length.val then 1 else 0 :=
  (of_decide_eq_true path_check) ⟨n,by omega⟩ hn3 start length v

def betweenCheck : Bool := decide
  (∀ n : Fin 13, 3 ≤ n.val → ∀ start length v : Fin n.val,
    between start length.val v → v≠start ∧ v≠point start length.val)

theorem between_check : betweenCheck = true := by native_decide

theorem between_ne_endpoints {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n)
    (start length v : Fin n) (hv : between start length.val v) :
    v≠start ∧ v≠point start length.val :=
  (of_decide_eq_true between_check) ⟨n,by omega⟩ hn3 start length v hv

def pairCheck : Bool := decide
  (∀ n : Fin 13, 3 ≤ n.val → ∀ a b v : Fin n.val,
    point a (position a b)=b ∧
    (between b (position b a) v →
      v≠a ∧ v≠b ∧ ¬between a (position a b) v) ∧
    (between a (position a b) v ↔
      (a.val<v.val ∧ v.val<b.val) ∨
        (b.val<a.val ∧ (a.val<v.val ∨ v.val<b.val))))

theorem pair_check : pairCheck = true := by native_decide

theorem point_position {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n) (a b : Fin n) :
    point a (position a b)=b :=
  ((of_decide_eq_true pair_check) ⟨n,by omega⟩ hn3 a b a).1

theorem between_reverse {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n)
    (a b v : Fin n) (hv : between b (position b a) v) :
    v≠a ∧ v≠b ∧ ¬between a (position a b) v :=
  ((of_decide_eq_true pair_check) ⟨n,by omega⟩ hn3 a b v).2.1 hv

theorem between_pair_iff {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n) (a b v : Fin n) :
    between a (position a b) v ↔
      (a.val<v.val ∧ v.val<b.val) ∨
        (b.val<a.val ∧ (a.val<v.val ∨ v.val<b.val)) :=
  ((of_decide_eq_true pair_check) ⟨n,by omega⟩ hn3 a b v).2.2

def endpoint {n : ℕ} (a b : Fin n) : Fin n :=
  ⟨position a b, Nat.mod_lt _ (by have := a.isLt; omega)⟩

theorem endpoint_point {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n) (a b : Fin n) :
    point a (endpoint a b).val=b := point_position hn hn3 a b

theorem position_relative {n : ℕ} (hn : n ≤ 12) (start : Fin n)
    (i j : Fin n) (hij : i.val ≤ j.val) :
    position (point start i.val) (point start j.val)=j.val-i.val := by
  let d : Fin n := ⟨j.val-i.val,by have := j.isLt; omega⟩
  have h := position_point hn (point start i.val) d
  simpa only [d,point_add_sub start hij] using h



end DiskCovering.N27.Lower.Classification.ShellArcData
