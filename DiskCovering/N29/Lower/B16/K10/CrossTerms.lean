module

public import DiskCovering.N29.Lower.B16.K10.ShapeGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (cross)
open DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open scoped BigOperators
def normalize : Atom 96 → Atom 96
  | .norm i => .norm i
  | .rod i j => if i≤j then .rod i j else .rod j i
  | .cross i j => if i≤j then .cross i j else .cross j i
def sign : Atom 96 → ℚ
  | .cross i j => if i≤j then 1 else -1
  | _ => 1
def coeff (t : Atom 96) : Form → ℚ
  | [] => 0
  | (q,a)::more => (if normalize a=t then q*sign a else 0)+coeff t more
def support (xs : Form) := (xs.map fun t=>normalize t.2).toFinset
def same (xs ys : Form) : Prop := ∀ a∈support xs∪support ys, coeff a xs=coeff a ys
instance (xs ys : Form) : Decidable (same xs ys) := by unfold same;infer_instance

noncomputable section
private theorem unit (z : Node→Point) (t : Atom 96) : t.eval z=(sign t:ℝ)*(normalize t).eval z := by
  cases t with
  | norm i => simp [sign,normalize]
  | rod i j =>
    by_cases h : i≤j
    · simp [sign,normalize,h]
    · simpa [sign,normalize,h,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval] using sqDist_swap (z i) (z j)
  | cross i j =>
    by_cases h : i≤j
    · simp [sign,normalize,h]
    · simp [sign,normalize,h,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,cross];ring

private theorem regroup (z : Node→Point) (xs : Form) (S : Finset (Atom 96)) (present : support xs⊆S) :
    eval z xs=∑ t∈S,(coeff t xs:ℝ)*t.eval z := by
  induction xs with
  | nil => simp [eval,coeff]
  | cons p xs ih =>
    obtain ⟨q,a⟩:=p
    have mem : normalize a∈S := present (by simp [support])
    have less : support xs⊆S := fun i hi=>present (by simp [support] at hi ⊢;exact Or.inr hi)
    have at0 (t : Atom 96) : (coeff t ((q,a)::xs):ℝ)*t.eval z =
        (if normalize a=t then (q:ℝ)*(sign a:ℝ)*t.eval z else 0)+(coeff t xs:ℝ)*t.eval z := by
      by_cases h : normalize a=t <;> simp [coeff,h,add_mul]
    simp only [eval,at0,Finset.sum_add_distrib,Finset.sum_ite_eq,mem,ite_true,ih less]
    rw [unit z a];ring

theorem equal_value (z : Node→Point) {xs ys : Form} (h : same xs ys) : eval z xs=eval z ys := by
  let S:=support xs∪support ys
  rw [regroup z xs S Finset.subset_union_left,regroup z ys S Finset.subset_union_right]
  exact Finset.sum_congr rfl (fun a ha=>by rw [h a ha])

def polygonForm (k : ℚ) (vs : List Node) : Form := (vs.zip (vs.rotateLeft 1)).map fun e=>(k/2,.cross e.1 e.2)
def polygonAt (z : Node→Point) (vs : List Node) : ℝ :=
  ((vs.zip (vs.rotateLeft 1)).map fun e=>cross (z e.1) (z e.2)/2).sum
theorem polygon_price (z : Node→Point) (k : ℚ) (vs : List Node) :
    eval z (polygonForm k vs)=(k:ℝ)*polygonAt z vs := by
  have h (es : List (Node×Node)) :
      eval z (es.map fun e=>(k/2,Atom.cross e.1 e.2))=
        (k:ℝ)*(es.map fun e=>cross (z e.1) (z e.2)/2).sum := by
    induction es with
    | nil => simp [eval]
    | cons a es ih => simp only [List.map_cons,List.sum_cons,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,ih];push_cast;ring
  exact h _
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
