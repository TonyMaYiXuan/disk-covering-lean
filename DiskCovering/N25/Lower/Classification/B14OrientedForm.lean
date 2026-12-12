module

public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Energy.Graph.JointQuadraticForm
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

/-! The quadratic comparison used by B14 records original squared rods,
signed cross terms, and squared norms at the same numbered points. The shared
Hermitian Schur check has an exact rational LDL fallback here. -/

namespace DiskCovering.N25.Lower.Classification.B14OrientedForm
open Geometry.Basic (cross sqNorm)

open Energy.Graph.JointQuadraticForm
open scoped BigOperators

export Energy.Schur.Exact.HermitianSchur (Atom Terms eval)

namespace Atom
export Energy.Schur.Exact.HermitianSchur.Atom (norm rod cross eval)
end Atom

abbrev Form (n : Nat) := QMatrix (n+n)

variable {n : Nat}

def basis (a : Fin (n+n)) : Fin (n+n) → ℚ := fun j => if j=a then 1 else 0

def diff (a b : Fin (n+n)) : Fin (n+n) → ℚ := fun j => basis a j - basis b j

def Atom.form : Atom n → Form n
  | .norm a => fun i j =>
      outer (basis (Fin.castAdd n a)) (basis (Fin.castAdd n a)) i j +
      outer (basis (Fin.natAdd n a)) (basis (Fin.natAdd n a)) i j
  | .rod a b => fun i j =>
      outer (diff (Fin.castAdd n a) (Fin.castAdd n b)) (diff (Fin.castAdd n a) (Fin.castAdd n b)) i j +
      outer (diff (Fin.natAdd n a) (Fin.natAdd n b)) (diff (Fin.natAdd n a) (Fin.natAdd n b)) i j
  | .cross a b => fun i j =>
      symOuter (basis (Fin.castAdd n a)) (basis (Fin.natAdd n b)) i j -
      symOuter (basis (Fin.natAdd n a)) (basis (Fin.castAdd n b)) i j

def form : Terms n → Form n
  | [] => fun _ _ => 0
  | (q,k)::rest => fun i j => q*Atom.form k i j+form rest i j

def gram (A : Form n) : Energy.Graph.GramDomination.Certificate (n+n) (n+n) :=
  let s := Exact.Matrix.RationalLDL.final A
  ⟨fun k i => s.lower i k,s.pivots⟩

def exactCheck (ts : Terms n) : Bool :=
  let M := Exact.Certificate.FiniteTable.materialize (form ts)
  Energy.Graph.GramDomination.check M.get (gram M.get)

def check (ts : Terms n) : Bool :=
  Energy.Schur.Exact.HermitianSchur.check ts || exactCheck ts

def scale (p : ℚ) : Terms n → Terms n
  | [] => []
  | (q,k)::rest => (p*q,k)::scale p rest

structure Item (n : Nat) where
  terms : Terms n
  bound : ℚ
  exactValue : Bool
  price : ℚ

def Item.allowed (i : Item n) : Bool := i.exactValue || decide ((0 : ℚ) ≤ i.price)

def paid : List (Item n) → Terms n
  | [] => []
  | i::rest => scale i.price i.terms++paid rest

def cost : List (Item n) → ℚ
  | [] => 0
  | i::rest => i.price*i.bound+cost rest

def budgetCheck (obj : Terms n) (items : List (Item n)) (floor : ℚ) : Bool :=
  items.all Item.allowed && decide (cost items<floor) && check (paid items++scale (-1) obj)

noncomputable section

private def pack (z : Fin n → Point) : Fin (n+n) → ℝ :=
  Fin.addCases (fun i => (z i).1) (fun i => (z i).2)

private theorem basis_dot (k : Fin (n+n)) (u : Fin (n+n) → ℝ) :
    Energy.Graph.JointQuadraticForm.dot (basis k) u=u k := by
  unfold Energy.Graph.JointQuadraticForm.dot basis
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem diff_dot (k h : Fin (n+n)) (u : Fin (n+n) → ℝ) :
    Energy.Graph.JointQuadraticForm.dot (diff k h) u=u k-u h := by
  simp only [Energy.Graph.JointQuadraticForm.dot,diff,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  exact congrArg₂ (·-·) (basis_dot k u) (basis_dot h u)

private theorem Atom.form_eval (k : Atom n) (z : Fin n → Point) :
    qEval (Atom.form k) (pack z)=k.eval z := by
  have left (a : Fin n) : pack z (Fin.castAdd n a) = (z a).1 := Fin.addCases_left a
  have right (a : Fin n) : pack z (Fin.natAdd n a) = (z a).2 := Fin.addCases_right a
  cases k with
  | norm a =>
    unfold Atom.form
    rw [eval_add, eval_outer_self, eval_outer_self]
    simp only [basis_dot, left, right, Atom.eval, sqNorm]
  | rod a b =>
    unfold Atom.form
    rw [eval_add, eval_outer_self, eval_outer_self]
    simp only [diff_dot, left, right, Atom.eval, sqDist]
  | cross a b =>
    unfold Atom.form
    rw [eval_sub, eval_symOuter, eval_symOuter]
    simp only [basis_dot, left, right, Atom.eval, Geometry.Basic.cross]

private theorem form_eval (ts : Terms n) (z : Fin n → Point) :
    qEval (form ts) (pack z)=eval z ts := by
  induction ts with
  | nil => simp [form,eval,qEval]
  | cons t ts ih =>
    rcases t with ⟨p,k⟩
    change qEval (fun i j => p*Atom.form k i j+form ts i j) (pack z)=_
    rw [eval_add,eval_smul,Atom.form_eval,ih]
    rfl

theorem check_sound (ts : Terms n) (h : check ts=true) (z : Fin n → Point) :
    0≤eval z ts := by
  rcases Bool.or_eq_true_iff.mp h with hfast | hexact
  · exact Energy.Schur.Exact.HermitianSchur.check_sound ts hfast z
  · change Energy.Graph.GramDomination.check _ _=true at hexact
    simp only [Exact.Certificate.FiniteTable.materialize_get] at hexact
    exact (form_eval ts z) ▸ Energy.Graph.GramDomination.check_sound (form ts) (gram (form ts)) hexact (pack z)

theorem eval_append (z : Fin n → Point) (u v : Terms n) :
    eval z (u++v)=eval z u+eval z v := by
  induction u with
  | nil => simp [eval]
  | cons item rest ih =>
    rcases item with ⟨p,k⟩
    simp [eval,ih,add_assoc]

theorem eval_scale (z : Fin n → Point) (p : ℚ) (ts : Terms n) :
    eval z (scale p ts)=(p:ℝ)*eval z ts := by
  induction ts with
  | nil => simp [eval,scale]
  | cons item rest ih =>
    rcases item with ⟨w,k⟩
    simp only [scale,eval,ih,Rat.cast_mul]
    ring

def Item.Realized (z : Fin n → Point) (i : Item n) : Prop :=
  if i.exactValue then eval z i.terms=(i.bound:ℝ) else eval z i.terms≤(i.bound:ℝ)

theorem paid_bound (z : Fin n → Point) (xs : List (Item n))
    (allowed : xs.all Item.allowed=true) (actual : ∀ i∈xs,Item.Realized z i) :
    eval z (paid xs) ≤ (cost xs:ℝ) := by
  induction xs with
  | nil => simp [paid,eval,cost]
  | cons i rest ih =>
    have allParts := Bool.and_eq_true_iff.mp allowed
    have h := actual i (by simp)
    have tail := ih allParts.2 (fun j hj => actual j (List.mem_cons_of_mem i hj))
    have one : (i.price:ℝ)*eval z i.terms≤(i.price:ℝ)*(i.bound:ℝ) := by
      by_cases he : i.exactValue=true
      · simp only [Item.Realized,he,ite_true] at h
        rw [h]
      · have he' : i.exactValue=false := Bool.eq_false_iff.mpr he
        have hp : (0 : ℚ) ≤ i.price := by
          simpa only [Item.allowed,he',Bool.false_or,decide_eq_true_eq] using allParts.1
        simp only [Item.Realized,he',Bool.false_eq_true,ite_false] at h
        exact mul_le_mul_of_nonneg_left h (by exact_mod_cast hp)
    rw [paid,eval_append,eval_scale,cost,Rat.cast_add,Rat.cast_mul]
    exact add_le_add one tail

theorem budget_sound (obj : Terms n) (items : List (Item n)) (floor : ℚ)
    (h : budgetCheck obj items floor=true) (z : Fin n → Point)
    (actual : ∀ i∈items,Item.Realized z i) : eval z obj<(floor:ℝ) := by
  have hh := Bool.and_eq_true_iff.mp h
  have hc := Bool.and_eq_true_iff.mp hh.1
  have cR : (cost items:ℝ)<(floor:ℝ) := by exact_mod_cast (of_decide_eq_true hc.2 : cost items<floor)
  have hp := check_sound _ hh.2 z
  rw [eval_append,eval_scale,Rat.cast_neg,Rat.cast_one] at hp
  linarith only [paid_bound z items hc.1 actual,hp,cR]

end
end DiskCovering.N25.Lower.Classification.B14OrientedForm
