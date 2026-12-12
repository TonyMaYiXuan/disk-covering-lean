module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.Expressions
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace DiskCovering.N30.Upper.Polynomial

abbrev Term := ℚ × List Root.Coord
abbrev Terms := List Term

noncomputable def evalTerm (z : Root.VectorR) (t : Term) : ℝ := (t.1 : ℝ) * Root.product z t.2
noncomputable def evaluate (z : Root.VectorR) : Terms → ℝ
  | [] => 0
  | t :: ts => evalTerm z t + evaluate z ts

theorem product_list (z : Root.VectorR) (ks : List Root.Coord) :
    Root.product z ks = (ks.map z).prod := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [Root.product, ih]

def ordered (ks : List Root.Coord) := ks.mergeSort (fun a b => decide (a ≤ b))

theorem ordered_sound (z : Root.VectorR) (ks : List Root.Coord) :
    Root.product z (ordered ks) = Root.product z ks := by
  simp only [product_list]
  exact ((List.mergeSort_perm ks _).map z).prod_eq

def insert (t : Term) : Terms → Terms
  | [] => [t]
  | u :: us => if t.2 = u.2 then (t.1 + u.1, u.2) :: us else u :: insert t us

theorem insert_sound (z : Root.VectorR) (t : Term) (ts : Terms) :
    evaluate z (insert t ts) = evalTerm z t + evaluate z ts := by
  induction ts with
  | nil => simp [insert, evaluate]
  | cons u us ih =>
    by_cases h : t.2 = u.2
    · rw [insert, ite_eq_left h]
      simp only [evaluate, evalTerm, h, Rat.cast_add]
      ring
    · simp only [insert, ite_eq_right h, evaluate, ih]
      ring

def add : Terms → Terms → Terms
  | [], ys => ys
  | t :: ts, ys => insert t (add ts ys)

theorem add_sound (z : Root.VectorR) (xs ys : Terms) :
    evaluate z (add xs ys) = evaluate z xs + evaluate z ys := by
  induction xs with
  | nil => simp [add, evaluate]
  | cons x xs ih => rw [add, insert_sound, ih, evaluate]; ring

def timesTerm (t u : Term) : Term := (t.1*u.1, ordered (t.2++u.2))

theorem timesTerm_sound (z : Root.VectorR) (t u : Term) :
    evalTerm z (timesTerm t u) = evalTerm z t * evalTerm z u := by
  change ((t.1 * u.1 : ℚ) : ℝ) * Root.product z (ordered (t.2 ++ u.2)) =
    ((t.1 : ℝ) * Root.product z t.2) * ((u.1 : ℝ) * Root.product z u.2)
  rw [ordered_sound]
  simp only [product_list, List.map_append, List.prod_append, Rat.cast_mul]
  ring

def timesRow (x : Term) : Terms → Terms
  | [] => []
  | y :: ys => (timesTerm x y) :: timesRow x ys

theorem timesRow_sound (z : Root.VectorR) (x : Term) (ys : Terms) :
    evaluate z (timesRow x ys) = evalTerm z x * evaluate z ys := by
  induction ys with
  | nil => simp [timesRow,evaluate]
  | cons y ys ih => simp only [timesRow, evaluate, timesTerm_sound, ih]; ring

def multiply : Terms → Terms → Terms
  | [], _ => []
  | x :: xs, ys => add (timesRow x ys) (multiply xs ys)

theorem multiply_sound (z : Root.VectorR) (xs ys : Terms) :
    evaluate z (multiply xs ys) = evaluate z xs * evaluate z ys := by
  induction xs with
  | nil => simp [multiply, evaluate]
  | cons x xs ih => simp only [multiply, add_sound, timesRow_sound, evaluate, ih]; ring

def negate (xs : Terms) : Terms := xs.map fun t => (-t.1,t.2)

theorem negate_sound (z : Root.VectorR) (xs : Terms) :
    evaluate z (negate xs) = -evaluate z xs := by
  induction xs with
  | nil => simp [negate,evaluate]
  | cons x xs ih =>
    change evalTerm z (-x.1,x.2) + evaluate z (negate xs) = -(evalTerm z x + evaluate z xs)
    simp only [evalTerm, Rat.cast_neg, ih]
    ring

def terms : Formula → Terms
  | .rat q => [(q,[])]
  | .param i => [(1,[i])]
  | .minus a => negate (terms a)
  | .plus a b => add (terms a) (terms b)
  | .times a b => multiply (terms a) (terms b)
  | .recip _ => []

def isPolynomial : Formula → Bool
  | .recip _ => false
  | .plus a b | .times a b => isPolynomial a && isPolynomial b
  | .minus a => isPolynomial a
  | _ => true

theorem terms_sound (z : Root.VectorR) (a : Formula) (ha : isPolynomial a = true) :
    evaluate z (terms a) = a.val z := by
  induction a with
  | rat q => simp [terms,evaluate,evalTerm,Root.product,Formula.val]
  | param i => simp [terms,evaluate,evalTerm,Root.product,Formula.val]
  | minus a ha' => exact (negate_sound z _).trans (congrArg Neg.neg (ha' ha))
  | plus a b ha' hb' =>
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp ha
    exact (add_sound z _ _).trans (congrArg₂ (· + ·) (ha' hu) (hb' hv))
  | times a b ha' hb' =>
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp ha
    exact (multiply_sound z _ _).trans (congrArg₂ (· * ·) (ha' hu) (hb' hv))
  | recip _ _ => cases ha

def fromSource (ps : List Root.Monomial) : Terms := ps.map fun m => (m.coeff, ordered m.factors)

theorem fromSource_sound (z : Root.VectorR) (ps : List Root.Monomial) :
    evaluate z (fromSource ps) = Root.evalPoly z ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change evalTerm z ((p.coeff : ℚ), ordered p.factors) + evaluate z (fromSource ps) = _
    rw [evalTerm, ordered_sound, ih]
    simp only [Root.evalPoly, Rat.cast_intCast]

def relation (a b : Formula) (i : Root.Coord) : Bool :=
  isPolynomial a && isPolynomial b &&
    (add (terms a) (negate (multiply (terms b) (fromSource (Root.Inputs.polys i))))).all
      (fun t => decide (t.1=0))

theorem zero_eval (z : Root.VectorR) (ts : Terms)
    (h : ts.all (fun t => decide (t.1=0)) = true) : evaluate z ts = 0 := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
    have hx0 : x.1 = 0 := of_decide_eq_true hx
    simp only [evaluate, evalTerm, hx0, Rat.cast_zero, zero_mul, ih ht, add_zero]

theorem relation_sound {z : Root.VectorR} (hz : Root.IsRoot z) {a b : Formula}
    {i : Root.Coord} (hc : relation a b i = true) : a.val z = 0 := by
  obtain ⟨h,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have hf : Root.evalPoly z (Root.Inputs.polys i) = 0 := congrFun hz.2 i
  have hh := zero_eval z _ hc
  simpa only [add_sound, negate_sound, multiply_sound, terms_sound z a ha, fromSource_sound,
    hf, mul_zero, neg_zero, add_zero] using hh

def twoRelations (a b c : Formula) (i j : Root.Coord) : Bool :=
  isPolynomial a && isPolynomial b && isPolynomial c &&
    (add (terms a) (negate (add (multiply (terms b) (fromSource (Root.Inputs.polys i)))
      (multiply (terms c) (fromSource (Root.Inputs.polys j)))))).all
      (fun t => decide (t.1=0))

theorem twoRelations_sound {z : Root.VectorR} (hz : Root.IsRoot z) {a b c : Formula}
    {i j : Root.Coord} (hc : twoRelations a b c i j = true) : a.val z = 0 := by
  obtain ⟨hh,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hh,_⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨ha,_⟩ := Bool.and_eq_true_iff.mp hh
  have hi : Root.evalPoly z (Root.Inputs.polys i) = 0 := congrFun hz.2 i
  have hj : Root.evalPoly z (Root.Inputs.polys j) = 0 := congrFun hz.2 j
  have hh := zero_eval z _ hc
  simpa only [add_sound, negate_sound, multiply_sound, terms_sound z a ha, fromSource_sound,
    hi, hj, mul_zero, add_zero, neg_zero] using hh

def equal (a b : Formula) : Bool :=
  isPolynomial a && isPolynomial b &&
    (add (terms a) (negate (terms b))).all (fun t => decide (t.1=0))

theorem equal_sound (z : Root.VectorR) {a b : Formula} (hc : equal a b = true) :
    a.val z = b.val z := by
  obtain ⟨hh,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  have hh := zero_eval z _ hc
  apply sub_eq_zero.mp
  simpa only [add_sound, negate_sound, terms_sound z a ha, terms_sound z b hb, sub_eq_add_neg] using hh

end DiskCovering.N30.Upper.Polynomial
