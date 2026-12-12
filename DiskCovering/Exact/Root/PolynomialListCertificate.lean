module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Bool.Basic

@[expose] public section

/-! Executable finite coefficient operations. The logical interpretation is a
Horner polynomial; finite list equality therefore certifies a polynomial
identity without compiling Mathlib's noncomputable polynomial operations. -/

namespace DiskCovering.Exact.Root.PolynomialListCertificate

open Polynomial

def add {R : Type*} [Add R] : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: add xs ys

def scale {R : Type*} [Mul R] (c : R) : List R → List R
  | [] => []
  | x :: xs => (c * x) :: scale c xs

def mul {R : Type*} [Semiring R] : List R → List R → List R
  | [], _ => []
  | x :: xs, ys => add (scale x ys) (0 :: mul xs ys)

noncomputable def denote {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | x :: xs => C x + X * denote xs

def coeffEq {R : Type*} [Zero R] [DecidableEq R] (xs ys : List R) : Bool :=
  decide (xs ++ List.replicate ys.length 0 =
    ys ++ List.replicate xs.length 0)

theorem denote_add {R : Type*} [CommSemiring R] (xs ys : List R) :
    denote (add xs ys) = denote xs + denote ys := by
  induction xs generalizing ys with
  | nil => simp [add, denote]
  | cons x xs ih =>
      cases ys with
      | nil => simp [add, denote]
      | cons y ys =>
          simp only [add, denote, ih, map_add]
          ring

theorem denote_scale {R : Type*} [CommSemiring R] (c : R) (xs : List R) :
    denote (scale c xs) = C c * denote xs := by
  induction xs with
  | nil => simp [scale, denote]
  | cons x xs ih =>
      simp only [scale, denote, ih, map_mul]
      ring

theorem denote_mul {R : Type*} [CommSemiring R] (xs ys : List R) :
    denote (mul xs ys) = denote xs * denote ys := by
  induction xs with
  | nil => simp [mul, denote]
  | cons x xs ih =>
      simp only [mul, denote_add, denote_scale, denote, ih, map_zero]
      ring

theorem denote_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (xs : List R) :
    (denote xs).map f = denote (xs.map f) := by
  induction xs with
  | nil => simp [denote]
  | cons x xs ih =>
      change (C x + X * denote xs).map f =
        C (f x) + X * denote (xs.map f)
      rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, map_X, ih]

theorem denote_append_zeros {R : Type*} [Semiring R]
    (xs : List R) (n : ℕ) :
    denote (xs ++ List.replicate n 0) = denote xs := by
  induction xs with
  | nil =>
      induction n with
      | zero => simp [denote]
      | succ n ih =>
          have hn : denote (List.replicate n (0 : R)) = 0 := by
            simpa [denote] using ih
          change C (0 : R) + X * denote (List.replicate n (0 : R)) = 0
          simp [hn]
  | cons x xs ih => simp [denote, ih]

theorem coeff_denote {R : Type*} [Semiring R] (xs : List R) (n : ℕ) :
    (denote xs).coeff n = xs[n]?.getD 0 := by
  induction xs generalizing n with
  | nil => simp [denote]
  | cons x xs ih =>
      cases n with
      | zero => simp [denote]
      | succ n =>
          rw [denote, coeff_add, coeff_C, ite_eq_right (Nat.succ_ne_zero n),
            zero_add, coeff_X_mul]
          exact ih n

theorem natDegree_denote_le {R : Type*} [Semiring R] (xs : List R) :
    (denote xs).natDegree ≤ xs.length - 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_denote]
  have hi : xs.length ≤ n := by omega
  simp [List.getElem?_eq_none hi]

theorem denote_monomial {R : Type*} [Semiring R] (n : ℕ) :
    denote (List.replicate n (0 : R) ++ [1]) = (X : R[X]) ^ n := by
  induction n with
  | zero => simp [denote]
  | succ n ih =>
      change C (0 : R) + X * denote (List.replicate n (0 : R) ++ [1]) =
        X ^ (n + 1)
      rw [ih, pow_succ]
      simp only [map_zero, zero_add, X_mul]

theorem coeffEq_sound {R : Type*} [CommSemiring R] [DecidableEq R]
    {xs ys : List R} (h : coeffEq xs ys = true) :
    denote xs = denote ys := by
  have heq : xs ++ List.replicate ys.length 0 =
      ys ++ List.replicate xs.length 0 := by
    apply Bool.of_decide_true
    simpa only [coeffEq] using h
  have hpoly := congrArg denote heq
  simpa only [denote_append_zeros] using hpoly

end DiskCovering.Exact.Root.PolynomialListCertificate
