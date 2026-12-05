module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw

@[expose] public section

/-!
Pure input language for the actual 148-equation certificate.  Indices are
ordinary naturals in the file format; the range test is a separate executable
check.  Constants, linear coefficients, and quadratic coefficients are all
integers.  No real-valued witness is stored in a certificate.
-/
namespace DiskCovering.N15.Root

structure Quadratic where
  constant : ℤ
  linear : List (ℤ × ℕ)
  quadratic : List (ℤ × ℕ × ℕ)
  deriving DecidableEq, Repr

namespace Quadratic

def check (n : ℕ) (p : Quadratic) : Bool :=
  p.linear.all (fun t => decide (t.2 < n)) &&
    p.quadratic.all (fun t => decide (t.2.1 < n) && decide (t.2.2 < n))

def eval {R : Type*} [CommRing R] (p : Quadratic) (z : ℕ → R) : R :=
  p.constant + (p.linear.map (fun t => (t.1 : R) * z t.2)).sum +
    (p.quadratic.map (fun t => (t.1 : R) * z t.2.1 * z t.2.2)).sum

/-- The directional derivative, expanded in the same sparse language. -/
def directional {R : Type*} [CommRing R]
    (p : Quadratic) (z v : ℕ → R) : R :=
  (p.linear.map (fun t => (t.1 : R) * v t.2)).sum +
    (p.quadratic.map (fun t =>
      (t.1 : R) * (v t.2.1 * z t.2.2 + z t.2.1 * v t.2.2))).sum

/-- The homogeneous degree-two part. -/
def second {R : Type*} [CommRing R] (p : Quadratic) (v : ℕ → R) : R :=
  (p.quadratic.map (fun t => (t.1 : R) * v t.2.1 * v t.2.2)).sum

private theorem sum_map_add {α R : Type*} [AddCommMonoid R]
    (l : List α) (f g : α → R) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl

/-- Exact quadratic Taylor identity; it has no differentiability premise. -/
theorem eval_add {R : Type*} [CommRing R]
    (p : Quadratic) (z v : ℕ → R) :
    p.eval (fun i => z i + v i) = p.eval z + p.directional z v + p.second v := by
  have hl : (p.linear.map (fun t => (t.1 : R) * (z t.2 + v t.2))).sum =
      (p.linear.map (fun t => (t.1 : R) * z t.2)).sum +
      (p.linear.map (fun t => (t.1 : R) * v t.2)).sum := by
    simp_rw [mul_add]
    exact sum_map_add _ _ _
  have hq : (p.quadratic.map (fun t =>
      (t.1 : R) * (z t.2.1 + v t.2.1) * (z t.2.2 + v t.2.2))).sum =
      (p.quadratic.map (fun t => (t.1 : R) * z t.2.1 * z t.2.2)).sum +
      (p.quadratic.map (fun t =>
        (t.1 : R) * (v t.2.1 * z t.2.2 + z t.2.1 * v t.2.2))).sum +
      (p.quadratic.map (fun t => (t.1 : R) * v t.2.1 * v t.2.2)).sum := by
    calc
      _ = (p.quadratic.map (fun t =>
          (t.1 : R) * z t.2.1 * z t.2.2 +
          (t.1 : R) * (v t.2.1 * z t.2.2 + z t.2.1 * v t.2.2) +
          (t.1 : R) * v t.2.1 * v t.2.2)).sum := by
            congr 1; apply List.map_congr_left; intro t ht; ring
      _ = _ := by rw [sum_map_add, sum_map_add]
  simp only [eval, directional, second]
  rw [hl, hq]
  ring

end Quadratic
end DiskCovering.N15.Root
