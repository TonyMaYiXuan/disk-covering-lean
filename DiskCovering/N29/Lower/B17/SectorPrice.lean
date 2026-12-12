module

public import DiskCovering.N29.Lower.B17.SectorSupport

@[expose] public section

/-! A weighted sum of actual two-point linear inequalities. The residual
in each Cartesian coordinate is paid on the original unit-disk box. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector
open scoped BigOperators

structure Line where
  i : Fin 85
  j : Fin 85
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  upper : ℚ
  weight : Nat
  deriving Inhabited, Repr

def cx (s : Line) (i : Fin 85) : ℚ :=
  (if i=s.i then s.a else 0)+(if i=s.j then s.c else 0)

def cy (s : Line) (i : Fin 85) : ℚ :=
  (if i=s.i then s.b else 0)+(if i=s.j then s.d else 0)

def sx (rows : Array Line) (i : Fin 85) : ℚ :=
  ∑ j : Fin rows.size, (rows[j].weight : ℚ)*cx rows[j] i

def sy (rows : Array Line) (i : Fin 85) : ℚ :=
  ∑ j : Fin rows.size, (rows[j].weight : ℚ)*cy rows[j] i

def price (rows : Array Line) : ℚ := ∑ j : Fin rows.size, (rows[j].weight : ℚ)*rows[j].upper

def paid (rows : Array Line) : Bool := decide
  (price rows + 2*(∑ i : Fin 85, (|sx rows i| + |sy rows i|)) < 0)

def satisfies (s : Line) (p : Fin 85 → Point) : Prop :=
  (s.a : ℝ)*(p s.i).1+(s.b : ℝ)*(p s.i).2+(s.c : ℝ)*(p s.j).1+(s.d : ℝ)*(p s.j).2 ≤ s.upper

private theorem row_contraction (s : Line) (p : Fin 85 → Point) :
    (∑ i : Fin 85, ((cx s i : ℝ)*(p i).1 + (cy s i : ℝ)*(p i).2)) =
    (s.a : ℝ)*(p s.i).1+(s.b : ℝ)*(p s.i).2+(s.c : ℝ)*(p s.j).1+(s.d : ℝ)*(p s.j).2 := by
  have at_site (j : Fin 85) (a : ℚ) (f : Fin 85 → ℝ) :
      (∑ i : Fin 85, ((if i=j then a else 0 : ℚ) : ℝ)*f i) = (a : ℝ)*f j := by
    calc
      _ = ∑ i : Fin 85, (if i=j then (a : ℝ)*f i else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=j <;> simp [h]
      _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [cx, cy, Rat.cast_add, add_mul, Finset.sum_add_distrib, at_site]
  ring

theorem priced_contradiction (rows : Array Line) (p : Fin 85 → Point) (ok : paid rows = true)
    (bound : ∀ i, |(p i).1| ≤ 2 ∧ |(p i).2| ≤ 2)
    (each : ∀ j : Fin rows.size, satisfies rows[j] p) : False := by
  have ub : (∑ i : Fin 85, ((sx rows i : ℝ)*(p i).1 + (sy rows i : ℝ)*(p i).2)) ≤ (price rows : ℝ) := by
    calc
      _ = ∑ j : Fin rows.size, (rows[j].weight : ℝ)*
          (∑ i : Fin 85, ((cx rows[j] i : ℝ)*(p i).1 + (cy rows[j] i : ℝ)*(p i).2)) := by
        simp only [sx,sy,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Finset.sum_mul,Finset.mul_sum]
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ j : Fin rows.size, (rows[j].weight : ℝ)*(rows[j].upper : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [row_contraction]
        exact mul_le_mul_of_nonneg_left (each j) (by positivity)
      _ = _ := by simp [price]
  have coord (a x : ℝ) (h : |x| ≤ 2) : -(2*|a|) ≤ a*x := by
    have b : |a*x| ≤ 2*|a| := by
      rw [abs_mul,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    exact (abs_le.mp b).1
  have lb := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 85))) (fun i _ =>
    add_le_add (coord (sx rows i) (p i).1 (bound i).1) (coord (sy rows i) (p i).2 (bound i).2))
  have guard : (price rows : ℝ) + 2*(∑ i : Fin 85, (|(sx rows i : ℝ)| + |(sy rows i : ℝ)|)) < 0 := by
    exact_mod_cast (of_decide_eq_true ok : price rows + 2*(∑ i : Fin 85, (|sx rows i| + |sy rows i|)) < 0)
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at lb guard ub
  linarith only [lb, guard, ub]

end DiskCovering.N29.Lower.B17.B17Unit22.Sector
