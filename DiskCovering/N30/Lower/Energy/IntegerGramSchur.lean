module

public import DiskCovering.Energy.Graph.IntegerGramSound
public import DiskCovering.Energy.Graph.PhysicalGramSound
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Graph.IntegerGramSound
meta import DiskCovering.Energy.Graph.PhysicalGramSound
meta import DiskCovering.Energy.Schur.HermitianSchur
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N30.Lower.Energy.IntegerGramSchur
open Geometry.Basic (cross sqNorm)

open scoped BigOperators
open Energy.Graph.IntegerGram

/-- Certify nonnegativity of an arbitrary `IntegerGram.Form d` via C-accelerated
exact symmetric integer Schur elimination (`HermitianSchur.checkSymmetricInt`),
eliminating all serialized Cholesky column witnesses (`cols` / `bits`). -/
def checkForm {d : Nat} (scaleMul : Nat) (s : Form d) : Bool :=
  let tab := table s
  let sc : Int := (scaleMul : Int)
  let mat : Fin d → Fin d → Int := fun i j =>
    sc * (tab.getD (address (i, j)) 0 + tab.getD (address (j, i)) 0)
  decide (0 < scaleMul) && Energy.Schur.Exact.HermitianSchur.checkSymmetricInt mat

private theorem value_swap {d : Nat} (s : Form d) (x : Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, (coefficient s j i : ℝ) * x i * x j) = value s x := by
  rw [Finset.sum_comm]
  have heq : (∑ i : Fin d, ∑ j : Fin d, (coefficient s i j : ℝ) * x j * x i) =
      ∑ i : Fin d, ∑ j : Fin d, (coefficient s i j : ℝ) * x i * x j := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [heq, ← value_eq_quad]
  rfl

theorem checkForm_sound {d : Nat} (scaleMul : Nat) (s : Form d)
    (h : checkForm scaleMul s = true) (x : Fin d → ℝ) : 0 ≤ value s x := by
  unfold checkForm at h
  obtain ⟨hpos, hschur⟩ := Bool.and_eq_true_iff.mp h
  have hsc_pos : (0 : ℝ) < (scaleMul : ℝ) := by exact_mod_cast (of_decide_eq_true hpos : 0 < scaleMul)
  have hnonneg := Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound _ hschur x
  have hsum_eq :
      (∑ i : Fin d, ∑ j : Fin d,
        ((((scaleMul : Int) * ((table s).getD (address (i, j)) 0 +
          (table s).getD (address (j, i)) 0) : Int) : ℝ)) * x i * x j) =
      2 * (scaleMul : ℝ) * value s x := by
    have hsplit :
        (∑ i : Fin d, ∑ j : Fin d,
          ((((scaleMul : Int) * ((table s).getD (address (i, j)) 0 +
            (table s).getD (address (j, i)) 0) : Int) : ℝ)) * x i * x j) =
        (scaleMul : ℝ) * ((∑ i : Fin d, ∑ j : Fin d, (coefficient s i j : ℝ) * x i * x j) +
          (∑ i : Fin d, ∑ j : Fin d, (coefficient s j i : ℝ) * x i * x j)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [table_read, table_read]
      push_cast
      ring
    rw [hsplit]
    have h1 : (∑ i : Fin d, ∑ j : Fin d, (coefficient s i j : ℝ) * x i * x j) = value s x := by
      simpa [Energy.Graph.RationalGramRemainder.realQuad] using value_eq_quad s x
    rw [h1, value_swap s x]
    ring
  rw [hsum_eq] at hnonneg
  have h2pos : (0 : ℝ) < 2 * (scaleMul : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right (by linarith only [hnonneg]) h2pos

private theorem phys_rod_value {n : Nat} (r : Energy.Graph.Physical.Rod n) (z : Fin n → Point) :
    value (Energy.Graph.Physical.rod r) (Energy.Graph.Physical.coords z) = 4*(r.2 : ℝ)*sqDist (z r.1.1) (z r.1.2) := by
  simp only [Energy.Graph.Physical.rod, value_scale, value_append, value_outer, linear, Energy.Graph.Physical.dx, Energy.Graph.Physical.dy,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Energy.Graph.Physical.coords, Fin.addCases_left, Fin.addCases_right, sqDist]
  push_cast
  ring

private theorem phys_diagonal_value {n : Nat} (r : Energy.Graph.Physical.Price n) (z : Fin n → Point) :
    value (Energy.Graph.Physical.diagonal r) (Energy.Graph.Physical.coords z) = 4*(r.2 : ℝ)*sqNorm (z r.1) := by
  simp only [Energy.Graph.Physical.diagonal, value_scale, value_append, value_outer, linear, Energy.Graph.Physical.vx, Energy.Graph.Physical.vy,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Energy.Graph.Physical.coords, Fin.addCases_left, Fin.addCases_right, sqNorm]
  push_cast
  ring

private theorem phys_turn_value {n : Nat} (e : Energy.Graph.Physical.Edge n) (z : Fin n → Point) :
    value (Energy.Graph.Physical.turn e) (Energy.Graph.Physical.coords z) = 2*cross (z e.1) (z e.2) := by
  simp only [Energy.Graph.Physical.turn, value_scale, value_append, value_outer, linear, Energy.Graph.Physical.vx, Energy.Graph.Physical.vy,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Energy.Graph.Physical.coords, Fin.addCases_left, Fin.addCases_right, cross]
  push_cast
  ring

private theorem phys_rod_bound {n : Nat} (rs : List (Energy.Graph.Physical.Rod n)) (z : Fin n → Point) (r : ℝ)
    (h : ∀ e ∈ rs, sqDist (z e.1.1) (z e.1.2) ≤ r^2) :
    value (rs.flatMap Energy.Graph.Physical.rod) (Energy.Graph.Physical.coords z) ≤ 4*((rs.map Prod.snd).sum : Nat)*r^2 := by
  induction rs with
  | nil => simp [value]
  | cons a rest ih =>
    rw [List.flatMap_cons, value_append, phys_rod_value]
    have ha := mul_le_mul_of_nonneg_left (h a List.mem_cons_self)
      (show (0 : ℝ) ≤ 4*(a.2 : ℝ) by positivity)
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith

private theorem phys_diagonal_sum {n : Nat} (ps : List (Energy.Graph.Physical.Price n)) (z : Fin n → Point)
    (h : ∀ e ∈ ps, sqNorm (z e.1) = 1) :
    value (ps.flatMap Energy.Graph.Physical.diagonal) (Energy.Graph.Physical.coords z) = 4*((ps.map Prod.snd).sum : Int) := by
  induction ps with
  | nil => simp [value]
  | cons a rest ih =>
    rw [List.flatMap_cons, value_append, phys_diagonal_value, h a List.mem_cons_self,
      ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    simp [mul_add]

private theorem phys_turn_sum {n : Nat} (es : List (Energy.Graph.Physical.Edge n)) (z : Fin n → Point) :
    value (es.flatMap Energy.Graph.Physical.turn) (Energy.Graph.Physical.coords z) = 2*Energy.Graph.Physical.twiceArea es z := by
  induction es with
  | nil => simp [value, Energy.Graph.Physical.twiceArea]
  | cons a rest ih =>
    rw [List.flatMap_cons, value_append, phys_turn_value, ih]
    simp [Energy.Graph.Physical.twiceArea, mul_add]

/-- Drop-in replacement for `Physical.budget` using C-accelerated `checkForm`. -/
theorem physical_budget {n : Nat} (scaleMul : Nat) (s : Energy.Graph.Physical.System n)
    (h : checkForm scaleMul s.form = true) (z : Fin n → Point) (r : ℝ)
    (hrods : ∀ e ∈ s.rods, sqDist (z e.1.1) (z e.1.2) ≤ r^2)
    (hunit : ∀ e ∈ s.prices, sqNorm (z e.1) = 1) :
    (s.anchorPrice : ℝ)*(Energy.Graph.Physical.twiceArea s.anchors z / 2) ≤
      ((s.rods.map Prod.snd).sum : Nat)*r^2 + ((s.prices.map Prod.snd).sum : Int) +
      (s.shellPrice : ℝ)*(Energy.Graph.Physical.twiceArea s.shell z / 2) := by
  have hv := checkForm_sound scaleMul s.form h (Energy.Graph.Physical.coords z)
  simp only [Energy.Graph.Physical.System.form, value_append, value_scale, Int.cast_neg, Int.cast_natCast,
    phys_turn_sum, phys_diagonal_sum _ _ hunit] at hv
  have hr := phys_rod_bound s.rods z r hrods
  linarith

end DiskCovering.N30.Lower.Energy.IntegerGramSchur
