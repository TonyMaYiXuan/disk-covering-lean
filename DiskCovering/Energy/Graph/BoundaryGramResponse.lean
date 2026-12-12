module

public import DiskCovering.Energy.Graph.BoundaryGram

@[expose] public section

/-!
# Exact Gram certificates for a common signed response

The difference of the two graph Laplacians is checked as a sum of
nonnegative rational rank-one forms. Each factor has zero coordinate sum.
Consequently the energy difference is a sum of squared norms, for the same
arbitrary planar positions of all original vertices. Unit-circle or
harmonicity assumptions are unnecessary here.

An exact LDL decomposition supplies the factors as its positive diagonal
entries and corresponding columns. The checker verifies the entire
identity; no claim about a numerical eigensolver is used.
-/

namespace DiskCovering.Energy.Graph.BoundaryGramResponse
open Geometry.Basic (sqNorm sqNorm_nonneg)

open scoped BigOperators

abbrev QMatrix (n : Nat) := Fin n → Fin n → ℚ

structure GramRow where
  weight : ℚ
  vector : Array ℚ
  deriving Repr, DecidableEq

def GramRow.at {n : Nat} (g : GramRow) (i : Fin n) : ℚ := g.vector.getD i.val 0

structure Certificate where
  factors : Array GramRow
  deriving Repr, DecidableEq

def kernel {n : Nat} (c : Certificate) (i j : Fin n) : ℚ :=
  ∑ g : Fin c.factors.size, c.factors[g].weight *
    c.factors[g].at i * c.factors[g].at j

/-- This definition also handles diagonal entries: loops have zero
energy and cancel between the row total and the diagonal subtraction. -/
def laplacian {n : Nat} (W : QMatrix n) (i j : Fin n) : ℚ :=
  (if i = j then ∑ k, W i k else 0) - W i j

def check {n : Nat} (upper lower : QMatrix n) (c : Certificate) : Bool :=
  decide ((∀ i j, upper i j = upper j i) ∧
    (∀ i j, lower i j = lower j i) ∧
    (∀ g : Fin c.factors.size, 0 ≤ c.factors[g].weight ∧
      c.factors[g].vector.size = n ∧ (∑ i : Fin n, c.factors[g].at i) = 0) ∧
    ∀ i j, laplacian upper i j - laplacian lower i j = kernel c i j)

noncomputable section

variable {V : Type*} [Fintype V]

private theorem double_product (f g : V → ℝ) :
    (∑ i, ∑ j, f i * g j) = (∑ i, f i) * (∑ j, g j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- The zero-sum Gram identity is valid at arbitrary points. It is
separate from the unit-circle identity, which has a nonzero known cost. -/
theorem zero_sum_pair_identity (a : V → ℝ) (z : V → Point)
    (ha : (∑ i, a i) = 0) :
    (∑ i, ∑ j, a i * a j * sqDist (z i) (z j)) =
      -2 * sqNorm (DiskCovering.Energy.Graph.BoundaryGram.barycenter a z) := by
  have hd (i j : V) :
      a i * a j * sqDist (z i) (z j) =
        (a i * sqNorm (z i)) * a j + a i * (a j * sqNorm (z j)) -
          2 * ((a i * (z i).1) * (a j * (z j).1)) -
          2 * ((a i * (z i).2) * (a j * (z j).2)) := by
    unfold sqDist sqNorm
    ring
  calc
    _ = (∑ i, ∑ j, (a i * sqNorm (z i)) * a j) +
        (∑ i, ∑ j, a i * (a j * sqNorm (z j))) -
        2 * (∑ i, ∑ j, (a i * (z i).1) * (a j * (z j).1)) -
        2 * (∑ i, ∑ j, (a i * (z i).2) * (a j * (z j).2)) := by
      simp_rw [hd,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
    _ = _ := by
      simp only [double_product,ha,sqNorm,DiskCovering.Energy.Graph.BoundaryGram.barycenter]
      ring

theorem zero_sum_energy (a : V → ℝ) (z : V → Point)
    (ha : (∑ i, a i) = 0) :
    networkEnergy (fun i j => -(a i * a j)) z =
      sqNorm (DiskCovering.Energy.Graph.BoundaryGram.barycenter a z) := by
  simp only [networkEnergy,neg_mul,Finset.sum_neg_distrib]
  rw [zero_sum_pair_identity a z ha]
  ring

theorem energy_sum {K : Type*} [Fintype K]
    (W : K → V → V → ℝ) (weight : K → ℝ) (z : V → Point) :
    networkEnergy (fun i j => ∑ k, weight k * W k i j) z =
      ∑ k, weight k * networkEnergy (W k) z := by
  have hswap :
      (∑ i, ∑ j, ∑ k, weight k * W k i j * sqDist (z i) (z j)) =
        ∑ k, weight k * (∑ i, ∑ j, W k i j * sqDist (z i) (z j)) := by
    calc
      _ = ∑ i, ∑ k, ∑ j, weight k * W k i j * sqDist (z i) (z j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, weight k * W k i j * sqDist (z i) (z j) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  unfold networkEnergy
  simp only [Finset.sum_mul]
  rw [hswap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem zero_sum_family_nonneg {K : Type*} [Fintype K]
    (a : K → V → ℝ) (weight : K → ℝ) (z : V → Point)
    (hw : ∀ k, 0 ≤ weight k) (ha : ∀ k, (∑ i, a k i) = 0) :
    0 ≤ networkEnergy (fun i j => ∑ k, weight k * (-(a k i * a k j))) z := by
  rw [energy_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [zero_sum_energy (a k) z (ha k)]
  exact mul_nonneg (hw k) (sqNorm_nonneg _)

theorem energy_sub (A B : V → V → ℝ) (z : V → Point) :
    networkEnergy (fun i j => A i j - B i j) z =
      networkEnergy A z - networkEnergy B z := by
  simp only [networkEnergy,sub_mul,Finset.sum_sub_distrib]
  ring

/-- A complete rational factor check gives a continuous energy inequality
for every assignment of the same original vertices to the plane. -/
theorem check_sound {n : Nat} (upper lower : QMatrix n) (c : Certificate)
    (hcheck : check upper lower c = true) (z : Fin n → Point) :
    networkEnergy (fun i j => (lower i j : ℝ)) z ≤
      networkEnergy (fun i j => (upper i j : ℝ)) z := by
  have hc : (∀ i j, upper i j = upper j i) ∧
      (∀ i j, lower i j = lower j i) ∧
      (∀ g : Fin c.factors.size, 0 ≤ c.factors[g].weight ∧
        c.factors[g].vector.size = n ∧ (∑ i : Fin n, c.factors[g].at i) = 0) ∧
      ∀ i j, laplacian upper i j - laplacian lower i j = kernel c i j :=
    of_decide_eq_true hcheck
  let a : Fin c.factors.size → Fin n → ℝ :=
    fun g i => (c.factors[g].at i : ℝ)
  let weight : Fin c.factors.size → ℝ := fun g => (c.factors[g].weight : ℝ)
  have hweight (g : Fin c.factors.size) : 0 ≤ weight g := by
    change (0 : ℝ) ≤ (c.factors[g].weight : ℝ)
    exact_mod_cast (hc.2.2.1 g).1
  have hzero (g : Fin c.factors.size) : (∑ i : Fin n, a g i) = 0 := by
    change (∑ i : Fin n, (c.factors[g].at i : ℝ)) = 0
    exact_mod_cast (hc.2.2.1 g).2.2
  have hoff (i j : Fin n) (hij : i ≠ j) :
      (upper i j : ℝ) - (lower i j : ℝ) =
        ∑ g : Fin c.factors.size, weight g * (-(a g i * a g j)) := by
    have hrat := hc.2.2.2 i j
    simp only [laplacian,hij,ite_false,zero_sub] at hrat
    have hh : upper i j - lower i j = -kernel c i j := by linarith
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) hh
    simp only [Rat.cast_sub,Rat.cast_neg,kernel,Rat.cast_sum,Rat.cast_mul] at hcast
    rw [hcast,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro g _
    dsimp [a,weight]
    ring
  have hid : networkEnergy (fun i j => (upper i j : ℝ)-(lower i j : ℝ)) z =
      networkEnergy (fun i j => ∑ g : Fin c.factors.size,
        weight g * (-(a g i * a g j))) z := by
    unfold networkEnergy
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp [sqDist]
    · exact congrArg (fun w : ℝ => w * sqDist (z i) (z j)) (hoff i j hij)
  have hn := zero_sum_family_nonneg a weight z hweight hzero
  rw [← hid,energy_sub] at hn
  exact sub_nonneg.mp hn

end

end DiskCovering.Energy.Graph.BoundaryGramResponse
