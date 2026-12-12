module

public import DiskCovering.Energy.Graph.RoundedSchur
public import DiskCovering.Energy.Graph.BoundaryGramResponse

@[expose] public section

/-!
# Common responses for patches with shared actual vertices

A patch certificate eliminates its own free vertices and weakens the
resulting conductances.  Several combinatorial completions can use the
same lower response and a common cost bound.  Its conclusion holds for
the same actual point assignment, so responses can be added after mapping
all retained vertices to their original global identities.

The discrete gate checks symmetry, zero diagonal, every positive pivot,
entrywise weakening, and the original total conductance budget.  Actual
rod length bounds remain explicit geometric premises.  No collection of
template names is asserted to exhaust a geometric family here.
-/

namespace DiskCovering.N23.Lower.Energy.PatchSchurResponse
open DiskCovering.Energy.Graph (networkEnergy)

open scoped BigOperators
open DiskCovering.Energy.Graph.RoundedSchur

/-- `cost` is an upper bound for the sum of original undirected weights.
All four matrices refer to the same original local vertex set. -/
structure Certificate (n : Nat) where
  input : Matrix n
  pivots : List (Fin n)
  output : Matrix n
  lower : Matrix n
  cost : Nat

/-- A pure finite check.  It deliberately does not contain real points or
any geometric assumption. -/
def check {n : Nat} (c : Certificate n) : Bool :=
  decide (WellFormed c.input ∧
    run c.pivots c.input = some c.output ∧
    (∀ i j, c.lower i j ≤ c.output i j) ∧
    (∑ i, ∑ j, c.input i j) ≤ 2 * c.cost)

/-- The original nonnegative rod network has the claimed energy budget.
Only nonzero original entries need an actual length bound. -/
theorem input_energy_le {n : Nat} (W : Matrix n) (cost : Nat)
    (z : Fin n → Point) (r : ℝ)
    (hbudget : (∑ i, ∑ j, W i j) ≤ 2 * cost)
    (hrod : ∀ i j, W i j ≠ 0 → sqDist (z i) (z j) ≤ r ^ 2) :
    networkEnergy (realMatrix W) z ≤ (cost : ℝ) * r ^ 2 := by
  have hterm (i j : Fin n) :
      (W i j : ℝ) * sqDist (z i) (z j) ≤ (W i j : ℝ) * r ^ 2 := by
    by_cases hzero : W i j = 0
    · simp [hzero]
    · exact mul_le_mul_of_nonneg_left (hrod i j hzero) (Nat.cast_nonneg _)
  have hsum :
      (∑ i, ∑ j, (W i j : ℝ) * sqDist (z i) (z j)) ≤
        ∑ i, ∑ j, (W i j : ℝ) * r ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hterm i j
  have hbudgetR : (∑ i, ∑ j, (W i j : ℝ)) ≤ 2 * (cost : ℝ) := by
    exact_mod_cast hbudget
  have hfactor : (∑ i, ∑ j, (W i j : ℝ) * r ^ 2) =
      (∑ i, ∑ j, (W i j : ℝ)) * r ^ 2 := by
    simp_rw [Finset.sum_mul]
  have hscaled := mul_le_mul_of_nonneg_right hbudgetR (sq_nonneg r)
  unfold networkEnergy realMatrix
  rw [hfactor] at hsum
  nlinarith

/-- A checked local response is valid for arbitrary positions of the
original vertices, including the original non-harmonic free vertices. -/
theorem check_sound {n : Nat} (c : Certificate n) (hcheck : check c = true)
    (z : Fin n → Point) (r : ℝ)
    (hrod : ∀ i j, c.input i j ≠ 0 → sqDist (z i) (z j) ≤ r ^ 2) :
    networkEnergy (realMatrix c.lower) z ≤ (c.cost : ℝ) * r ^ 2 := by
  have h : WellFormed c.input ∧
      run c.pivots c.input = some c.output ∧
      (∀ i j, c.lower i j ≤ c.output i j) ∧
      (∑ i, ∑ j, c.input i j) ≤ 2 * c.cost :=
    of_decide_eq_true hcheck
  rcases h with ⟨hW, hrun, hlower, hbudget⟩
  exact (response_energy_le c.pivots c.input c.output c.lower
    hW hrun hlower z).trans (input_energy_le c.input c.cost z r hbudget hrod)

/-- One common lower response covers every checked completion in the
family; the actual completion is selected only after the finite proof. -/
theorem common_response_le {n : Nat} {T : Type*}
    (cert : T → Certificate n) (lower : Matrix n) (cost : Nat)
    (hcheck : ∀ t, check (cert t) = true)
    (hlower : ∀ t, (cert t).lower = lower)
    (hcost : ∀ t, (cert t).cost ≤ cost)
    (actual : T) (z : Fin n → Point) (r : ℝ)
    (hrod : ∀ i j, (cert actual).input i j ≠ 0 →
      sqDist (z i) (z j) ≤ r ^ 2) :
    networkEnergy (realMatrix lower) z ≤ (cost : ℝ) * r ^ 2 := by
  have h := check_sound (cert actual) (hcheck actual) z r hrod
  rw [hlower actual] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcost actual) (sq_nonneg r)

/-- A response depends only on the endpoints of its nonzero entries.
Thus eliminated coordinates need no independently chosen replacement. -/
theorem response_eq_of_agree {n : Nat} (W : Matrix n)
    (z z' : Fin n → Point)
    (h : ∀ i j, W i j ≠ 0 → z i = z' i ∧ z j = z' j) :
    networkEnergy (realMatrix W) z = networkEnergy (realMatrix W) z' := by
  unfold networkEnergy realMatrix
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hzero : W i j = 0
  · simp [hzero]
  · obtain ⟨hi, hj⟩ := h i j hzero
    rw [hi, hj]

/-- Patch energies can be added with a single global point assignment.
The maps are allowed to share retained vertices.  No independence or
disjointness of those shared coordinates is assumed.  A repeated original
rod is also sound if its conductance is included in each local cost. -/
theorem sum_checked_responses_le {P V : Type*} [Fintype P]
    (n : P → Nat) (cert : ∀ p, Certificate (n p))
    (hcheck : ∀ p, check (cert p) = true)
    (vertex : ∀ p, Fin (n p) → V) (z : V → Point) (r : ℝ)
    (hrod : ∀ p i j, (cert p).input i j ≠ 0 →
      sqDist (z (vertex p i)) (z (vertex p j)) ≤ r ^ 2) :
    (∑ p, networkEnergy (realMatrix (cert p).lower) (fun i => z (vertex p i))) ≤
      (∑ p, ((cert p).cost : ℝ)) * r ^ 2 := by
  calc
    _ ≤ ∑ p, ((cert p).cost : ℝ) * r ^ 2 := by
      apply Finset.sum_le_sum
      intro p _
      exact check_sound (cert p) (hcheck p) (fun i => z (vertex p i)) r (hrod p)
    _ = _ := by rw [Finset.sum_mul]

/-- A rational signed lower response, with a Gram certificate comparing it
to the original nonnegative rods.  The lower conductances may have either
sign; the rod budget is imposed only on `upper`. -/
structure GramCertificate (n : Nat) where
  upper : DiskCovering.Energy.Graph.BoundaryGramResponse.QMatrix n
  lower : DiskCovering.Energy.Graph.BoundaryGramResponse.QMatrix n
  gram : DiskCovering.Energy.Graph.BoundaryGramResponse.Certificate
  cost : ℚ

def gramCheck {n : Nat} (c : GramCertificate n) : Bool :=
  DiskCovering.Energy.Graph.BoundaryGramResponse.check c.upper c.lower c.gram &&
    decide ((∀ i j, 0 ≤ c.upper i j) ∧
      (∑ i, ∑ j, c.upper i j) ≤ 2 * c.cost)

theorem rational_input_energy_le {n : Nat}
    (W : DiskCovering.Energy.Graph.BoundaryGramResponse.QMatrix n) (cost : ℚ)
    (z : Fin n → Point) (r : ℝ)
    (hnonneg : ∀ i j, 0 ≤ W i j)
    (hbudget : (∑ i, ∑ j, W i j) ≤ 2 * cost)
    (hrod : ∀ i j, W i j ≠ 0 → sqDist (z i) (z j) ≤ r ^ 2) :
    networkEnergy (fun i j => (W i j : ℝ)) z ≤ (cost : ℝ) * r ^ 2 := by
  have hterm (i j : Fin n) :
      (W i j : ℝ) * sqDist (z i) (z j) ≤ (W i j : ℝ) * r ^ 2 := by
    by_cases hzero : W i j = 0
    · simp [hzero]
    · exact mul_le_mul_of_nonneg_left (hrod i j hzero) (by exact_mod_cast hnonneg i j)
  have hsum :
      (∑ i, ∑ j, (W i j : ℝ) * sqDist (z i) (z j)) ≤
        ∑ i, ∑ j, (W i j : ℝ) * r ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hterm i j
  have hbudgetR : (∑ i, ∑ j, (W i j : ℝ)) ≤ 2 * (cost : ℝ) := by
    exact_mod_cast hbudget
  have hfactor : (∑ i, ∑ j, (W i j : ℝ) * r ^ 2) =
      (∑ i, ∑ j, (W i j : ℝ)) * r ^ 2 := by
    simp_rw [Finset.sum_mul]
  have hscaled := mul_le_mul_of_nonneg_right hbudgetR (sq_nonneg r)
  unfold networkEnergy
  rw [hfactor] at hsum
  nlinarith

/-- Complete local energy bound from a finite Gram check and the original
rod bounds.  No sign restriction is placed on the common lower response. -/
theorem gramCheck_sound {n : Nat} (c : GramCertificate n)
    (hcheck : gramCheck c = true) (z : Fin n → Point) (r : ℝ)
    (hrod : ∀ i j, c.upper i j ≠ 0 → sqDist (z i) (z j) ≤ r ^ 2) :
    networkEnergy (fun i j => (c.lower i j : ℝ)) z ≤ (c.cost : ℝ) * r ^ 2 := by
  obtain ⟨hgram, hbudget⟩ := Bool.and_eq_true_iff.mp hcheck
  have hfinite : (∀ i j, 0 ≤ c.upper i j) ∧
      (∑ i, ∑ j, c.upper i j) ≤ 2 * c.cost := of_decide_eq_true hbudget
  exact (DiskCovering.Energy.Graph.BoundaryGramResponse.check_sound c.upper c.lower c.gram hgram z).trans
    (rational_input_energy_le c.upper c.cost z r hfinite.1 hfinite.2 hrod)

/-- Signed common patch responses still add on one global point assignment.
The original nonnegative budgets are what bound the sum from above. -/
theorem sum_gram_responses_le {P V : Type*} [Fintype P]
    (n : P → Nat) (cert : ∀ p, GramCertificate (n p))
    (hcheck : ∀ p, gramCheck (cert p) = true)
    (vertex : ∀ p, Fin (n p) → V) (z : V → Point) (r : ℝ)
    (hrod : ∀ p i j, (cert p).upper i j ≠ 0 →
      sqDist (z (vertex p i)) (z (vertex p j)) ≤ r ^ 2) :
    (∑ p, networkEnergy (fun i j => ((cert p).lower i j : ℝ))
      (fun i => z (vertex p i))) ≤
      (∑ p, ((cert p).cost : ℝ)) * r ^ 2 := by
  calc
    _ ≤ ∑ p, ((cert p).cost : ℝ) * r ^ 2 := by
      apply Finset.sum_le_sum
      intro p _
      exact gramCheck_sound (cert p) (hcheck p) (fun i => z (vertex p i)) r (hrod p)
    _ = _ := by rw [Finset.sum_mul]

end DiskCovering.N23.Lower.Energy.PatchSchurResponse
