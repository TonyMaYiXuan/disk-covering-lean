module

public import DiskCovering.Energy.Graph.GraphSchurElimination
import DiskCovering.Exact.Certificate.FiniteTable
public import Mathlib.Tactic

@[expose] public section

/-!
Finite rational positive star-mesh elimination with complete continuous semantics.
The original network, pivot order and advertised lower network are explicit
inputs.  Every pivot is checked; no inverse, approximate response or external
success flag is trusted.  Arrays materialize each matrix before the next pivot.

Source proposal: no Lean execution in this authoring session.
-/

namespace DiskCovering.N22.Lower.Exact.RationalSchurCertificate
open Energy.Graph (edgeNetwork weightedEnergy)

open scoped BigOperators

abbrev Network (n : ℕ) := Fin n → Fin n → ℚ

structure Rod (n : ℕ) where
  source : Fin n
  target : Fin n
  weight : ℚ
  deriving DecidableEq

def ofRods {n e : ℕ} (rods : Fin e → Rod n) : Network n :=
  fun i j => ∑ k,
    if (rods k).source ≠ (rods k).target then
      (if (rods k).source=i ∧ (rods k).target=j then (rods k).weight else 0) +
      (if (rods k).source=j ∧ (rods k).target=i then (rods k).weight else 0)
    else 0

def materialize {n : ℕ} (W : Network n) : Network n :=
  let rows := Array.ofFn (fun i : Fin n => Array.ofFn (W i))
  fun i j =>
    (rows[i.val]'(by simp [rows]))[j.val]'(by simp [rows])

theorem materialize_eq {n : ℕ} (W : Network n) : materialize W = W := by
  funext i j
  simp [materialize]

def total {n : ℕ} (W : Network n) (p : Fin n) : ℚ := ∑ i, W p i

def eliminate {n : ℕ} (W : Network n) (p : Fin n) : Network n :=
  let degree := total W p
  materialize (fun i j =>
    if i=p ∨ j=p ∨ i=j then 0 else W i j + W i p * W p j / degree)

def good {n : ℕ} (W : Network n) : Bool :=
  decide (∀ i j, W i j = W j i) &&
  decide (∀ i, W i i = 0) && decide (∀ i j, 0 ≤ W i j)

def run {n : ℕ} (W : Network n) : List (Fin n) → Option (Network n)
  | [] => some W
  | p :: ps =>
      if good W && decide (0 < total W p) then run (eliminate W p) ps else none

def check {n : ℕ} (W : Network n) (pivots : List (Fin n))
    (lower : Network n) : Bool :=
  match run (materialize W) pivots with
  | none => false
  | some output => decide (∀ i j, lower i j ≤ output i j)

private abbrev Matrix (n : ℕ) := DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix ℚ n n

/-- Compute the pivot degree once and scale the pivot column once per row.
Zero entries of the pivot row or column leave the old entry unchanged. -/
private def eliminateMatrix {n : ℕ} (W : Matrix n) (p : Fin n) (degree : ℚ) :
    Matrix n :=
  let row := W.rows.get p
  let quotient := Vector.ofFn (fun i => W.get i p / degree)
  DiskCovering.Exact.Certificate.FiniteTable.materialize fun i j =>
    if i = p ∨ j = p ∨ i = j then 0
    else if quotient.get i = 0 ∨ row.get j = 0 then W.get i j
    else W.get i j + quotient.get i * row.get j

private theorem eliminateMatrix_eq {n : ℕ} (W : Matrix n) (p : Fin n) :
    (eliminateMatrix W p (total W.get p)).get =
      eliminate W.get p := by
  unfold eliminateMatrix eliminate
  rw [DiskCovering.Exact.Certificate.FiniteTable.materialize_get, materialize_eq]
  funext i j
  simp only [DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]
  by_cases h : i = p ∨ j = p ∨ i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, ← div_mul_eq_mul_div]
    change (if W.get i p / total W.get p = 0 ∨
        W.get p j = 0 then W.get i j
      else W.get i j + W.get i p / total W.get p * W.get p j) =
      W.get i j + W.get i p / total W.get p * W.get p j
    split_ifs with hz
    · rcases hz with hz | hz <;> simp [hz]
    · rfl

private def runMatrix {n : ℕ} (W : Matrix n) : List (Fin n) → Option (Matrix n)
  | [] => some W
  | p :: ps =>
      let degree := total W.get p
      if good W.get && decide (0 < degree) then
        runMatrix (eliminateMatrix W p degree) ps
      else none

private theorem runMatrix_eq {n : ℕ} (W : Matrix n) (pivots : List (Fin n)) :
    (runMatrix W pivots).map (·.get) = run W.get pivots := by
  induction pivots generalizing W with
  | nil => rfl
  | cons p ps ih =>
      simp only [runMatrix, run]
      split
      · rw [ih, eliminateMatrix_eq]
      · rfl

/-- The executable loop carries the evaluated matrix between pivots. -/
@[no_expose] def checkMaterialized {n : ℕ} (W : Network n) (pivots : List (Fin n))
    (lower : Network n) : Bool :=
  match runMatrix (DiskCovering.Exact.Certificate.FiniteTable.materialize W) pivots with
  | none => false
  | some output => decide (∀ i j, lower i j ≤ output.get i j)

@[csimp] theorem check_eq_materialized : @check = @checkMaterialized := by
  funext n W pivots lower
  have hr : (runMatrix (DiskCovering.Exact.Certificate.FiniteTable.materialize W) pivots).map (·.get) = run (materialize W) pivots := by
    rw [runMatrix_eq, DiskCovering.Exact.Certificate.FiniteTable.materialize_get, materialize_eq]
  unfold check checkMaterialized
  rw [← hr]
  cases runMatrix (DiskCovering.Exact.Certificate.FiniteTable.materialize W) pivots <;> rfl

noncomputable def realNetwork {n : ℕ} (W : Network n) : Fin n → Fin n → ℝ :=
  fun i j => (W i j : ℝ)

theorem ofRods_cast {n e : ℕ} (rods : Fin e → Rod n) :
    realNetwork (ofRods rods) = edgeNetwork
      (fun k => ((rods k).source, (rods k).target))
      (fun k => ((rods k).weight : ℝ)) := by
  funext i j
  unfold realNetwork ofRods edgeNetwork
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> norm_num [Rat.cast_add]

theorem energy_ofRods {n e : ℕ} (rods : Fin e → Rod n) (z : Fin n → Point) :
    Energy.Graph.networkEnergy (realNetwork (ofRods rods)) z = weightedEnergy
      (fun k => ((rods k).source, (rods k).target))
      (fun k => ((rods k).weight : ℝ)) z := by
  rw [ofRods_cast]
  exact Energy.Graph.networkEnergy_edgeNetwork _ _ _

theorem eliminate_cast {n : ℕ} (W : Network n) (p : Fin n) :
    realNetwork (eliminate W p) = Energy.Graph.schurEliminate (realNetwork W) p := by
  rw [eliminate, materialize_eq]
  funext i j
  by_cases h : i=p ∨ j=p ∨ i=j <;>
    simp [realNetwork, Energy.Graph.schurEliminate, Energy.Graph.networkTotal, total, h]

theorem step_sound {n : ℕ} (W : Network n) (p : Fin n)
    (hg : good W = true) (hp : 0 < total W p) (z : Fin n → Point) :
    Energy.Graph.networkEnergy (realNetwork (eliminate W p)) z ≤
      Energy.Graph.networkEnergy (realNetwork W) z := by
  have hw : ((∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0)) ∧
      (∀ i j, 0 ≤ W i j) := by
    simpa only [good, Bool.and_eq_true, decide_eq_true_eq] using hg
  rw [eliminate_cast]
  apply Energy.Graph.schurEliminate_energy_le
  · intro i j
    exact congrArg (fun q : ℚ => (q : ℝ)) (hw.1.1 i j)
  · intro i
    change (W i i : ℝ) = 0
    exact_mod_cast hw.1.2 i
  · intro i j
    change (0 : ℝ) ≤ (W i j : ℝ)
    exact_mod_cast hw.2 i j
  · change 0 < ∑ i, (W p i : ℝ)
    have h : (0 : ℝ) < (total W p : ℝ) := by exact_mod_cast hp
    simpa only [total, Rat.cast_sum] using h

theorem run_sound {n : ℕ} (pivots : List (Fin n)) (W output : Network n)
    (h : run W pivots = some output) (z : Fin n → Point) :
    Energy.Graph.networkEnergy (realNetwork output) z ≤
      Energy.Graph.networkEnergy (realNetwork W) z := by
  induction pivots generalizing W with
  | nil =>
      simp only [run, Option.some.injEq] at h
      subst output
      exact le_rfl
  | cons p ps ih =>
      by_cases hguard : (good W && decide (0 < total W p)) = true
      · have hs : good W = true ∧ 0 < total W p := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using hguard
        rw [run, ite_eq_left hguard] at h
        exact (ih (eliminate W p) h).trans (step_sound W p hs.1 hs.2 z)
      · rw [run, ite_eq_right hguard] at h
        contradiction

theorem networkEnergy_mono {n : ℕ} (A B : Network n)
    (h : ∀ i j, A i j ≤ B i j) (z : Fin n → Point) :
    Energy.Graph.networkEnergy (realNetwork A) z ≤
      Energy.Graph.networkEnergy (realNetwork B) z := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hentry : (A i j : ℝ) ≤ (B i j : ℝ) := by exact_mod_cast h i j
  exact mul_le_mul_of_nonneg_right hentry (by unfold sqDist; positivity)

/-- Every point in `z` remains the same physical vertex through all pivots.
The result holds for arbitrary real coordinates, not just the candidate. -/
theorem check_sound {n : ℕ} (W : Network n) (pivots : List (Fin n))
    (lower : Network n) (hcheck : check W pivots lower = true)
    (z : Fin n → Point) :
    Energy.Graph.networkEnergy (realNetwork lower) z ≤
      Energy.Graph.networkEnergy (realNetwork W) z := by
  cases hr : run W pivots with
  | none => simp [check, materialize_eq, hr] at hcheck
  | some output =>
      have hlo : ∀ i j, lower i j ≤ output i j := by
        simpa only [check, materialize_eq, hr, decide_eq_true_eq] using hcheck
      exact (networkEnergy_mono lower output hlo z).trans
        (run_sound pivots W output hr z)

end DiskCovering.N22.Lower.Exact.RationalSchurCertificate
