module

public import DiskCovering.Energy.Graph.GraphSchurElimination
public import Mathlib.Tactic

@[expose] public section

/-!
# Conservative integer star--mesh elimination

Every conductance is a nonnegative integer.  A pivot replaces the exact
Schur increment by its integer quotient, rounded down.  This can only
decrease the energy of the same point assignment.  In particular, no
harmonicity, numerical inverse, or positive-definiteness oracle is used.

The logical matrix is a finite function. The executable version below
carries explicit arrays between stages; its binding theorem proves equality
to the logical reduction. A zero pivot is rejected.
-/

namespace DiskCovering.Energy.Graph.RoundedSchur

open scoped BigOperators

abbrev Matrix (n : Nat) := Fin n → Fin n → Nat

def WellFormed {n : Nat} (W : Matrix n) : Prop :=
  (∀ i j, W i j = W j i) ∧ ∀ i, W i i = 0

instance {n : Nat} (W : Matrix n) : Decidable (WellFormed W) := by
  unfold WellFormed
  infer_instance

def total {n : Nat} (W : Matrix n) (p : Fin n) : Nat := ∑ i, W p i

def eliminate {n : Nat} (W : Matrix n) (p : Fin n) : Matrix n :=
  fun i j => if i = p ∨ j = p ∨ i = j then 0
    else W i j + W i p * W p j / total W p

/-- Logical materialization. Native consumers use the explicit `Table`
runner below, so their stored state is data rather than a partial function. -/
def cache {n : Nat} (W : Matrix n) : Matrix n :=
  let a := Array.ofFn (fun i => Array.ofFn (W i))
  fun i j =>
    let row := a[i.val]'(by simp [a])
    row[j.val]'(by simp [row, a])

@[simp] theorem cache_eq {n : Nat} (W : Matrix n) : cache W = W := by
  funext i j
  simp [cache]

def run {n : Nat} : List (Fin n) → Matrix n → Option (Matrix n)
  | [], W => some W
  | p :: ps, W =>
      if 0 < total W p then run ps (cache (eliminate W p)) else none

/-- Wire indices are checked before constructing their finite indices.
No modulo conversion is used. -/
def runIndices {n : Nat} : List Nat → Matrix n → Option (Matrix n)
  | [], W => some W
  | p :: ps, W =>
      if hp : p < n then
        if 0 < total W ⟨p,hp⟩ then
          runIndices ps (cache (eliminate W ⟨p,hp⟩))
        else none
      else none

noncomputable def realMatrix {n : Nat} (W : Matrix n) : Fin n → Fin n → ℝ :=
  fun i j => (W i j : ℝ)

theorem eliminate_wellFormed {n : Nat} (W : Matrix n) (p : Fin n)
    (hW : WellFormed W) : WellFormed (eliminate W p) := by
  constructor
  · intro i j
    by_cases hi : i = p
    · subst i
      simp [eliminate]
    by_cases hj : j = p
    · subst j
      simp [eliminate]
    by_cases hij : i = j
    · subst j
      rfl
    simp [eliminate, hi, hj, hij, Ne.symm hij, hW.1 i j,
      hW.1 i p, hW.1 p j, Nat.mul_comm]
  · intro i
    simp [eliminate]

theorem floor_div_le (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hnat : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hreal : ((a / b : Nat) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast hnat
  exact (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).2 hreal

theorem networkEnergy_mono {V : Type*} [Fintype V]
    (A B : V → V → ℝ) (z : V → Point)
    (hAB : ∀ i j, A i j ≤ B i j) :
    networkEnergy A z ≤ networkEnergy B z := by
  unfold networkEnergy
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (hAB i j) (by unfold sqDist; positivity)

theorem eliminate_cast_le {n : Nat} (W : Matrix n) (p : Fin n)
    (hp : 0 < total W p) (i j : Fin n) :
    realMatrix (eliminate W p) i j ≤ schurEliminate (realMatrix W) p i j := by
  by_cases hz : i = p ∨ j = p ∨ i = j
  · simp [realMatrix, eliminate, schurEliminate, hz]
  · have hfloor := floor_div_le (W i p * W p j) (total W p) hp
    have htotal : networkTotal (realMatrix W) p = (total W p : ℝ) := by
      simp [networkTotal, total, realMatrix]
    simp only [realMatrix, eliminate, schurEliminate, hz, ite_false,
      Nat.cast_add, htotal]
    exact add_le_add_right (by simpa only [Nat.cast_mul] using hfloor) _

/-- One rounded pivot is sound for every assignment of the original
vertices to the plane.  The original free point is never replaced by an
independently chosen point. -/
theorem eliminate_energy_le {n : Nat} (W : Matrix n) (p : Fin n)
    (hW : WellFormed W) (hp : 0 < total W p) (z : Fin n → Point) :
    networkEnergy (realMatrix (eliminate W p)) z ≤
      networkEnergy (realMatrix W) z := by
  apply (networkEnergy_mono _ _ z (eliminate_cast_le W p hp)).trans
  apply schurEliminate_energy_le
  · intro i j
    simpa only [realMatrix] using congrArg (fun a : Nat => (a : ℝ)) (hW.1 i j)
  · intro i
    simp [realMatrix, hW.2 i]
  · intro i j
    exact Nat.cast_nonneg _
  · have hpR : (0 : ℝ) < (total W p : ℝ) := by exact_mod_cast hp
    simpa [networkTotal, total, realMatrix] using hpR

theorem run_sound {n : Nat} (ps : List (Fin n)) (W out : Matrix n)
    (hW : WellFormed W) (h : run ps W = some out) :
    WellFormed out ∧ ∀ z : Fin n → Point,
      networkEnergy (realMatrix out) z ≤ networkEnergy (realMatrix W) z := by
  induction ps generalizing W with
  | nil =>
      have he : W = out := Option.some.inj h
      subst out
      exact ⟨hW, fun _ => le_rfl⟩
  | cons p ps ih =>
      simp only [run] at h
      split_ifs at h with hp
      · have hnext : WellFormed (cache (eliminate W p)) := by
          simpa only [cache_eq] using eliminate_wellFormed W p hW
        obtain ⟨hout, henergy⟩ := ih (cache (eliminate W p)) hnext h
        refine ⟨hout, fun z => (henergy z).trans ?_⟩
        simpa only [cache_eq] using eliminate_energy_le W p hW hp z

/-- Entrywise weakening of the final response is also conservative. -/
theorem response_energy_le {n : Nat} (ps : List (Fin n)) (W out lower : Matrix n)
    (hW : WellFormed W) (h : run ps W = some out)
    (hlower : ∀ i j, lower i j ≤ out i j) (z : Fin n → Point) :
    networkEnergy (realMatrix lower) z ≤ networkEnergy (realMatrix W) z := by
  apply (networkEnergy_mono _ _ z ?_).trans ((run_sound ps W out hW h).2 z)
  intro i j
  exact Nat.cast_le.mpr (hlower i j)

theorem runIndices_sound {n : Nat} (ps : List Nat) (W out : Matrix n)
    (hW : WellFormed W) (h : runIndices ps W = some out) :
    WellFormed out ∧ ∀ z : Fin n → Point,
      networkEnergy (realMatrix out) z ≤ networkEnergy (realMatrix W) z := by
  induction ps generalizing W with
  | nil =>
      have he : W = out := Option.some.inj h
      subst out
      exact ⟨hW, fun _ => le_rfl⟩
  | cons p ps ih =>
      simp only [runIndices] at h
      split_ifs at h with hp ht
      · have hnext : WellFormed (cache (eliminate W ⟨p,hp⟩)) := by
          simpa only [cache_eq] using eliminate_wellFormed W ⟨p,hp⟩ hW
        obtain ⟨hout,henergy⟩ := ih _ hnext h
        refine ⟨hout,fun z => (henergy z).trans ?_⟩
        simpa only [cache_eq] using eliminate_energy_le W ⟨p,hp⟩ hW ht z

abbrev Table := Array (Array Nat)

def tableView {n : Nat} (t : Table) : Matrix n :=
  fun i j => (t.getD i.val #[]).getD j.val 0

def tableOfMatrix {n : Nat} (W : Matrix n) : Table :=
  Array.ofFn (fun i => Array.ofFn (W i))

theorem tableView_ofMatrix {n : Nat} (W : Matrix n) :
    tableView (tableOfMatrix W) = W := by
  funext i j
  simp [tableView,tableOfMatrix,Array.getD,i.isLt,j.isLt]

def runTable {n : Nat} : List (Fin n) → Table → Option Table
  | [], t => some t
  | p :: ps, t =>
      if 0 < total (tableView t) p then
        runTable ps (tableOfMatrix (eliminate (tableView t) p))
      else none

theorem runTable_binding {n : Nat} (ps : List (Fin n)) (t : Table) :
    (runTable ps t).map (tableView (n := n)) = run ps (tableView t) := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
      simp only [runTable,run]
      split_ifs with hp
      · simpa only [tableView_ofMatrix,cache_eq] using
          ih (tableOfMatrix (eliminate (tableView t) p))
      · rfl

def runFast {n : Nat} (ps : List (Fin n)) (W : Matrix n) : Option (Matrix n) :=
  (runTable ps (tableOfMatrix W)).map tableView

@[csimp] theorem run_eq_fast : @run = @runFast := by
  funext n ps W
  simp only [runFast,runTable_binding,tableView_ofMatrix]

/-- Every stage returns an array. A matrix view only reads this stored
array, and never recursively rebuilds a preceding Schur stage. -/
def runIndicesTable {n : Nat} : List Nat → Table → Option Table
  | [], t => some t
  | p :: ps, t =>
      if hp : p < n then
        if 0 < total (tableView t) ⟨p,hp⟩ then
          runIndicesTable (n := n) ps
            (tableOfMatrix (eliminate (tableView t) ⟨p,hp⟩))
        else none
      else none

theorem runIndicesTable_binding {n : Nat} (ps : List Nat) (t : Table) :
    (runIndicesTable (n := n) ps t).map (tableView (n := n)) =
      runIndices ps (tableView t) := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
      simp only [runIndicesTable,runIndices]
      split_ifs with hp ht
      · simpa only [tableView_ofMatrix,cache_eq] using
          ih (tableOfMatrix (eliminate (tableView t) ⟨p,hp⟩))
      · rfl
      · rfl

def runIndicesFast {n : Nat} (ps : List Nat) (W : Matrix n) : Option (Matrix n) :=
  (runIndicesTable (n := n) ps (tableOfMatrix W)).map tableView

@[csimp] theorem runIndices_eq_fast : @runIndices = @runIndicesFast := by
  funext n ps W
  simp only [runIndicesFast,runIndicesTable_binding,tableView_ofMatrix]

theorem runIndicesTable_sound {n : Nat} (ps : List Nat) (input out : Table)
    (hW : WellFormed (tableView (n := n) input))
    (h : runIndicesTable (n := n) ps input = some out) :
    WellFormed (tableView (n := n) out) ∧ ∀ z : Fin n → Point,
      networkEnergy (realMatrix (tableView out)) z ≤
        networkEnergy (realMatrix (tableView input)) z := by
  apply runIndices_sound ps (tableView input) (tableView out) hW
  rw [← runIndicesTable_binding, h]
  rfl

end DiskCovering.Energy.Graph.RoundedSchur
