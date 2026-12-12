module

public import DiskCovering.Energy.Graph.RoundedSchur
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

/-!
# Signed integer Schur reduction with a checked positive pivot

The input may contain negative conductances. Every pivot must have a
strictly positive total. The logical gate retains every exact
cross-multiplied quotient inequality. A universal Euclidean-division theorem
proves all those inequalities, so its equivalent compiled gate only tests
the positive total. Each stage still lies below the exact signed Schur
stage in energy at the same original points.

The final support gate checks that every entry touching an eliminated
coordinate is exactly zero. Negative entries cannot be discarded as in a
nonnegative network. A geometric upper bound for the signed input is a
separate obligation, supplied by the original common-patch Gram theorem.
-/

namespace DiskCovering.N29.Lower.Energy.SignedRoundedSchur
open DiskCovering.Energy.Graph (networkEnergy networkTotal schurEliminate schurEliminate_signed_energy_le)

open scoped BigOperators

abbrev Matrix (n : Nat) := Fin n → Fin n → Int
abbrev Table := Array (Array Int)

def WellFormed {n : Nat} (W : Matrix n) : Prop :=
  (∀ i j, W i j = W j i) ∧ ∀ i, W i i = 0

instance {n : Nat} (W : Matrix n) : Decidable (WellFormed W) := by
  unfold WellFormed
  infer_instance

def total {n : Nat} (W : Matrix n) (p : Fin n) : Int := ∑ i, W p i

def eliminate {n : Nat} (W : Matrix n) (p : Fin n) : Matrix n :=
  fun i j => if i = p ∨ j = p ∨ i = j then 0
    else W i j + W i p * W p j / total W p

/-- The original complete finite specification. The theorem below proves
its quotient clauses uniformly for either sign of the numerator. -/
def stepCheck {n : Nat} (W : Matrix n) (p : Fin n) : Bool :=
  decide (0 < total W p ∧ ∀ i j,
    i ≠ p ∧ j ≠ p ∧ i ≠ j →
      (eliminate W p i j - W i j) * total W p ≤ W i p * W p j)

/-- The entrywise rounding inequalities follow from exact Euclidean division
once the pivot is positive. This is an equivalent executable gate, not a
weaker certificate condition. -/
def stepCheckFast {n : Nat} (W : Matrix n) (p : Fin n) : Bool :=
  decide (0 < total W p)

theorem stepCheck_eq_positive {n : Nat} (W : Matrix n) (p : Fin n) :
    stepCheck W p = stepCheckFast W p := by
  by_cases hp : 0 < total W p
  · have hround : ∀ i j,
        i ≠ p ∧ j ≠ p ∧ i ≠ j →
          (eliminate W p i j - W i j) * total W p ≤ W i p * W p j := by
      intro i j hij
      simpa [eliminate, hij.1, hij.2.1, hij.2.2] using
        Int.ediv_mul_le (W i p * W p j) (ne_of_gt hp)
    exact (decide_eq_true (And.intro hp hround)).trans (decide_eq_true hp).symm
  · simp [stepCheck, stepCheckFast, hp]

/-- Installed before `run` is compiled; the original logical checker and
all public soundness statements are unchanged. Runtime benefit still needs
measurement in the fixed Lean environment. -/
@[csimp] theorem stepCheck_eq_stepCheckFast : @stepCheck = @stepCheckFast := by
  funext n W p
  exact stepCheck_eq_positive W p

def tableView {n : Nat} (t : Table) : Matrix n :=
  fun i j => (t.getD i.val #[]).getD j.val 0

def tableOfMatrix {n : Nat} (W : Matrix n) : Table :=
  Array.ofFn (fun i => Array.ofFn (W i))

theorem tableView_ofMatrix {n : Nat} (W : Matrix n) :
    tableView (tableOfMatrix W) = W := by
  funext i j
  simp [tableView,tableOfMatrix,Array.getD,i.isLt,j.isLt]

/-- Explicit arrays carry the complete signed state between pivots. -/
def run {n : Nat} : List Nat → Table → Option Table
  | [], t => some t
  | p :: ps, t =>
      if hp : p < n then
        if stepCheck (tableView t) ⟨p,hp⟩ then
          run (n := n) ps (tableOfMatrix (eliminate (tableView t) ⟨p,hp⟩))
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
    simp [eliminate,hi,hj,hij,Ne.symm hij,hW.1 i j,hW.1 i p,hW.1 p j,mul_comm]
  · intro i
    simp [eliminate]

theorem eliminate_cast_le {n : Nat} (W : Matrix n) (p : Fin n)
    (hc : stepCheck W p = true) (i j : Fin n) :
    realMatrix (eliminate W p) i j ≤ schurEliminate (realMatrix W) p i j := by
  have hstep : 0 < total W p ∧ ∀ i j,
      i ≠ p ∧ j ≠ p ∧ i ≠ j →
        (eliminate W p i j - W i j) * total W p ≤ W i p * W p j :=
    of_decide_eq_true hc
  by_cases hz : i = p ∨ j = p ∨ i = j
  · simp [realMatrix,eliminate,schurEliminate,hz]
  · have hip : i ≠ p := fun h => hz (Or.inl h)
    have hjp : j ≠ p := fun h => hz (Or.inr (Or.inl h))
    have hij : i ≠ j := fun h => hz (Or.inr (Or.inr h))
    have hden : (0 : ℝ) < (total W p : ℝ) := by exact_mod_cast hstep.1
    have hprod : ((eliminate W p i j : ℝ)-(W i j : ℝ))*(total W p : ℝ) ≤
        (W i p : ℝ)*(W p j : ℝ) := by
      exact_mod_cast hstep.2 i j ⟨hip,hjp,hij⟩
    have hdiv := (le_div_iff₀ hden).2 hprod
    have htotal : networkTotal (realMatrix W) p = (total W p : ℝ) := by
      simp [networkTotal,total,realMatrix]
    simp only [realMatrix,schurEliminate,hz,ite_false,htotal]
    linarith

theorem eliminate_energy_le {n : Nat} (W : Matrix n) (p : Fin n)
    (hW : WellFormed W) (hc : stepCheck W p = true) (z : Fin n → Point) :
    networkEnergy (realMatrix (eliminate W p)) z ≤ networkEnergy (realMatrix W) z := by
  apply (DiskCovering.Energy.Graph.RoundedSchur.networkEnergy_mono _ _ z (eliminate_cast_le W p hc)).trans
  apply schurEliminate_signed_energy_le
  · intro i j
    simpa only [realMatrix] using congrArg (fun a : Int => (a : ℝ)) (hW.1 i j)
  · intro i
    simp [realMatrix,hW.2 i]
  · have hp : 0 < total W p := (of_decide_eq_true hc).1
    have hpR : (0 : ℝ) < (total W p : ℝ) := by exact_mod_cast hp
    simpa [networkTotal,total,realMatrix] using hpR

theorem run_sound {n : Nat} (ps : List Nat) (input out : Table)
    (hW : WellFormed (tableView (n := n) input))
    (h : run (n := n) ps input = some out) :
    WellFormed (tableView (n := n) out) ∧ ∀ z : Fin n → Point,
      networkEnergy (realMatrix (tableView out)) z ≤
        networkEnergy (realMatrix (tableView input)) z := by
  induction ps generalizing input with
  | nil =>
      have he : input = out := Option.some.inj h
      subst out
      exact ⟨hW,fun _ => le_rfl⟩
  | cons p ps ih =>
      simp only [run] at h
      split_ifs at h with hp hc
      · have hnext : WellFormed (tableView (n := n)
            (tableOfMatrix (eliminate (tableView (n := n) input) ⟨p,hp⟩))) := by
          rw [tableView_ofMatrix]
          exact eliminate_wellFormed _ _ hW
        obtain ⟨hout,henergy⟩ := ih _ hnext h
        refine ⟨hout,fun z => (henergy z).trans ?_⟩
        simpa only [tableView_ofMatrix] using
          eliminate_energy_le (tableView input) ⟨p,hp⟩ hW hc z

def Supported {n : Nat} (boundary : Nat) (W : Matrix n) : Prop :=
  ∀ i j, boundary ≤ i.val ∨ boundary ≤ j.val → W i j = 0

instance {n : Nat} (boundary : Nat) (W : Matrix n) : Decidable (Supported boundary W) := by
  unfold Supported
  infer_instance

/-- This is an equality of energies, not a weakening by deleting signed
entries. Every deleted coefficient has been checked to be exactly zero. -/
theorem supported_energy_binding {n : Nat} (boundary : Nat) (W : Matrix n)
    (hs : Supported boundary W) (z z' : Fin n → Point)
    (hagrees : ∀ i, i.val < boundary → z i = z' i) :
    networkEnergy (realMatrix W) z = networkEnergy (realMatrix W) z' := by
  unfold networkEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val < boundary
  · by_cases hj : j.val < boundary
    · rw [hagrees i hi,hagrees j hj]
    · have hz := hs i j (Or.inr (Nat.le_of_not_gt hj))
      simp [realMatrix,hz]
  · have hz := hs i j (Or.inl (Nat.le_of_not_gt hi))
    simp [realMatrix,hz]

structure Certificate (n : Nat) where
  boundary : Nat
  input : Table
  pivots : List Nat
  output : Table
  deriving Repr, DecidableEq

def tableShape (n : Nat) (t : Table) : Prop :=
  t.size = n ∧ ∀ row ∈ t.toList, row.size = n

instance (n : Nat) (t : Table) : Decidable (tableShape n t) := by
  unfold tableShape
  infer_instance

def check {n : Nat} (c : Certificate n) : Bool :=
  (decide (tableShape n c.input ∧ tableShape n c.output ∧
    WellFormed (tableView (n := n) c.input) ∧ c.boundary ≤ n) &&
    decide (run (n := n) c.pivots c.input = some c.output)) &&
    decide (Supported c.boundary (tableView (n := n) c.output))

/-- A complete finite certificate exports the signed terminal-response
bound for the same original positions, with only exact coordinate identity
needed to read the retained terminals in a second representation. -/
theorem check_sound {n : Nat} (c : Certificate n) (hc : check c = true)
    (z z' : Fin n → Point)
    (hagrees : ∀ i, i.val < c.boundary → z i = z' i) :
    networkEnergy (realMatrix (tableView c.output)) z' ≤
      networkEnergy (realMatrix (tableView c.input)) z := by
  obtain ⟨hprefix,hs⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hshape,hrun⟩ := Bool.and_eq_true_iff.mp hprefix
  have hW : WellFormed (tableView (n := n) c.input) :=
    (of_decide_eq_true hshape).2.2.1
  have hr : run (n := n) c.pivots c.input = some c.output := of_decide_eq_true hrun
  have ht : Supported c.boundary (tableView (n := n) c.output) := of_decide_eq_true hs
  rw [← supported_energy_binding c.boundary (tableView c.output) ht z z' hagrees]
  exact (run_sound c.pivots c.input c.output hW hr).2 z

/-- Materialize a pivot using the same precomputed signed row sum in every entry. -/
@[noinline] def eliminateAtTotal {n : Nat} (W : Matrix n) (p : Fin n) (den : Int) : Table :=
  tableOfMatrix fun i j => if i = p ∨ j = p ∨ i = j then 0
    else W i j + W i p * W p j / den

private theorem eliminateAtTotal_eq {n : Nat} (W : Matrix n) (p : Fin n) :
    eliminateAtTotal W p (total W p) = tableOfMatrix (eliminate W p) := rfl

def runCached {n : Nat} : List Nat → Table → Option Table
  | [], t => some t
  | p :: ps, t =>
      if hp : p < n then
        let pivot : Fin n := ⟨p, hp⟩
        let W := tableView (n := n) t
        let den := total W pivot
        if 0 < den then runCached (n := n) ps (eliminateAtTotal W pivot den) else none
      else none

theorem runCached_eq {n : Nat} (ps : List Nat) (t : Table) :
    runCached (n := n) ps t = run (n := n) ps t := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
      simp only [runCached, run, stepCheck_eq_positive, stepCheckFast]
      split <;> rename_i hp
      · split <;> rename_i hd
        · simp only [hd, ite_true, decide_true, eliminateAtTotal_eq]
          exact ih _
        · simp [hd]
      · rfl

@[csimp] theorem run_eq_cached : @run = @runCached := by
  funext n ps t
  exact (runCached_eq ps t).symm

/-- The signed Schur gate with a single row-sum computation per pivot. -/
def checkCached {n : Nat} (c : Certificate n) : Bool :=
  (decide (tableShape n c.input ∧ tableShape n c.output ∧
    WellFormed (tableView (n := n) c.input) ∧ c.boundary ≤ n) &&
    decide (runCached (n := n) c.pivots c.input = some c.output)) &&
    decide (Supported c.boundary (tableView (n := n) c.output))

theorem checkCached_eq {n : Nat} (c : Certificate n) :
    checkCached c = check c := by
  simp only [checkCached, check, runCached_eq]

@[csimp] theorem check_eq_cached : @check = @checkCached := by
  funext n c
  exact (checkCached_eq c).symm

/-! Reuse unaffected rows at sparse signed Schur pivots. Every returned
table is the original rounded table, including all signed quotients. -/

def localStep {n : Nat} (t : Table) (p : Fin n)
    (den : Int) : Table :=
  let pivotRow := t.getD p.val #[]
  let zeroRow := Array.ofFn (fun _ : Fin n => (0 : Int))
  Array.ofFn fun i : Fin n =>
    let row := t.getD i.val #[]
    let weight := row.getD p.val 0
    if i = p then zeroRow
    else if row.size = n ∧ weight = 0 ∧ row.getD i.val 0 = 0 then row
    else Array.ofFn fun j : Fin n =>
      if j = p ∨ i = j then 0
      else
        let other := pivotRow.getD j.val 0
        if other = 0 then row.getD j.val 0
        else row.getD j.val 0 + weight * other / den

private theorem localStep_eq {n : Nat} (t : Table) (p : Fin n) :
    localStep t p (total (tableView t) p) =
      tableOfMatrix (eliminate (tableView t) p) := by
  unfold localStep tableOfMatrix
  dsimp only
  apply congrArg (Array.ofFn (n := n))
  funext i
  by_cases hp : i = p
  · subst i
    rw [ite_eq_left rfl]
    apply congrArg (Array.ofFn (n := n))
    funext j
    simp [eliminate]
  simp only [hp, ite_false]
  split
  · rename_i h
    apply Array.ext
    · simpa using h.1
    · intro j hj hj'
      rw [Array.getElem_ofFn]
      have hread : (t.getD i.val #[]).getD j 0 = (t.getD i.val #[])[j] := by
        rw [Array.getD, dite_eq_left hj]
        rfl
      have hw : tableView t i p = 0 := h.2.1
      simp only [eliminate, hp, false_or, hw, zero_mul, Int.zero_ediv, add_zero]
      by_cases hij : i.val = j
      · subst j
        simpa only [Fin.ext_iff, eq_self, or_true, ite_true, hread] using h.2.2
      · by_cases hpj : p.val = j
        · subst j
          simpa only [true_or, ite_true, tableView, hread] using hw
        · simp only [Fin.ext_iff, Ne.symm hpj, hij, or_self, ite_false]
          exact hread.symm
  · apply congrArg (Array.ofFn (n := n))
    funext j
    simp only [eliminate, hp, false_or, tableView]
    by_cases h : (t.getD p.val #[]).getD j.val 0 = 0
    · simp only [h, ite_true, mul_zero, Int.zero_ediv, add_zero]
    · simp only [h, ite_false]

def runLocal {n : Nat} : Nat → List Nat → Table → Option Table
  | 0, ps, t => runCached (n := n) ps t
  | _ + 1, [], t => some t
  | k + 1, p :: ps, t =>
    if hp : p < n then
      let pivot : Fin n := ⟨p, hp⟩
      let den := total (tableView t) pivot
      if 0 < den then runLocal (n := n) k ps (localStep t pivot den) else none
    else none

theorem runLocal_eq {n : Nat} (k : Nat) (ps : List Nat) (t : Table) :
    runLocal (n := n) k ps t = run (n := n) ps t := by
  induction k generalizing ps t with
  | zero => exact runCached_eq _ _
  | succ k ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [runLocal, run, stepCheck_eq_positive, stepCheckFast]
      split
      · split <;> rename_i h
        · simp only [h, decide_true, ite_true, localStep_eq]
          exact ih _ _
        · simp [h]
      · rfl

def checkLocal {n : Nat} (localPivots : Nat) (c : Certificate n) : Bool :=
  (decide (tableShape n c.input ∧ tableShape n c.output ∧
    WellFormed (tableView (n := n) c.input) ∧ c.boundary ≤ n) &&
    decide (runLocal (n := n) localPivots c.pivots c.input = some c.output)) &&
    decide (Supported c.boundary (tableView (n := n) c.output))

theorem checkLocal_eq {n : Nat} (localPivots : Nat) (c : Certificate n) :
    checkLocal localPivots c = check c := by
  simp only [checkLocal, check, runLocal_eq]

private theorem allRange_eq_true (n : Nat) (p : Nat → Bool) :
    N29.Lower.NativeKernel.Schur.allRange n p = true ↔
      ∀ i : Fin n, p i.val = true := by
  induction n with
  | zero => simp [N29.Lower.NativeKernel.Schur.allRange]
  | succ n ih =>
    simp only [N29.Lower.NativeKernel.Schur.allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ ⟨i, hi⟩
      by_cases hlt : i < n
      · exact h1 ⟨i, hlt⟩
      · have heq : i = n := by omega
        simpa [heq] using h2
    · intro h
      exact ⟨fun ⟨i, hi⟩ => h ⟨i, by omega⟩, h ⟨n, by omega⟩⟩

private theorem rowTotal_eq (n : Nat) (t : Table) (p : Fin n) :
    N29.Lower.NativeKernel.Schur.rowTotal (t.getD p.val #[]) n =
      total (tableView (n := n) t) p := by
  unfold N29.Lower.NativeKernel.Schur.rowTotal total tableView
  suffices h : ∀ k : Nat,
      N29.Lower.NativeKernel.Schur.rowTotalAux (t.getD p.val #[]) k =
        ∑ i ∈ Finset.range k, (t.getD p.val #[]).getD i 0 by
    rw [h n, Fin.sum_univ_eq_sum_range (fun i => (t.getD p.val #[]).getD i 0) n]
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [N29.Lower.NativeKernel.Schur.rowTotalAux, ih, Finset.sum_range_succ]

private theorem nativeLocalStep_eq {n : Nat} (t : Table) (p : Fin n) (den : Int) :
    N29.Lower.NativeKernel.Schur.localStep n t p.val den =
      localStep t p den := by
  unfold N29.Lower.NativeKernel.Schur.localStep localStep
  dsimp only
  apply congrArg (Array.ofFn (n := n))
  funext i
  by_cases hip : i = p
  · subst i; simp
  · have hne : i.val ≠ p.val := fun eq => hip (Fin.ext eq)
    simp only [hip, hne, beq_iff_eq, ite_false]
    have hcond : (((t.getD i.val #[]).size == n && (t.getD i.val #[]).getD p.val 0 == 0 &&
        (t.getD i.val #[]).getD i.val 0 == 0) = true) ↔
        ((t.getD i.val #[]).size = n ∧ (t.getD i.val #[]).getD p.val 0 = 0 ∧
        (t.getD i.val #[]).getD i.val 0 = 0) := by
      simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    split <;> rename_i h1
    · rw [ite_eq_left (hcond.mp h1)]
    · simp only [show ¬((t.getD i.val #[]).size = n ∧ (t.getD i.val #[]).getD p.val 0 = 0 ∧
          (t.getD i.val #[]).getD i.val 0 = 0) from fun h => h1 (hcond.mpr h), ite_false]
      apply congrArg (Array.ofFn (n := n))
      funext j
      by_cases hj : j = p ∨ i = j
      · rcases hj with rfl | rfl <;> simp
      · have hj1 : j.val ≠ p.val := fun eq => hj (Or.inl (Fin.ext eq))
        have hj2 : i.val ≠ j.val := fun eq => hj (Or.inr (Fin.ext eq))
        simp [hj, hj1, hj2]

theorem nativeRunLocal_eq {n : Nat} (ps : List Nat) (t : Table) :
    N29.Lower.NativeKernel.Schur.runLocal n ps t = run (n := n) ps t := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    simp only [N29.Lower.NativeKernel.Schur.runLocal, run,
      stepCheck_eq_positive, stepCheckFast]
    split <;> rename_i hp
    · rw [rowTotal_eq n t ⟨p, hp⟩]
      split <;> rename_i hd
      · simp only [hd, decide_true, ite_true]
        rw [nativeLocalStep_eq t ⟨p, hp⟩ _, localStep_eq]
        exact ih _
      · simp [hd]
    · rfl

private theorem tableShapeB_eq (n : Nat) (t : Table) :
    N29.Lower.NativeKernel.Schur.tableShapeB n t = decide (tableShape n t) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [N29.Lower.NativeKernel.Schur.tableShapeB, Bool.and_eq_true,
    beq_iff_eq, allRange_eq_true, tableShape]
  constructor
  · rintro ⟨hsz, hrows⟩
    refine ⟨hsz, fun row hmem => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hlt : i < n := by simpa [hsz] using hi
    have hri := hrows ⟨i, hlt⟩
    have hgetD : t.getD i #[] = t[i]'(by simpa [hsz] using hlt) := by
      rw [Array.getD, dite_eq_left (by simpa [hsz] using hlt)]; rfl
    simpa [hgetD] using hri
  · rintro ⟨hsz, hrows⟩
    refine ⟨hsz, fun ⟨i, hi⟩ => ?_⟩
    have hlt : i < t.size := by simpa [hsz] using hi
    have hgetD : t.getD i #[] = t[i]'hlt := by rw [Array.getD, dite_eq_left hlt]; rfl
    rw [hgetD]
    exact hrows (t[i]'hlt) (by exact Array.getElem_mem_toList hlt)

private theorem wellFormedB_eq (n : Nat) (t : Table) :
    N29.Lower.NativeKernel.Schur.wellFormedB n t =
      decide (WellFormed (tableView (n := n) t)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [N29.Lower.NativeKernel.Schur.wellFormedB, allRange_eq_true,
    Bool.and_eq_true, beq_iff_eq, WellFormed, tableView]
  exact ⟨fun h => ⟨fun i j => (h i).2 j, fun i => (h i).1⟩, fun h i => ⟨h.2 i, h.1 i⟩⟩

private theorem supportedB_eq (n boundary : Nat) (t : Table) :
    N29.Lower.NativeKernel.Schur.supportedB n boundary t =
      decide (Supported boundary (tableView (n := n) t)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [N29.Lower.NativeKernel.Schur.supportedB, allRange_eq_true,
    Supported, tableView]
  constructor
  · intro h i j hij
    have hij' : (decide (boundary ≤ i.val) || decide (boundary ≤ j.val)) = true := by
      rcases hij with h1 | h1 <;> simp [h1]
    have hi := h i j
    simpa [hij'] using hi
  · intro h i j
    by_cases hij : boundary ≤ i.val ∨ boundary ≤ j.val
    · have hij' : (decide (boundary ≤ i.val) || decide (boundary ≤ j.val)) = true := by
        rcases hij with h1 | h1 <;> simp [h1]
      simpa [hij'] using h i j hij
    · push Not at hij
      have hij' : (decide (boundary ≤ i.val) || decide (boundary ≤ j.val)) = false := by
        simp [Nat.not_le.mpr hij.1, Nat.not_le.mpr hij.2]
      simp [hij']

@[no_expose] def runNative {n : Nat} (ps : List Nat) (t : Table) : Option Table :=
  N29.Lower.NativeKernel.Schur.runLocal n ps t

@[no_expose] def runLocalNative {n : Nat} (_k : Nat) (ps : List Nat) (t : Table) : Option Table :=
  N29.Lower.NativeKernel.Schur.runLocal n ps t

@[no_expose] def checkLocalNative {n : Nat} (_localPivots : Nat) (c : Certificate n) : Bool :=
  N29.Lower.NativeKernel.Schur.checkLocal n c.boundary c.pivots c.input c.output

@[no_expose] def checkNative {n : Nat} (c : Certificate n) : Bool :=
  N29.Lower.NativeKernel.Schur.checkLocal n c.boundary c.pivots c.input c.output

theorem checkNative_eq {n : Nat} (c : Certificate n) :
    checkNative c = check c := by
  unfold checkNative N29.Lower.NativeKernel.Schur.checkLocal check
  rw [tableShapeB_eq, tableShapeB_eq, wellFormedB_eq, supportedB_eq, nativeRunLocal_eq]
  congr 1
  congr 1
  · apply Bool.eq_iff_iff.mpr; simp [Bool.and_eq_true, and_assoc]
  · cases h : run (n := n) c.pivots c.input with
    | none => simp
    | some res => apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]

@[csimp] theorem runCached_eq_native : @runCached = @runNative := by
  funext n ps t
  exact (runCached_eq ps t).trans (nativeRunLocal_eq ps t).symm

@[csimp] theorem runLocal_eq_native : @runLocal = @runLocalNative := by
  funext n k ps t
  exact (runLocal_eq k ps t).trans (nativeRunLocal_eq ps t).symm

@[csimp] theorem checkLocal_eq_native : @checkLocal = @checkLocalNative := by
  funext n k c
  exact (checkLocal_eq k c).trans (checkNative_eq c).symm

@[csimp] theorem checkCached_eq_native : @checkCached = @checkNative := by
  funext n c
  exact (checkCached_eq c).trans (checkNative_eq c).symm

end DiskCovering.N29.Lower.Energy.SignedRoundedSchur
