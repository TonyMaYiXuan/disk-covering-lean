module

public import DiskCovering.Exact.Interval.ArithmeticDeriv
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.IntervalRounded

@[expose] public section

/-! Indexed rational straight-line programs, with explicit inverse domains.

The semantic state is a total function; the independent well-formedness gate
rejects forward references. Every inverse is admitted only when its input
interval excludes zero. The same instructions supply values, directional
derivatives and outward interval bounds. No equality is inferred from a
zero-containing interval. -/
namespace DiskCovering.N30.Lower.Exact.RationalProgram
open DiskCovering.Exact.Interval (deriv_inv_form)

inductive Instruction where
  | constant : ℤ → Instruction
  | «variable» : ℕ → Instruction
  | add : ℕ → ℕ → Instruction
  | mul : ℕ → ℕ → Instruction
  | neg : ℕ → Instruction
  | inv : ℕ → Instruction
  deriving DecidableEq, Repr, Inhabited

def Instruction.wellFormed (variableCount position : ℕ) : Instruction → Bool
  | .constant _ => true
  | .variable i => decide (i < variableCount)
  | .add i j | .mul i j => decide (i < position ∧ j < position)
  | .neg i | .inv i => decide (i < position)

def wellFormed (variableCount : ℕ) : ℕ → List Instruction → Bool
  | _, [] => true
  | n, op :: ops => op.wellFormed variableCount n && wellFormed variableCount (n+1) ops

def Instruction.eval {K : Type*} [Field K] (input state : ℕ → K) : Instruction → K
  | .constant c => c
  | .variable i => input i
  | .add i j => state i + state j
  | .mul i j => state i * state j
  | .neg i => -state i
  | .inv i => (state i)⁻¹

def run {K : Type*} [Field K] (input : ℕ → K) :
    ℕ → List Instruction → (ℕ → K) → (ℕ → K)
  | _, [], state => state
  | n, op :: ops, state =>
      run input (n+1) ops (Function.update state n (op.eval input state))

def values {K : Type*} [Field K] (ops : List Instruction) (input : ℕ → K) : ℕ → K :=
  run input 0 ops (fun _ => 0)

/-- Later instructions preserve every earlier wire. -/
theorem run_before {K : Type*} [Field K] (input : ℕ → K)
    (ops : List Instruction) (n : ℕ) (state : ℕ → K) (i : ℕ) (hi : i < n) :
    run input n ops state i = state i := by
  induction ops generalizing n state with
  | nil => rfl
  | cons op ops ih =>
      rw [run, ih (n + 1) _ (by omega)]
      simp only [Function.update_of_ne (by omega : i ≠ n)]

theorem Instruction.eval_congr_below {K : Type*} [Field K]
    (op : Instruction) (variableCount n : ℕ) (input state other : ℕ → K)
    (hw : op.wellFormed variableCount n = true)
    (he : ∀ i < n, state i = other i) :
    op.eval input state = op.eval input other := by
  cases op with
  | constant c => rfl
  | «variable» i => rfl
  | add i j =>
      have h : i < n ∧ j < n := of_decide_eq_true hw
      simp only [Instruction.eval, he i h.1, he j h.2]
  | mul i j =>
      have h : i < n ∧ j < n := of_decide_eq_true hw
      simp only [Instruction.eval, he i h.1, he j h.2]
  | neg i =>
      have h : i < n := of_decide_eq_true hw
      simp only [Instruction.eval, he i h]
  | inv i =>
      have h : i < n := of_decide_eq_true hw
      simp only [Instruction.eval, he i h]

/-- Each final wire satisfies its own literal instruction. This theorem
binds generated, named mathematical formulas to the original interpreter. -/
theorem run_instruction {K : Type*} [Field K] (input : ℕ → K)
    (ops : List Instruction) (variableCount n : ℕ) (state : ℕ → K)
    (hw : wellFormed variableCount n ops = true)
    (j : ℕ) (instruction : Instruction) (hj : ops[j]? = some instruction) :
    run input n ops state (n + j) =
      instruction.eval input (run input n ops state) := by
  induction ops generalizing n state j with
  | nil => simp at hj
  | cons op ops ih =>
      have hh : op.wellFormed variableCount n = true ∧
          wellFormed variableCount (n + 1) ops = true := Bool.and_eq_true_iff.mp hw
      cases j with
      | zero =>
          have hop : op = instruction := by simpa using hj
          subst instruction
          have hbefore (i : ℕ) (hi : i < n) :
              state i = run input n (op :: ops) state i :=
            (run_before input (op :: ops) n state i hi).symm
          have he := op.eval_congr_below variableCount n input state
            (run input n (op :: ops) state) hh.1 hbefore
          calc
            run input n (op :: ops) state (n + 0) =
                Function.update state n (op.eval input state) n := by
              simpa only [Nat.add_zero, run] using
                run_before input ops (n + 1)
                  (Function.update state n (op.eval input state)) n (by omega)
            _ = op.eval input state := by simp
            _ = op.eval input (run input n (op :: ops) state) := he
      | succ j =>
          have hj' : ops[j]? = some instruction := by simpa using hj
          have h := ih (n + 1) (Function.update state n (op.eval input state))
            hh.2 j hj'
          simpa only [run, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem values_instruction {K : Type*} [Field K] (input : ℕ → K)
    (ops : List Instruction) (variableCount : ℕ)
    (hw : wellFormed variableCount 0 ops = true)
    (j : ℕ) (instruction : Instruction) (hj : ops[j]? = some instruction) :
    values ops input j = instruction.eval input (values ops input) := by
  simpa only [values, Nat.zero_add] using
    run_instruction input ops variableCount 0 (fun _ => 0) hw j instruction hj

def Instruction.Regular {K : Type*} [Field K] (state : ℕ → K) : Instruction → Prop
  | .inv i => state i ≠ 0
  | _ => True

def Regular {K : Type*} [Field K] (input : ℕ → K) :
    ℕ → List Instruction → (ℕ → K) → Prop
  | _, [], _ => True
  | n, op :: ops, state => op.Regular state ∧
      Regular input (n+1) ops (Function.update state n (op.eval input state))

theorem run_regular_instruction {K : Type*} [Field K] (input : ℕ → K)
    (ops : List Instruction) (variableCount n : ℕ) (state : ℕ → K)
    (hw : wellFormed variableCount n ops = true) (hr : Regular input n ops state)
    (j : ℕ) (instruction : Instruction) (hj : ops[j]? = some instruction) :
    instruction.Regular (run input n ops state) := by
  induction ops generalizing n state j with
  | nil => simp at hj
  | cons op ops ih =>
      have hh : op.wellFormed variableCount n = true ∧
          wellFormed variableCount (n + 1) ops = true := Bool.and_eq_true_iff.mp hw
      cases j with
      | zero =>
          have hop : op = instruction := by simpa using hj
          subst instruction
          cases op with
          | inv k =>
              have hk : k < n := of_decide_eq_true hh.1
              change run input n (Instruction.inv k :: ops) state k ≠ 0
              rw [run_before input (Instruction.inv k :: ops) n state k hk]
              exact hr.1
          | constant c => trivial
          | «variable» k => trivial
          | add k l => trivial
          | mul k l => trivial
          | neg k => trivial
      | succ j =>
          have hj' : ops[j]? = some instruction := by simpa using hj
          exact ih (n + 1) (Function.update state n (op.eval input state))
            hh.2 hr.2 j hj'

theorem values_inverse_ne_zero {K : Type*} [Field K] (input : ℕ → K)
    (ops : List Instruction) (variableCount : ℕ)
    (hw : wellFormed variableCount 0 ops = true)
    (hr : Regular input 0 ops (fun _ => 0)) (j k : ℕ)
    (hj : ops[j]? = some (.inv k)) : values ops input k ≠ 0 :=
  run_regular_instruction input ops variableCount 0 (fun _ => 0) hw hr j (.inv k) hj

/-- Directional differentiation follows exactly the original instruction order. -/
noncomputable def Instruction.tangent (_input dinput state dstate : ℕ → ℝ) : Instruction → ℝ
  | .constant _ => 0
  | .variable i => dinput i
  | .add i j => dstate i + dstate j
  | .mul i j => dstate i * state j + state i * dstate j
  | .neg i => -dstate i
  | .inv i => -(dstate i * (state i)⁻¹ * (state i)⁻¹)

noncomputable def tangent (input dinput : ℕ → ℝ) :
    ℕ → List Instruction → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ)
  | _, [], _, dstate => dstate
  | n, op :: ops, state, dstate =>
      tangent input dinput (n+1) ops
        (Function.update state n (op.eval input state))
        (Function.update dstate n (op.tangent input dinput state dstate))

theorem Instruction.hasDerivAt (op : Instruction)
    (input state : ℝ → ℕ → ℝ) (dinput dstate : ℕ → ℝ) (t : ℝ)
    (hi : ∀ i, HasDerivAt (fun x => input x i) (dinput i) t)
    (hs : ∀ i, HasDerivAt (fun x => state x i) (dstate i) t)
    (hr : op.Regular (state t)) :
    HasDerivAt (fun x => op.eval (input x) (state x))
      (op.tangent (input t) dinput (state t) dstate) t := by
  cases op with
  | constant c => exact hasDerivAt_const t (c : ℝ)
  | «variable» i => exact hi i
  | add i j => exact (hs i).add (hs j)
  | mul i j => exact (hs i).mul (hs j)
  | neg i => exact (hs i).neg
  | inv i => exact deriv_inv_form (hs i) hr

theorem run_hasDerivAt (ops : List Instruction) (n : ℕ)
    (input state : ℝ → ℕ → ℝ) (dinput dstate : ℕ → ℝ) (t : ℝ)
    (hi : ∀ i, HasDerivAt (fun x => input x i) (dinput i) t)
    (hs : ∀ i, HasDerivAt (fun x => state x i) (dstate i) t)
    (hr : Regular (input t) n ops (state t)) (i : ℕ) :
    HasDerivAt (fun x => run (input x) n ops (state x) i)
      (tangent (input t) dinput n ops (state t) dstate i) t := by
  induction ops generalizing n state dstate with
  | nil => exact hs i
  | cons op ops ih =>
      have hop := op.hasDerivAt input state dinput dstate t hi hs hr.1
      have hupdated : ∀ j, HasDerivAt
          (fun x => Function.update (state x) n (op.eval (input x) (state x)) j)
          (Function.update dstate n (op.tangent (input t) dinput (state t) dstate) j) t := by
        intro j
        by_cases hj : j = n
        · subst j
          simpa using hop
        · simpa [Function.update_of_ne hj] using hs j
      exact ih (n+1) _ _ hupdated hr.2

open DiskCovering.Exact.Interval

def inverseBounds (a : DiskCovering.Exact.Interval.Bounds) : DiskCovering.Exact.Interval.Bounds := ⟨a.hi⁻¹, a.lo⁻¹⟩

def nonzeroCheck (a : DiskCovering.Exact.Interval.Bounds) : Bool := decide (0 < a.lo ∨ a.hi < 0)

theorem inverseBounds_contains {a : DiskCovering.Exact.Interval.Bounds} {x : ℝ}
    (h : nonzeroCheck a = true) (hx : Contains a x) :
    Contains (inverseBounds a) x⁻¹ :=
  DiskCovering.Exact.Interval.inv ⟨of_decide_eq_true h, le_rfl, le_rfl⟩ hx

theorem nonzeroCheck_sound {a : DiskCovering.Exact.Interval.Bounds} {x : ℝ}
    (h : nonzeroCheck a = true) (hx : Contains a x) : x ≠ 0 :=
  DiskCovering.Exact.Interval.ne_zero (of_decide_eq_true h) hx

def Instruction.safe (state : ℕ → DiskCovering.Exact.Interval.Bounds) : Instruction → Bool
  | .inv i => nonzeroCheck (state i)
  | _ => true

def Instruction.enclose (scale : ℕ) (input state : ℕ → DiskCovering.Exact.Interval.Bounds)
    (op : Instruction) : DiskCovering.Exact.Interval.Bounds :=
  DiskCovering.Exact.Interval.Rounded.outward scale <| match op with
  | .constant c => pointBounds c
  | .variable i => input i
  | .add i j => addBounds (state i) (state j)
  | .mul i j => mulBounds (state i) (state j)
  | .neg i => negBounds (state i)
  | .inv i => inverseBounds (state i)

def enclose (scale : ℕ) (input : ℕ → DiskCovering.Exact.Interval.Bounds) :
    ℕ → List Instruction → (ℕ → DiskCovering.Exact.Interval.Bounds) → (ℕ → DiskCovering.Exact.Interval.Bounds)
  | _, [], state => state
  | n, op :: ops, state => enclose scale input (n+1) ops
      (Function.update state n (op.enclose scale input state))

def check (scale : ℕ) (input : ℕ → DiskCovering.Exact.Interval.Bounds) :
    ℕ → List Instruction → (ℕ → DiskCovering.Exact.Interval.Bounds) → Bool
  | _, [], _ => true
  | n, op :: ops, state => op.safe state && check scale input (n+1) ops
      (Function.update state n (op.enclose scale input state))

theorem Instruction.enclose_sound (op : Instruction) (scale : ℕ)
    (input state : ℕ → DiskCovering.Exact.Interval.Bounds) (x s : ℕ → ℝ)
    (hi : ∀ i, Contains (input i) (x i))
    (hs : ∀ i, Contains (state i) (s i)) (hc : op.safe state = true) :
    op.Regular s ∧ Contains (op.enclose scale input state) (op.eval x s) := by
  cases op with
  | constant c =>
      exact ⟨trivial, DiskCovering.Exact.Interval.Rounded.outward_contains _ _
        (by simpa [Instruction.eval] using pointBounds_contains (c : ℚ))⟩
  | «variable» i => exact ⟨trivial, DiskCovering.Exact.Interval.Rounded.outward_contains _ _ (hi i)⟩
  | add i j => exact ⟨trivial, DiskCovering.Exact.Interval.Rounded.outward_contains _ _ (addBounds_contains (hs i) (hs j))⟩
  | mul i j => exact ⟨trivial, DiskCovering.Exact.Interval.Rounded.outward_contains _ _ (mulBounds_contains (hs i) (hs j))⟩
  | neg i => exact ⟨trivial, DiskCovering.Exact.Interval.Rounded.outward_contains _ _ (negBounds_contains (hs i))⟩
  | inv i => exact ⟨nonzeroCheck_sound hc (hs i),
      DiskCovering.Exact.Interval.Rounded.outward_contains _ _ (inverseBounds_contains hc (hs i))⟩

theorem enclose_sound (ops : List Instruction) (n scale : ℕ)
    (input state : ℕ → DiskCovering.Exact.Interval.Bounds) (x s : ℕ → ℝ)
    (hi : ∀ i, Contains (input i) (x i))
    (hs : ∀ i, Contains (state i) (s i))
    (hc : check scale input n ops state = true) :
    Regular x n ops s ∧ ∀ i,
      Contains (enclose scale input n ops state i) (run x n ops s i) := by
  induction ops generalizing n state s with
  | nil => exact ⟨trivial, hs⟩
  | cons op ops ih =>
      rcases Bool.and_eq_true_iff.mp hc with ⟨hop, htail⟩
      obtain ⟨hregular, hvalue⟩ := op.enclose_sound scale input state x s hi hs hop
      have hupdated : ∀ i, Contains
          (Function.update state n (op.enclose scale input state) i)
          (Function.update s n (op.eval x s) i) := by
        intro i
        by_cases h : i = n
        · subst i; simpa using hvalue
        · simpa [Function.update_of_ne h] using hs i
      obtain ⟨hr, hb⟩ := ih (n+1) _ _ hupdated htail
      exact ⟨⟨hregular, hr⟩, hb⟩

def Instruction.encloseTangent (scale : ℕ)
    (_input dinput state dstate : ℕ → DiskCovering.Exact.Interval.Bounds) (op : Instruction) : DiskCovering.Exact.Interval.Bounds :=
  DiskCovering.Exact.Interval.Rounded.outward scale <| match op with
  | .constant _ => pointBounds 0
  | .variable i => dinput i
  | .add i j => addBounds (dstate i) (dstate j)
  | .mul i j => addBounds (mulBounds (dstate i) (state j))
      (mulBounds (state i) (dstate j))
  | .neg i => negBounds (dstate i)
  | .inv i => negBounds (mulBounds (mulBounds (dstate i) (inverseBounds (state i)))
      (inverseBounds (state i)))

def encloseTangent (scale : ℕ) (input dinput : ℕ → DiskCovering.Exact.Interval.Bounds) :
    ℕ → List Instruction → (ℕ → DiskCovering.Exact.Interval.Bounds) → (ℕ → DiskCovering.Exact.Interval.Bounds) → (ℕ → DiskCovering.Exact.Interval.Bounds)
  | _, [], _, dstate => dstate
  | n, op :: ops, state, dstate => encloseTangent scale input dinput (n+1) ops
      (Function.update state n (op.enclose scale input state))
      (Function.update dstate n (op.encloseTangent scale input dinput state dstate))

theorem Instruction.encloseTangent_sound (op : Instruction) (scale : ℕ)
    (input dinput state dstate : ℕ → DiskCovering.Exact.Interval.Bounds) (x dx s ds : ℕ → ℝ)
    (_hi : ∀ i, Contains (input i) (x i))
    (hd : ∀ i, Contains (dinput i) (dx i))
    (hs : ∀ i, Contains (state i) (s i))
    (hds : ∀ i, Contains (dstate i) (ds i)) (hc : op.safe state = true) :
    Contains (op.encloseTangent scale input dinput state dstate)
      (op.tangent x dx s ds) := by
  apply DiskCovering.Exact.Interval.Rounded.outward_contains
  cases op with
  | constant c => simpa [Instruction.tangent] using pointBounds_contains (0 : ℚ)
  | «variable» i => exact hd i
  | add i j => exact addBounds_contains (hds i) (hds j)
  | mul i j =>
      exact addBounds_contains (mulBounds_contains (hds i) (hs j))
        (mulBounds_contains (hs i) (hds j))
  | neg i => exact negBounds_contains (hds i)
  | inv i =>
      have hinv := inverseBounds_contains hc (hs i)
      exact negBounds_contains (mulBounds_contains (mulBounds_contains (hds i) hinv) hinv)

theorem encloseTangent_sound (ops : List Instruction) (n scale : ℕ)
    (input dinput state dstate : ℕ → DiskCovering.Exact.Interval.Bounds) (x dx s ds : ℕ → ℝ)
    (hi : ∀ i, Contains (input i) (x i))
    (hd : ∀ i, Contains (dinput i) (dx i))
    (hs : ∀ i, Contains (state i) (s i))
    (hds : ∀ i, Contains (dstate i) (ds i))
    (hc : check scale input n ops state = true) : ∀ i,
    Contains (encloseTangent scale input dinput n ops state dstate i)
      (tangent x dx n ops s ds i) := by
  induction ops generalizing n state dstate s ds with
  | nil => exact hds
  | cons op ops ih =>
      rcases Bool.and_eq_true_iff.mp hc with ⟨hop, htail⟩
      have hv := (op.enclose_sound scale input state x s hi hs hop).2
      have hdv := op.encloseTangent_sound scale input dinput state dstate x dx s ds
        hi hd hs hds hop
      apply ih (n+1) _ _ _ _ _ _ htail
      · intro i
        by_cases h : i = n
        · subst i; simpa using hv
        · simpa [Function.update_of_ne h] using hs i
      · intro i
        by_cases h : i = n
        · subst i; simpa using hdv
        · simpa [Function.update_of_ne h] using hds i

end DiskCovering.N30.Lower.Exact.RationalProgram
