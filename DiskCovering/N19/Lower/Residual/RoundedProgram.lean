module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
A finite arithmetic program for central-H range and derivative batches.
Endpoints use `Interval.Bounds`, and every instruction checks the rational
inequality needed by its soundness theorem without assuming correctness of
floor or integer square root.
-/
namespace DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram

open Exact.Interval

def scale : ℚ := 1000000000000

def rounded (a : Bounds) : Bounds :=
  ⟨((⌊a.lo * scale⌋ : ℤ) : ℚ) / scale,
    -((⌊-a.hi * scale⌋ : ℤ) : ℚ) / scale⟩

def clampZero (a : Bounds) : Bounds := ⟨max 0 a.lo, max 0 a.hi⟩

def rootCandidate (a : Bounds) : Bounds :=
  let l := Nat.sqrt (⌊a.lo * scale ^ 2⌋ : ℤ).toNat
  let u := Nat.sqrt (⌊a.hi * scale ^ 2⌋ : ℤ).toNat
  let top := if (u : ℚ) ^ 2 < a.hi * scale ^ 2 then u + 1 else u
  ⟨(l : ℚ) / scale, (top : ℚ) / scale⟩

def invExact (a : Bounds) : Bounds := ⟨a.hi⁻¹, a.lo⁻¹⟩

def divCandidate (a b : Bounds) : Bounds := rounded (mulBounds a (invExact b))

def squareCandidate (a : Bounds) : Bounds := rounded
  ⟨if 0 ≤ a.lo then a.lo ^ 2 else if a.hi ≤ 0 then a.hi ^ 2 else 0,
    max (a.lo ^ 2) (a.hi ^ 2)⟩

def CheckSquare (a b : Bounds) : Prop :=
  b.lo ≤ a.lo ^ 2 ∧ b.lo ≤ a.hi ^ 2 ∧
    (a.lo ≤ 0 → 0 ≤ a.hi → b.lo ≤ 0) ∧
    a.lo ^ 2 ≤ b.hi ∧ a.hi ^ 2 ≤ b.hi

instance (a b : Bounds) : Decidable (CheckSquare a b) := by
  unfold CheckSquare
  infer_instance

theorem square_sound {a b : Bounds} {x : ℝ}
    (hc : CheckSquare a b) (hx : Contains a x) : Contains b (x ^ 2) := by
  have hl₁ : (b.lo : ℝ) ≤ (a.lo : ℝ) ^ 2 := by exact_mod_cast hc.1
  have hl₂ : (b.lo : ℝ) ≤ (a.hi : ℝ) ^ 2 := by exact_mod_cast hc.2.1
  have hu₁ : (a.lo : ℝ) ^ 2 ≤ (b.hi : ℝ) := by exact_mod_cast hc.2.2.2.1
  have hu₂ : (a.hi : ℝ) ^ 2 ≤ (b.hi : ℝ) := by exact_mod_cast hc.2.2.2.2
  constructor
  · by_cases hlo : 0 ≤ a.lo
    · have hloR : (0 : ℝ) ≤ a.lo := by exact_mod_cast hlo
      exact hl₁.trans ((sq_le_sq₀ hloR (hloR.trans hx.1)).mpr hx.1)
    · by_cases hhi : a.hi ≤ 0
      · have hhiR : (a.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
        nlinarith [hx.2]
      · have hl : (b.lo : ℝ) ≤ 0 := by
          exact_mod_cast hc.2.2.1 (le_of_not_ge hlo) (le_of_not_ge hhi)
        exact hl.trans (sq_nonneg x)
  · have hcross : (a.lo : ℝ) * (a.hi : ℝ) ≤ (b.hi : ℝ) := by
      nlinarith [sq_nonneg ((a.lo : ℝ) - (a.hi : ℝ))]
    have h := Exact.Interval.IntervalHorner.rectangle_upper hx hx
      ⟨by simpa only [pow_two] using hu₁, hcross,
        by simpa only [mul_comm] using hcross, by simpa only [pow_two] using hu₂⟩
    simpa only [pow_two] using h

theorem clampZero_sound {a : Bounds} {x : ℝ} (hx : Contains a x) :
    Contains (clampZero a) (max 0 x) := by
  constructor
  · simpa only [clampZero, Rat.cast_max, Rat.cast_zero] using max_le_max le_rfl hx.1
  · simpa only [clampZero, Rat.cast_max, Rat.cast_zero] using max_le_max le_rfl hx.2

theorem sqrt_clamp (x : ℝ) : Real.sqrt (max 0 x) = Real.sqrt x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx), Real.sqrt_zero,
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]

def minBounds (a b : Bounds) : Bounds := ⟨min a.lo b.lo, min a.hi b.hi⟩
def maxBounds (a b : Bounds) : Bounds := ⟨max a.lo b.lo, max a.hi b.hi⟩

theorem min_sound {a b : Bounds} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (minBounds a b) (min x y) := by
  constructor
  · simpa only [minBounds, Rat.cast_min] using min_le_min hx.1 hy.1
  · simpa only [minBounds, Rat.cast_min] using min_le_min hx.2 hy.2

theorem max_sound {a b : Bounds} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (maxBounds a b) (max x y) := by
  constructor
  · simpa only [maxBounds, Rat.cast_max] using max_le_max hx.1 hy.1
  · simpa only [maxBounds, Rat.cast_max] using max_le_max hx.2 hy.2

/-- Backward indices refer to already computed values; a fresh value is
prepended.  The initial environment contains the actual source inputs. -/
inductive Node where
  | constant (q : ℚ)
  | add (i j : ℕ)
  | neg (i : ℕ)
  | mul (i j : ℕ)
  | inv (i : ℕ)
  | div (i j : ℕ)
  | sqrt (i : ℕ)
  | square (i : ℕ)
  | min (i j : ℕ)
  | max (i j : ℕ)
  deriving DecidableEq, Repr

def readBound (env : List Bounds) (i : ℕ) : Bounds := env.getD i (pointBounds 0)
noncomputable def readReal (env : List ℝ) (i : ℕ) : ℝ := env.getD i 0

def Node.range (node : Node) (env : List Bounds) : Bounds :=
  match node with
  | .constant q => pointBounds q
  | .add i j => rounded (addBounds (readBound env i) (readBound env j))
  | .neg i => rounded (negBounds (readBound env i))
  | .mul i j => rounded (mulBounds (readBound env i) (readBound env j))
  | .inv i => rounded ⟨(readBound env i).hi⁻¹, (readBound env i).lo⁻¹⟩
  | .div i j => divCandidate (readBound env i) (readBound env j)
  | .sqrt i => rootCandidate (clampZero (readBound env i))
  | .square i => squareCandidate (readBound env i)
  | .min i j => minBounds (readBound env i) (readBound env j)
  | .max i j => maxBounds (readBound env i) (readBound env j)

noncomputable def Node.eval (node : Node) (env : List ℝ) : ℝ :=
  match node with
  | .constant q => (q : ℝ)
  | .add i j => readReal env i + readReal env j
  | .neg i => -readReal env i
  | .mul i j => readReal env i * readReal env j
  | .inv i => (readReal env i)⁻¹
  | .div i j => readReal env i / readReal env j
  | .sqrt i => Real.sqrt (readReal env i)
  | .square i => (readReal env i) ^ 2
  | .min i j => Min.min (readReal env i) (readReal env j)
  | .max i j => Max.max (readReal env i) (readReal env j)

def Node.check (node : Node) (env : List Bounds) : Bool :=
  match node with
  | .constant _ | .min _ _ | .max _ _ => true
  | .add i j => decide (CheckAdd (readBound env i) (readBound env j) (node.range env))
  | .neg i => decide (CheckNeg (readBound env i) (node.range env))
  | .mul i j => decide (CheckMul (readBound env i) (readBound env j) (node.range env))
  | .inv i => decide (CheckInv (readBound env i) (node.range env))
  | .div i j => decide (CheckInv (readBound env j) (invExact (readBound env j)) ∧
      CheckMul (readBound env i) (invExact (readBound env j)) (node.range env))
  | .sqrt i => decide (CheckSqrt (clampZero (readBound env i)) (node.range env))
  | .square i => decide (CheckSquare (readBound env i) (node.range env))

def EnvContains (bounds : List Bounds) (values : List ℝ) : Prop :=
  ∀ i, Contains (readBound bounds i) (readReal values i)

theorem EnvContains.cons {bounds : List Bounds} {values : List ℝ} {b : Bounds} {v : ℝ}
    (henv : EnvContains bounds values) (hv : Contains b v) :
    EnvContains (b :: bounds) (v :: values) := by
  intro i
  cases i with
  | zero => simpa only [readBound, readReal, List.getD_cons_zero] using hv
  | succ i => simpa only [readBound, readReal, List.getD_cons_succ] using henv i

theorem Node.sound (node : Node) {bounds : List Bounds} {values : List ℝ}
    (hc : node.check bounds = true) (henv : EnvContains bounds values) :
    Contains (node.range bounds) (node.eval values) := by
  cases node with
  | constant q => exact Exact.Interval.constant q
  | add i j =>
      exact Exact.Interval.add (by simpa only [Node.check, decide_eq_true_eq] using hc) (henv i) (henv j)
  | neg i =>
      exact Exact.Interval.neg (by simpa only [Node.check, decide_eq_true_eq] using hc) (henv i)
  | mul i j =>
      exact Exact.Interval.mul (by simpa only [Node.check, decide_eq_true_eq] using hc) (henv i) (henv j)
  | inv i =>
      exact Exact.Interval.inv (by simpa only [Node.check, decide_eq_true_eq] using hc) (henv i)
  | div i j =>
      have h : CheckInv (readBound bounds j) (invExact (readBound bounds j)) ∧
          CheckMul (readBound bounds i) (invExact (readBound bounds j)) ((Node.div i j).range bounds) := by
        simpa only [Node.check, decide_eq_true_eq] using hc
      have hi := Exact.Interval.inv h.1 (henv j)
      simpa only [Node.eval, div_eq_mul_inv] using Exact.Interval.mul h.2 (henv i) hi
  | sqrt i =>
      have h := Exact.Interval.sqrt
        (by simpa only [Node.check, decide_eq_true_eq] using hc) (clampZero_sound (henv i))
      simpa only [sqrt_clamp, Node.eval] using h
  | square i =>
      exact square_sound (by simpa only [Node.check, decide_eq_true_eq] using hc) (henv i)
  | min i j => exact min_sound (henv i) (henv j)
  | max i j => exact max_sound (henv i) (henv j)

def runBounds : List Node → List Bounds → List Bounds
  | [], env => env
  | node :: nodes, env => runBounds nodes (node.range env :: env)

noncomputable def runReal : List Node → List ℝ → List ℝ
  | [], env => env
  | node :: nodes, env => runReal nodes (node.eval env :: env)

def check : List Node → List Bounds → Bool
  | [], _ => true
  | node :: nodes, env => node.check env && check nodes (node.range env :: env)

/-- The pure evaluator's accepted rational result bounds its real source
program at every real input in the initial bounds. -/
theorem sound (nodes : List Node) {bounds : List Bounds} {values : List ℝ}
    (hc : check nodes bounds = true) (henv : EnvContains bounds values) :
    EnvContains (runBounds nodes bounds) (runReal nodes values) := by
  induction nodes generalizing bounds values with
  | nil => exact henv
  | cons node nodes ih =>
      change (node.check bounds && check nodes (node.range bounds :: bounds)) = true at hc
      have hp := Bool.and_eq_true_iff.mp hc
      exact ih hp.2 (henv.cons (node.sound hp.1 henv))

end DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram
