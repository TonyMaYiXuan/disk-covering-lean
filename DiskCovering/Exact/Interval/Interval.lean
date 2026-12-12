module

public import DiskCovering.Exact.Interval.IntervalHorner
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DiskCovering.Exact.Interval

/-- Exact rational endpoints. Arithmetic checkers accept proposed outward
bounds; their correctness never depends on the program proposing them. -/
structure Bounds where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Contains (a : Bounds) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def CheckAdd (a b c : Bounds) : Prop := c.lo ≤ a.lo+b.lo ∧ a.hi+b.hi ≤ c.hi
def CheckNeg (a c : Bounds) : Prop := c.lo ≤ -a.hi ∧ -a.lo ≤ c.hi
def CheckMul (a b c : Bounds) : Prop :=
  c.lo ≤ a.lo*b.lo ∧ c.lo ≤ a.lo*b.hi ∧ c.lo ≤ a.hi*b.lo ∧ c.lo ≤ a.hi*b.hi ∧
  a.lo*b.lo ≤ c.hi ∧ a.lo*b.hi ≤ c.hi ∧ a.hi*b.lo ≤ c.hi ∧ a.hi*b.hi ≤ c.hi
def CheckInv (a c : Bounds) : Prop :=
  (0 < a.lo ∨ a.hi < 0) ∧ c.lo ≤ a.hi⁻¹ ∧ a.lo⁻¹ ≤ c.hi
def CheckSqrt (a c : Bounds) : Prop :=
  0 ≤ a.lo ∧ 0 ≤ c.lo ∧ 0 ≤ c.hi ∧ c.lo^2 ≤ a.lo ∧ a.hi ≤ c.hi^2
def CheckSubset (a b : Bounds) : Prop := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

instance (a b c : Bounds) : Decidable (CheckAdd a b c) := by unfold CheckAdd; infer_instance
instance (a c : Bounds) : Decidable (CheckNeg a c) := by unfold CheckNeg; infer_instance
instance (a b c : Bounds) : Decidable (CheckMul a b c) := by unfold CheckMul; infer_instance
instance (a c : Bounds) : Decidable (CheckInv a c) := by unfold CheckInv; infer_instance
instance (a c : Bounds) : Decidable (CheckSqrt a c) := by unfold CheckSqrt; infer_instance
instance (a b : Bounds) : Decidable (CheckSubset a b) := by unfold CheckSubset; infer_instance

theorem constant (q : ℚ) : Contains ⟨q,q⟩ (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem add {a b c : Bounds} {x y : ℝ} (h : CheckAdd a b c)
    (hx : Contains a x) (hy : Contains b y) : Contains c (x+y) := by
  have hl : (c.lo : ℝ) ≤ (a.lo : ℝ)+(b.lo : ℝ) := by exact_mod_cast h.1
  have hu : (a.hi : ℝ)+(b.hi : ℝ) ≤ (c.hi : ℝ) := by exact_mod_cast h.2
  exact ⟨hl.trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans hu⟩

theorem neg {a c : Bounds} {x : ℝ} (h : CheckNeg a c)
    (hx : Contains a x) : Contains c (-x) := by
  have hl : (c.lo : ℝ) ≤ -(a.hi : ℝ) := by exact_mod_cast h.1
  have hu : -(a.lo : ℝ) ≤ (c.hi : ℝ) := by exact_mod_cast h.2
  exact ⟨hl.trans (neg_le_neg hx.2), (neg_le_neg hx.1).trans hu⟩

theorem mul {a b c : Bounds} {x y : ℝ} (h : CheckMul a b c)
    (hx : Contains a x) (hy : Contains b y) : Contains c (x*y) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  exact ⟨IntervalHorner.rectangle_lower hx hy
      ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩,
    IntervalHorner.rectangle_upper hx hy
      ⟨by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8⟩⟩

theorem inv {a c : Bounds} {x : ℝ} (h : CheckInv a c)
    (hx : Contains a x) : Contains c x⁻¹ := by
  have hl : (c.lo : ℝ) ≤ (a.hi : ℝ)⁻¹ := by exact_mod_cast h.2.1
  have hu : (a.lo : ℝ)⁻¹ ≤ (c.hi : ℝ) := by exact_mod_cast h.2.2
  rcases h.1 with hp | hn
  · have hp' : (0 : ℝ) < a.lo := by exact_mod_cast hp
    have hxp := hp'.trans_le hx.1
    have hup := hxp.trans_le hx.2
    exact ⟨hl.trans ((inv_le_inv₀ hup hxp).mpr hx.2),
      ((inv_le_inv₀ hxp hp').mpr hx.1).trans hu⟩
  · have hn' : (a.hi : ℝ) < 0 := by exact_mod_cast hn
    have hxn := hx.2.trans_lt hn'
    have hln := hx.1.trans_lt hxn
    exact ⟨hl.trans ((inv_le_inv_of_neg hn' hxn).mpr hx.2),
      ((inv_le_inv_of_neg hxn hln).mpr hx.1).trans hu⟩

theorem sqrt {a c : Bounds} {x : ℝ} (h : CheckSqrt a c)
    (hx : Contains a x) : Contains c (Real.sqrt x) := by
  obtain ⟨ha,hc,hcu,hl,hu⟩ := h
  have ha' : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
  have hc' : (0 : ℝ) ≤ c.lo := by exact_mod_cast hc
  have hcu' : (0 : ℝ) ≤ c.hi := by exact_mod_cast hcu
  have hl' : (c.lo : ℝ)^2 ≤ (a.lo : ℝ) := by exact_mod_cast hl
  have hu' : (a.hi : ℝ) ≤ (c.hi : ℝ)^2 := by exact_mod_cast hu
  have hs := Real.sq_sqrt (ha'.trans hx.1)
  have hn := Real.sqrt_nonneg x
  constructor <;> nlinarith [hx.1, hx.2]

theorem subset {a b : Bounds} {x : ℝ} (h : CheckSubset a b)
    (hx : Contains a x) : Contains b x := by
  have hl : (b.lo : ℝ) ≤ a.lo := by exact_mod_cast h.1
  have hu : (a.hi : ℝ) ≤ b.hi := by exact_mod_cast h.2
  exact ⟨hl.trans hx.1, hx.2.trans hu⟩

theorem ne_zero {a : Bounds} {x : ℝ} (h : 0 < a.lo ∨ a.hi < 0)
    (hx : Contains a x) : x ≠ 0 := by
  rcases h with h | h
  · have hp : (0 : ℝ) < a.lo := by exact_mod_cast h
    exact ne_of_gt (hp.trans_le hx.1)
  · have hn : (a.hi : ℝ) < 0 := by exact_mod_cast h
    exact ne_of_lt (hx.2.trans_lt hn)

theorem abs_le {a : Bounds} {x M : ℝ} (hx : Contains a x)
    (hl : -M ≤ (a.lo : ℝ)) (hu : (a.hi : ℝ) ≤ M) : |x| ≤ M :=
  _root_.abs_le.mpr ⟨hl.trans hx.1, hx.2.trans hu⟩

end DiskCovering.Exact.Interval
