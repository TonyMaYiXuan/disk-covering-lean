module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

@[expose] public section

/-!
Finite rational interval chains and rectangular sweeps with REAL coverage.
The checker contains no functions of reals and no analytic assumptions.
An indexed cell can occur in several strips, but always denotes the same
original rectangle.  Closed boundaries are retained on both sides.
-/

namespace DiskCovering.Exact.Root.RationalCover

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Interval.Contains (b : Interval) (x : ℝ) : Prop :=
  (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ)

/-- The nonempty list is checked in its original order.  This also rejects
reversed, zero-width, missing and disconnected cells. -/
def chainCheck {ι : Type*} (cell : ι → Interval) (lower upper : ℚ) :
    List ι → Bool
  | [] => false
  | [i] => decide ((cell i).lower = lower ∧ (cell i).upper = upper ∧ lower < upper)
  | i :: j :: rest =>
      decide ((cell i).lower = lower ∧ lower < (cell i).upper ∧
        (cell i).upper ≤ upper) &&
        chainCheck cell (cell i).upper upper (j :: rest)

theorem chain_sound {ι : Type*} (cell : ι → Interval)
    (indices : List ι) (lower upper : ℚ)
    (hc : chainCheck cell lower upper indices = true)
    {x : ℝ} (hx : (lower : ℝ) ≤ x ∧ x ≤ (upper : ℝ)) :
    ∃ i ∈ indices, (cell i).Contains x := by
  induction indices generalizing lower with
  | nil => simp [chainCheck] at hc
  | cons i rest ih =>
      cases rest with
      | nil =>
          have h : (cell i).lower = lower ∧ (cell i).upper = upper ∧ lower < upper := by
            simpa only [chainCheck, decide_eq_true_eq] using hc
          refine ⟨i, by simp, ?_⟩
          simpa only [Interval.Contains, h.1, h.2.1] using hx
      | cons j rest =>
          have h := Bool.and_eq_true_iff.mp hc
          have he : (cell i).lower = lower ∧ lower < (cell i).upper ∧
              (cell i).upper ≤ upper := by
            simpa only [decide_eq_true_eq] using h.1
          by_cases hleft : x ≤ ((cell i).upper : ℝ)
          · refine ⟨i, by simp, ?_⟩
            exact ⟨by simpa only [he.1] using hx.1, hleft⟩
          · obtain ⟨k, hk, hcell⟩ := ih (cell i).upper h.2
              ⟨(lt_of_not_ge hleft).le, hx.2⟩
            exact ⟨k, List.mem_cons_of_mem _ hk, hcell⟩

structure Rectangle where
  first : Interval
  second : Interval

def Rectangle.Contains (b : Rectangle) (x y : ℝ) : Prop :=
  b.first.Contains x ∧ b.second.Contains y

structure Strip (ι : Type*) where
  range : Interval
  indices : List ι

def Strip.check {ι : Type*} (rectangles : ι → Rectangle)
    (lower upper : ℚ) (strip : Strip ι) : Bool :=
  chainCheck (fun i => (rectangles i).second) lower upper strip.indices &&
    strip.indices.all (fun i => decide
      ((rectangles i).first.lower ≤ strip.range.lower ∧
        strip.range.upper ≤ (rectangles i).first.upper))

theorem Strip.sound {ι : Type*} (rectangles : ι → Rectangle)
    (lower upper : ℚ) (strip : Strip ι)
    (hc : strip.check rectangles lower upper = true)
    {x y : ℝ} (hx : strip.range.Contains x)
    (hy : (lower : ℝ) ≤ y ∧ y ≤ (upper : ℝ)) :
    ∃ i ∈ strip.indices, (rectangles i).Contains x y := by
  have h := Bool.and_eq_true_iff.mp hc
  obtain ⟨i, hi, hiy⟩ := chain_sound (fun i => (rectangles i).second)
    strip.indices lower upper h.1 hy
  have hall := List.all_eq_true.mp h.2 i hi
  have hb : (rectangles i).first.lower ≤ strip.range.lower ∧
      strip.range.upper ≤ (rectangles i).first.upper := by
    simpa only [decide_eq_true_eq] using hall
  have hl : ((rectangles i).first.lower : ℝ) ≤ strip.range.lower := by
    exact_mod_cast hb.1
  have hu : (strip.range.upper : ℝ) ≤ (rectangles i).first.upper := by
    exact_mod_cast hb.2
  exact ⟨i, hi, ⟨⟨hl.trans hx.1, hx.2.trans hu⟩, hiy⟩⟩

def sweepCheck {ι : Type*} (rectangles : ι → Rectangle)
    (root : Rectangle) (strips : List (Strip ι)) : Bool :=
  chainCheck Strip.range root.first.lower root.first.upper strips &&
    strips.all (Strip.check rectangles root.second.lower root.second.upper)

/-- A checked finite sweep covers every real point of the root rectangle.
This theorem binds each returned index to the original rectangle map. -/
theorem sweep_sound {ι : Type*} (rectangles : ι → Rectangle)
    (root : Rectangle) (strips : List (Strip ι))
    (hc : sweepCheck rectangles root strips = true)
    {x y : ℝ} (hxy : root.Contains x y) :
    ∃ i, (rectangles i).Contains x y := by
  have h := Bool.and_eq_true_iff.mp hc
  obtain ⟨strip, hs, hxs⟩ := chain_sound Strip.range strips
    root.first.lower root.first.upper h.1 hxy.1
  obtain ⟨i, _hi, hxyi⟩ := strip.sound rectangles
    root.second.lower root.second.upper
    (List.all_eq_true.mp h.2 strip hs) hxs hxy.2
  exact ⟨i, hxyi⟩


end DiskCovering.Exact.Root.RationalCover
