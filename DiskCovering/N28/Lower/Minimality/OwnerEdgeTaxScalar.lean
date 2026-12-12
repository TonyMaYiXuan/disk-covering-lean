module

public import DiskCovering.N28.Root.ComparisonRadius
public import DiskCovering.Exact.Interval.IntervalPositiveInverse
public import DiskCovering.Exact.Interval.IntervalRounded

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.Scalar
open Root (upperRadiusQ)

open Exact.Interval
set_option maxHeartbeats 0

/-- The same arithmetic expression is evaluated in the reals and in rounded
interval arithmetic. Shared subexpressions are local values in the evaluator. -/
structure Ops (T : Type) where
  num : ℚ → T
  add : T → T → T
  sub : T → T → T
  mul : T → T → T
  inv : T → T

def q : ℚ := upperRadiusQ⁻¹
def c₀ : ℚ := 3*(173205/100000)/4-207/250+1/5-1/1000

structure Site (T : Type) where
  x : T
  y : T
  t : T
  invD : T

def site {T} (op : Ops T) (s u : T) : Site T :=
  let one := op.num 1
  let u₂ := op.mul u u
  let j := op.inv (op.add one u₂)
  let x := op.sub (op.num q) (op.mul s (op.mul (op.sub one u₂) j))
  let y := op.mul (op.mul (op.mul (op.num 2) s) u) j
  ⟨x,y,op.mul y (op.inv x),j⟩

def pricedAt {T} (op : Ops T) (slope constant price : ℚ) (s u v : T) (p w : Site T) : T :=
  let cr := op.sub (op.mul p.x w.y) (op.mul w.x p.y)
  let d := op.sub v u
  let z := op.mul (op.num 4) (op.mul (op.mul (op.mul s s) (op.mul d d)) (op.mul p.invD w.invD))
  let a := op.mul p.t p.t
  let b := op.mul w.t w.t
  let c := op.mul p.t w.t
  let h := op.add (op.sub (op.num 1) (op.mul (op.num (1/3)) (op.add (op.add a b) c)))
    (op.mul (op.num (1/5)) (op.add (op.add (op.mul a a) (op.mul b b))
      (op.add (op.mul a b) (op.mul c (op.add a b)))))
  let coeff := op.sub (op.num (1/2))
    (op.mul (op.mul (op.num slope) h) (op.inv (op.mul p.x w.x)))
  op.sub (op.add (op.num constant) (op.mul cr coeff)) (op.mul (op.num price) z)

def formulaAt {T} (op : Ops T) (s u v : T) (p w : Site T) : T :=
  pricedAt op (389/50) c₀ (19/100) s u v p w

def formula {T} (op : Ops T) (s u v : T) : T :=
  formulaAt op s u v (site op s u) (site op s v)

noncomputable def realOps : Ops ℝ := ⟨fun a => a, (·+·),(·-·),(·*·),(·⁻¹)⟩

def scale : ℕ := 10^12
def rb (a : Bounds) := Exact.Interval.Rounded.outward scale a

def combine (f : Bounds → Bounds → Bounds) (a b : Option Bounds) : Option Bounds :=
  do return f (← a) (← b)

def invert : Option Bounds → Option Bounds
  | none => none
  | some a => if 0 < a.lo then some (rb (positiveInvBounds a)) else none

def intervalOps : Ops (Option Bounds) :=
  ⟨fun a => some (rb (pointBounds a)),combine addBounds,combine subBounds,
    combine (fun a b => rb (mulBounds a b)),invert⟩

def Holds : Option Bounds → ℝ → Prop
  | none, _ => True
  | some a, x => Contains a x

theorem combine_sound {f : Bounds → Bounds → Bounds} {g : ℝ → ℝ → ℝ}
    (hf : ∀ {a b x y}, Contains a x → Contains b y → Contains (f a b) (g x y))
    {a b : Option Bounds} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (combine f a b) (g x y) := by
  cases a <;> cases b <;> first | exact trivial | exact hf ha hb

theorem invert_sound {a : Option Bounds} {x : ℝ} (ha : Holds a x) :
    Holds (invert a) x⁻¹ := by
  cases a with
  | none => trivial
  | some a =>
    by_cases hp : 0 < a.lo
    · simp only [invert,ite_eq_left hp,Holds]
      exact Exact.Interval.Rounded.outward_contains _ _ (positiveInvBounds_contains hp ha)
    · simp [invert,hp,Holds]

abbrev Certified := {p : ℝ × Option Bounds // Holds p.2 p.1}

noncomputable def certOps : Ops Certified where
  num t := ⟨(t, intervalOps.num t),Exact.Interval.Rounded.outward_contains _ _ (pointBounds_contains t)⟩
  add a b := ⟨(a.val.1+b.val.1,intervalOps.add a.val.2 b.val.2),
    combine_sound (fun h k => addBounds_contains h k) a.property b.property⟩
  sub a b := ⟨(a.val.1-b.val.1,intervalOps.sub a.val.2 b.val.2),
    combine_sound (fun h k => subBounds_contains h k) a.property b.property⟩
  mul a b := ⟨(a.val.1*b.val.1,intervalOps.mul a.val.2 b.val.2),
    combine_sound (fun h k => Exact.Interval.Rounded.outward_contains _ _ (mulBounds_contains h k))
      a.property b.property⟩
  inv a := ⟨(a.val.1⁻¹,intervalOps.inv a.val.2),invert_sound a.property⟩

theorem formula_sound {s u v : ℝ} {S U V : Bounds} (hs : Contains S s)
    (hu : Contains U u) (hv : Contains V v) :
    Holds (formula intervalOps (some S) (some U) (some V)) (formula realOps s u v) :=
  (formula certOps ⟨(s,some S),hs⟩ ⟨(u,some U),hu⟩ ⟨(v,some V),hv⟩).property

structure Cell where
  s : Bounds
  u : Bounds
  v : Bounds

def Cell.mem (b : Cell) (s u v : ℝ) := Contains b.s s ∧ Contains b.u u ∧ Contains b.v v

inductive Axis | s | u | v

def Axis.next : Axis → Axis | .s => .u | .u => .v | .v => .s

def half (b : Bounds) (right : Bool) : Bounds :=
  let m := (b.lo+b.hi)/2
  if right then ⟨m,b.hi⟩ else ⟨b.lo,m⟩

def child (b : Cell) (a : Axis) (right : Bool) : Cell :=
  match a with
  | .s => { b with s := half b.s right }
  | .u => { b with u := half b.u right }
  | .v => { b with v := half b.v right }

private theorem halves {b : Bounds} {x : ℝ} (h : Contains b x) :
    Contains (half b false) x ∨ Contains (half b true) x := by
  by_cases hm : x ≤ (((b.lo+b.hi)/2 : ℚ) : ℝ)
  · exact Or.inl ⟨h.1,hm⟩
  · exact Or.inr ⟨(lt_of_not_ge hm).le,h.2⟩

theorem child_mem {b : Cell} {s u v : ℝ} (a : Axis) (h : b.mem s u v) :
    (child b a false).mem s u v ∨ (child b a true).mem s u v := by
  obtain ⟨hs,hu,hv⟩ := h
  cases a with
  | s =>
    rcases halves hs with h|h
    · exact Or.inl ⟨h,hu,hv⟩
    · exact Or.inr ⟨h,hu,hv⟩
  | u =>
    rcases halves hu with h|h
    · exact Or.inl ⟨hs,h,hv⟩
    · exact Or.inr ⟨hs,h,hv⟩
  | v =>
    rcases halves hv with h|h
    · exact Or.inl ⟨hs,hu,h⟩
    · exact Or.inr ⟨hs,hu,h⟩

def positive (b : Cell) : Bool :=
  match formula intervalOps (some b.s) (some b.u) (some b.v) with
  | some a => decide (0 < a.lo)
  | none => false

/-- Bisect the actual common-switch chart until each surviving cell
passes its local interval test. -/
def walkWith (valid : Cell → Bool) (fuel : ℕ) (a : Axis) (b : Cell) : Bool :=
  if b.v.hi < b.u.lo then true else if valid b then true else
    match fuel with
    | 0 => false
    | k+1 => walkWith valid k a.next (child b a false) && walkWith valid k a.next (child b a true)

def walk : ℕ → Axis → Cell → Bool := walkWith positive

theorem separates {s u v : ℝ} {b : Cell} (h : b.mem s u v) (ho : b.v.hi < b.u.lo)
    (huv : u ≤ v) : False := by
  have hh : (b.v.hi : ℝ) < (b.u.lo : ℝ) := by exact_mod_cast ho
  linarith only [hh,h.2.2.2,h.2.1.1,huv]

private theorem positive_sound {s u v : ℝ} {b : Cell} (h : b.mem s u v) (hp : positive b = true) :
    0 < formula realOps s u v := by
  obtain ⟨hs,hu,hv⟩ := h
  have hc := formula_sound hs hu hv
  cases he : formula intervalOps (some b.s) (some b.u) (some b.v) with
  | none => simp [positive,he] at hp
  | some w =>
    have hp' : 0 < w.lo := by simpa [positive,he] using hp
    rw [he] at hc
    exact (show (0:ℝ) < w.lo by exact_mod_cast hp').trans_le hc.1

theorem walkWith_sound {s u v : ℝ} {q : Prop} (huv : u ≤ v) (valid : Cell → Bool)
    (sound : ∀ b, b.mem s u v → valid b = true → q) (k : ℕ) (a : Axis) (b : Cell)
    (h : b.mem s u v) (hw : walkWith valid k a b = true) : q := by
  induction k generalizing a b with
  | zero =>
    by_cases ho : b.v.hi < b.u.lo
    · exact (separates h ho huv).elim
    · have hp : valid b = true := by simpa [walkWith,ho] using hw
      exact sound b h hp
  | succ k ih =>
    by_cases ho : b.v.hi < b.u.lo
    · exact (separates h ho huv).elim
    by_cases hp : valid b = true
    · exact sound b h hp
    have hb : valid b = false := Bool.eq_false_iff.mpr hp
    have hh : walkWith valid k a.next (child b a false) = true ∧
        walkWith valid k a.next (child b a true) = true := by
      rw [walkWith,ite_eq_right ho,hb] at hw
      exact Bool.and_eq_true_iff.mp hw
    rcases child_mem a h with hm | hm
    · exact ih a.next _ hm hh.1
    · exact ih a.next _ hm hh.2

theorem walk_sound {s u v : ℝ} (huv : u ≤ v) (k : ℕ) (a : Axis) (b : Cell)
    (h : b.mem s u v) (hw : walk k a b = true) : 0 < formula realOps s u v :=
  walkWith_sound huv positive (fun _ => positive_sound) k a b h hw

def signed (pos : Bool) : Bounds := if pos then ⟨0,1⟩ else ⟨-1,0⟩
def initial (a b : Bool) : Cell := ⟨⟨0,1⟩, signed a, signed b⟩

theorem mem_sign {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    ∃ a : Bool, Contains (signed a) x := by
  by_cases h : 0 ≤ x
  · exact ⟨true,by simpa [signed,Contains] using And.intro h hx.2⟩
  · exact ⟨false,by simpa [signed,Contains] using And.intro hx.1 (le_of_not_ge h)⟩

theorem rational_support_of_check (checked : ∀ a b : Bool, walk 35 .s (initial a b) = true)
    {s u v : ℝ} (hs : s ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Icc (-1) 1) (hv : v ∈ Set.Icc (-1) 1) (huv : u ≤ v) :
    0 < formula realOps s u v := by
  obtain ⟨a,ha⟩ := mem_sign hu
  obtain ⟨b,hb⟩ := mem_sign hv
  exact walk_sound huv 35 .s (initial a b)
    ⟨by simpa [initial,Contains] using hs,ha,hb⟩ (checked a b)

end DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.Scalar
