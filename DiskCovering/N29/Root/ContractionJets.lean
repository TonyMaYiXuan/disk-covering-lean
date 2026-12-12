module

public import DiskCovering.N29.Root.ContractionContacts
public import DiskCovering.N29.Root.AffineDirectionalDerivative
public import DiskCovering.Exact.Interval.ArithmeticDeriv
public import DiskCovering.Exact.Interval.IntervalRounded

@[expose] public section

/-! A coordinate derivative and a value on an explicit rational box, for
the actual N29 contact formulas including the outward seam square root. -/
namespace DiskCovering.N29.Root.Contraction.Jets
open Exact.Interval (deriv_inv_form deriv_sqrt_form)
open Exact.Interval

inductive Expr where
  | input (i : Ix)
  | lit (q : ℚ)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)
  | sqrt (a : Expr)

namespace Expr
instance (n : Nat) : OfNat Expr n := ⟨.lit n⟩
instance : Add Expr := ⟨.add⟩
instance : Neg Expr := ⟨.neg⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Mul Expr := ⟨.mul⟩
instance : Div Expr := ⟨fun a b => a * b.inv⟩

noncomputable def val (e : Expr) (x : State) : ℝ :=
  match e with
  | .input i => x i
  | .lit q => q
  | .add a b => a.val x+b.val x
  | .neg a => -(a.val x)
  | .mul a b => a.val x*b.val x
  | .inv a => (a.val x)⁻¹
  | .sqrt a => Real.sqrt (a.val x)

/-- Drop identically zero variation terms before evaluating higher derivatives. -/
def literalZero : Expr → Bool
  | .lit q => q == 0
  | _ => false

def plus (a b : Expr) : Expr :=
  if a.literalZero then b else if b.literalZero then a else .add a b

def times (a b : Expr) : Expr :=
  if a.literalZero || b.literalZero then .lit 0 else .mul a b

def minus (a : Expr) : Expr := if a.literalZero then .lit 0 else .neg a

private theorem zero_val {a : Expr} (h : a.literalZero = true) (x : State) : a.val x = 0 := by
  cases a <;> simp_all [literalZero,val]

@[simp] theorem plus_val (a b : Expr) (x : State) :
    (plus a b).val x = a.val x+b.val x := by
  unfold plus
  split
  next h => simp [zero_val h]
  next =>
    split
    next h => simp [zero_val h]
    next => rfl

@[simp] theorem times_val (a b : Expr) (x : State) :
    (times a b).val x = a.val x*b.val x := by
  unfold times
  split
  next h =>
    rcases Bool.or_eq_true_iff.mp h with h|h <;> simp [val,zero_val h]
  next => rfl

@[simp] theorem minus_val (a : Expr) (x : State) : (minus a).val x = -a.val x := by
  unfold minus
  split
  next h => simp [val,zero_val h]
  next => rfl

def diff (j : Ix) : Expr → Expr
  | .input i => .lit (if i = j then 1 else 0)
  | .lit _ => .lit 0
  | .add a b => plus (diff j a) (diff j b)
  | .neg a => minus (diff j a)
  | .mul a b => plus (times (diff j a) b) (times a (diff j b))
  | .inv a => minus (times (times (diff j a) a.inv) a.inv)
  | .sqrt a => times (diff j a) (Expr.inv (Expr.mul (.lit 2) a.sqrt))

structure Jet where
  v : Bounds
  d : Bounds
  deriving DecidableEq

def roundB := Exact.Interval.Rounded.outward (2^384)
def addB (a b : Bounds) := roundB (addBounds a b)
def mulB (a b : Bounds) := roundB (mulBounds a b)
def invB (a : Bounds) : Option Bounds :=
  let u := roundB ⟨a.hi⁻¹, a.lo⁻¹⟩
  if CheckInv a u then some u else none

def sqrtB (a : Bounds) : Option Bounds :=
  let scale : Nat := 2^384
  let floorSqrt := fun (v : ℚ) => Nat.sqrt ((v.num.toNat*scale^2)/v.den)
  let u : Bounds := ⟨((floorSqrt a.lo : Nat) : ℚ)/scale,
    ((floorSqrt a.hi+1 : Nat) : ℚ)/scale⟩
  if 0 < a.lo ∧ CheckSqrt a u then some u else none

private theorem addB_sound {a b : Bounds} {x y : ℝ} (hx : Contains a x)
    (hy : Contains b y) : Contains (addB a b) (x+y) :=
  Exact.Interval.Rounded.outward_contains _ _ (addBounds_contains hx hy)
private theorem mulB_sound {a b : Bounds} {x y : ℝ} (hx : Contains a x)
    (hy : Contains b y) : Contains (mulB a b) (x*y) :=
  Exact.Interval.Rounded.outward_contains _ _ (mulBounds_contains hx hy)

private theorem invB_sound {a b : Bounds} {x : ℝ} (hv : Contains a x)
    (hb : invB a = some b) : x ≠ 0 ∧ Contains b x⁻¹ := by
  dsimp only [invB] at hb
  split at hb
  next h =>
    cases hb
    exact ⟨Exact.Interval.ne_zero h.1 hv, Exact.Interval.inv h hv⟩
  next => contradiction

private theorem sqrtB_sound {a b : Bounds} {x : ℝ} (hv : Contains a x)
    (hb : sqrtB a = some b) : x ≠ 0 ∧ Contains b (Real.sqrt x) := by
  dsimp only [sqrtB] at hb
  split at hb
  next h =>
    cases hb
    exact ⟨Exact.Interval.ne_zero (Or.inl h.1) hv, Exact.Interval.sqrt h.2 hv⟩
  next => contradiction

def replay (input : Ix → Bounds) (j : Ix) : Expr → Option Jet
  | .input i => some ⟨input i,pointBounds (if i = j then 1 else 0)⟩
  | .lit n => some ⟨pointBounds n,pointBounds 0⟩
  | .add a b => do
    let s ← replay input j a
    let t ← replay input j b
    return ⟨addB s.v t.v, addB s.d t.d⟩
  | .neg a => do
    let s ← replay input j a
    return ⟨negBounds s.v, negBounds s.d⟩
  | .mul a b => do
    let s ← replay input j a
    let t ← replay input j b
    return ⟨mulB s.v t.v, addB (mulB s.d t.v) (mulB s.v t.d)⟩
  | .inv a => do
    let s ← replay input j a
    let w ← invB s.v
    return ⟨w, negBounds (mulB (mulB s.d w) w)⟩
  | .sqrt a => do
    let s ← replay input j a
    let w ← sqrtB s.v
    let iw ← invB (mulB (pointBounds 2) w)
    return ⟨w, mulB s.d iw⟩

private def Sound (e : Expr) (x : State) (j : Ix) (s : Jet) : Prop :=
  DifferentiableAt ℝ e.val x ∧ Contains s.v (e.val x) ∧ ∃ d : ℝ,
    HasDerivAt (fun t => e.val (Function.update x j t)) d (x j) ∧ Contains s.d d ∧ (diff j e).val x = d

private theorem replay_sound_aux (input : Ix → Bounds) {x : State} (hx : ∀ i, Contains (input i) (x i))
    (j : Ix) (e : Expr) {s : Jet} (hs : replay input j e = some s) : Sound e x j s := by
  induction e generalizing s with
  | input i =>
    cases hs
    refine ⟨by dsimp [val]; fun_prop, hx i, ?_⟩
    by_cases h : i = j
    · subst i
      refine ⟨1, ?_, ?_⟩
      · simpa [val] using hasDerivAt_id' (x j)
      · simp [pointBounds,Contains,diff,val]
    · refine ⟨0, ?_, ?_⟩
      · simpa [val, Function.update_of_ne h] using hasDerivAt_const (x j) (x i)
      · simp [pointBounds,Contains,diff,val,h]
  | lit n =>
    cases hs
    exact ⟨differentiableAt_const _, pointBounds_contains n, 0, hasDerivAt_const _ _, by simp [pointBounds,Contains,diff,val]⟩
  | add a b ha hb =>
    cases hu : replay input j a with
    | none => simp [replay,hu] at hs
    | some u =>
      cases hv : replay input j b with
      | none => simp [replay,hu,hv] at hs
      | some v =>
        simp [replay,hu,hv] at hs
        subst s
        obtain ⟨hf,hu',p,hd,hp,dp⟩ := ha hu
        obtain ⟨hg,hv',q,he,hq,dq⟩ := hb hv
        exact ⟨hf.add hg, addB_sound hu' hv', p+q, hd.add he, addB_sound hp hq, by simp [diff,dp,dq]⟩
  | neg a ha =>
    cases hu : replay input j a with
    | none => simp [replay,hu] at hs
    | some u =>
      simp [replay,hu] at hs
      subst s
      obtain ⟨hf,hv,p,hd,hp,dp⟩ := ha hu
      exact ⟨hf.neg, negBounds_contains hv, -p, hd.neg, negBounds_contains hp, by simp [diff,dp]⟩
  | mul a b ha hb =>
    cases hu : replay input j a with
    | none => simp [replay,hu] at hs
    | some u =>
      cases hv : replay input j b with
      | none => simp [replay,hu,hv] at hs
      | some v =>
        simp [replay,hu,hv] at hs
        subst s
        obtain ⟨hf,hu',p,hd,hp,dp⟩ := ha hu
        obtain ⟨hg,hv',q,he,hq,dq⟩ := hb hv
        refine ⟨hf.mul hg, mulB_sound hu' hv', p*b.val x+a.val x*q, ?_,
          addB_sound (mulB_sound hp hv') (mulB_sound hu' hq), by simp [diff,dp,dq]⟩
        simpa only [val, Function.update_eq_self] using hd.fun_mul he
  | inv a ha =>
    cases hu : replay input j a with
    | none => simp [replay,hu] at hs
    | some u =>
      cases hw : invB u.v with
      | none => simp [replay,hu,hw] at hs
      | some w =>
        simp [replay,hu,hw] at hs
        subst s
        obtain ⟨hf,hv,p,hd,hp,dp⟩ := ha hu
        obtain ⟨hn,hw'⟩ := invB_sound hv hw
        refine ⟨hf.inv hn, hw', -(p*(a.val x)⁻¹*(a.val x)⁻¹), ?_,
          negBounds_contains (mulB_sound (mulB_sound hp hw') hw'), by simp [diff,val,dp]⟩
        simpa [val] using Exact.Interval.deriv_inv_form hd (by simpa using hn)
  | sqrt a ha =>
    cases hu : replay input j a with
    | none => simp [replay,hu] at hs
    | some u =>
      cases hw : sqrtB u.v with
      | none => simp [replay,hu,hw] at hs
      | some w =>
        cases hi : invB (mulB (pointBounds 2) w) with
        | none => simp [replay,hu,hw,hi] at hs
        | some iw =>
          simp [replay,hu,hw,hi] at hs
          subst s
          obtain ⟨hf,hv,p,hd,hp,dp⟩ := ha hu
          obtain ⟨hn,hw'⟩ := sqrtB_sound hv hw
          have htwo : Contains (pointBounds 2) (2 : ℝ) := by simp [pointBounds,Contains]
          have hrec := (invB_sound (mulB_sound htwo hw') hi).2
          refine ⟨hf.sqrt hn, hw', p*(2*Real.sqrt (a.val x))⁻¹, ?_, mulB_sound hp hrec, by simp [diff,val,dp]⟩
          simpa [val] using Exact.Interval.deriv_sqrt_form hd (by simpa using hn)

/-- Both entries refer to the same original real expression and state. -/
theorem replay_sound (input : Ix → Bounds) {x : State} (hx : ∀ i, Contains (input i) (x i))
    (j : Ix) (e : Expr) {s : Jet} (hs : replay input j e = some s) :
    Contains s.v (e.val x) ∧ Contains s.d ((fderiv ℝ e.val x) (Pi.single j (1 : ℝ))) := by
  obtain ⟨hf,hv,d,hd,hslope,_⟩ := replay_sound_aux input hx j e hs
  have he := (DiskCovering.N29.Root.AffineDirectionalDerivative.coordinate_hasDerivAt hf j).unique hd
  exact ⟨hv, he.symm ▸ hslope⟩

theorem symbolic_deriv (input : Ix → Bounds) {x : State} (hx : ∀ i, Contains (input i) (x i))
    (j : Ix) (e : Expr) {s : Jet} (hs : replay input j e = some s) :
    (fderiv ℝ e.val x) (Pi.single j (1 : ℝ)) = (diff j e).val x := by
  obtain ⟨hf,_,d,hd,_,hval⟩ := replay_sound_aux input hx j e hs
  exact ((DiskCovering.N29.Root.AffineDirectionalDerivative.coordinate_hasDerivAt hf j).unique hd).trans hval.symm

theorem slope_on_update (input : Ix → Bounds) {x : State} (hx : ∀ i, Contains (input i) (x i))
    (j : Ix) (e : Expr) {s : Jet} (hs : replay input j e = some s) :
    ∃ d : ℝ, HasDerivAt (fun t => e.val (Function.update x j t)) d (x j) ∧ Contains s.d d := by
  obtain ⟨_,_,d,hd,hslope,_⟩ := replay_sound_aux input hx j e hs
  exact ⟨d,hd,hslope⟩

end Expr

end DiskCovering.N29.Root.Contraction.Jets
