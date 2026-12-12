module

public import DiskCovering.N26.Lower.Candidate.ResponseData
public import DiskCovering.N26.Lower.Candidate.FourDirections
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N26.Lower.Candidate.ResponseData
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Response
open Exact.Interval
open scoped BigOperators

def cap : ℚ := 37705402307/500000000000

def arc (k : Anchor) : Bounds :=
  ⟨max 0 (1 - (16-(k.val:ℚ))*cap),min 1 ((k.val:ℚ)*cap)⟩

def sample (t : ℚ) : Bounds :=
  let mid := (6283185307/10^9 : ℚ)*t
  ⟨Exact.Interval.RationalTrig.cosTaylor mid-1/10^8,Exact.Interval.RationalTrig.cosTaylor mid+1/10^8⟩

theorem sample_contains {t : ℚ} (ht : 0 ≤ t ∧ t ≤ 1/2) :
    Contains (sample t) (Real.cos (2*Real.pi*(t:ℝ))) := by
  let q := (6283185307/10^9 : ℚ)*t
  have hr0 : 0 ≤ (t:ℝ) := by exact_mod_cast ht.1
  have hr1 : (t : ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 ht.2
  have hq0 : 0 ≤ q := mul_nonneg (by norm_num) ht.1
  have hq : |q| ≤ 7 := by
    rw [abs_of_nonneg hq0]
    dsimp only [q]
    linarith only [ht.2]
  have error := Exact.Interval.RationalTrig.cosRadian_enclosed q hq
  have hoff₀ : 0 ≤ 2*Real.pi - 6283185307/10^9 := by linarith only [Real.pi_gt_d20]
  have hoff₁ : 2*Real.pi - 6283185307/10^9 ≤ 2/10^9 := by linarith only [Real.pi_lt_d20]
  have hscale₀ := mul_nonneg hoff₀ hr0
  have hscale₁ := mul_le_mul_of_nonneg_right hoff₁ hr0
  have hscale₂ := mul_le_mul_of_nonneg_left hr1 (by norm_num : (0 : ℝ) ≤ 2/10^9)
  have hd : |2*Real.pi*(t:ℝ) - (q:ℝ)| ≤ 1/10^9 := by
    dsimp [q]
    push_cast
    apply _root_.abs_le.mpr
    constructor <;> nlinarith only [hscale₀,hscale₁,hscale₂]
  have h := _root_.abs_le.mp ((Real.abs_cos_sub_cos_le _ _).trans hd)
  change ((Exact.Interval.RationalTrig.cosTaylor q-1/10^8 : ℚ):ℝ) ≤ _ ∧ _ ≤ ((Exact.Interval.RationalTrig.cosTaylor q+1/10^8 : ℚ):ℝ)
  dsimp [Exact.Interval.RationalTrig.cosRadianBounds,Exact.Interval.RationalTrig.radianError] at error
  push_cast at error ⊢
  constructor <;> linarith [error.1,error.2,h.1,h.2]

/-- Intersect the turn interval with a monotonic half-wave.  An empty
    intersection contributes neutral outer endpoints when taking the hull. -/
def piece (s : Bounds) (b : ℚ) (flip : Bool) : Bounds :=
  let l := max s.lo b
  let u := min s.hi (b+1/2)
  if l≤u then
    let segment := Bounds.mk (sample (u-b)).lo (sample (l-b)).hi
    if flip then negBounds segment else segment
  else ⟨1,-1⟩

def hull (a b : Bounds) : Bounds := ⟨min a.lo b.lo,max a.hi b.hi⟩

private theorem piece_sound (s : Bounds) (b : ℚ) (fl : Bool) (t : ℝ) (ht : Contains s t)
    (hl : (b:ℝ) ≤ t) (hu : t ≤ (b:ℝ)+1/2) :
    Contains (piece s b fl) (if fl then -Real.cos (2*Real.pi*(t-b)) else Real.cos (2*Real.pi*(t-b))) := by
  let l := max s.lo b
  let u := min s.hi (b+1/2)
  have hleft : (l:ℝ) ≤ t := by dsimp [l]; push_cast; exact max_le ht.1 hl
  have hright : t ≤ (u:ℝ) := by dsimp [u]; push_cast; exact le_min ht.2 hu
  have hlu : l≤u := by exact_mod_cast hleft.trans hright
  have hlb : b≤l := le_max_right _ _
  have hub : u≤b+1/2 := min_le_right _ _
  have hsl := sample_contains (t:=l-b) ⟨sub_nonneg.mpr hlb,by linarith⟩
  have hsu := sample_contains (t:=u-b) ⟨by linarith,by linarith⟩
  have hblo : (b:ℝ) ≤ l := by exact_mod_cast hlb
  have hbhi : (u : ℝ) ≤ (b : ℝ)+1/2 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hub
  have inPi (v : ℝ) (h1 : (b:ℝ) ≤ v) (h2 : v ≤ (b:ℝ)+1/2) :
      2*Real.pi*(v-b) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h2)]
  have order (v w : ℝ) (hvw : v≤w) : 2*Real.pi*(v-b)≤2*Real.pi*(w-b) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hvw _) (by positivity)
  have ca := Real.antitoneOn_cos (inPi t hl hu) (inPi u (hl.trans hright) hbhi) (order _ _ hright)
  have cb := Real.antitoneOn_cos (inPi l hblo (hleft.trans hu)) (inPi t hl hu) (order _ _ hleft)
  rw [Rat.cast_sub] at hsl hsu
  have result : Contains ⟨(sample (u-b)).lo,(sample (l-b)).hi⟩ (Real.cos (2*Real.pi*(t-b))) :=
    ⟨hsu.1.trans ca,cb.trans hsl.2⟩
  unfold piece
  dsimp only
  rw [ite_eq_left hlu]
  cases fl
  · exact result
  · exact negBounds_contains result

private theorem hull_left (a b : Bounds) {v : ℝ} (h : Contains a v) : Contains (hull a b) v := by
  change ((min a.lo b.lo : ℚ):ℝ) ≤ v ∧ v ≤ ((max a.hi b.hi : ℚ):ℝ)
  push_cast
  exact ⟨(min_le_left _ _).trans h.1,h.2.trans (le_max_left _ _)⟩
private theorem hull_right (a b : Bounds) {v : ℝ} (h : Contains b v) : Contains (hull a b) v := by
  change ((min a.lo b.lo : ℚ):ℝ) ≤ v ∧ v ≤ ((max a.hi b.hi : ℚ):ℝ)
  push_cast
  exact ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩

def shifted (k : Anchor) (sine : Bool) : Bounds :=
  subBounds (arc k) (pointBounds (if sine then 1/4 else 0))

def trigWindow (k : Anchor) (sine : Bool) : Bounds :=
  let B := shifted k sine
  hull (piece B (-1/2) true) (hull (piece B 0 false) (piece B (1/2) true))

private theorem window_cos (k : Anchor) (sine : Bool) {t : ℝ} (h : Contains (shifted k sine) t)
    (hl : -(1/2:ℝ)≤t) (hu : t ≤ 1) : Contains (trigWindow k sine) (Real.cos (2*Real.pi*t)) := by
  let B := shifted k sine
  by_cases h0 : t≤0
  · apply hull_left
    have z := piece_sound B (-1/2) true t h (by norm_num; exact hl) (by norm_num; exact h0)
    have arg : 2*Real.pi*(t-((-1/2:ℚ):ℝ))=2*Real.pi*t+Real.pi := by push_cast; ring
    change Contains (piece B (-1/2) true) (-Real.cos (2*Real.pi*(t-((-1/2:ℚ):ℝ)))) at z
    rw [arg,Real.cos_add_pi,neg_neg] at z
    exact z
  · apply hull_right
    by_cases hh : t≤1/2
    · apply hull_left
      have z := piece_sound B 0 false t h (by exact_mod_cast (le_of_not_ge h0)) (by norm_num; exact hh)
      simpa using z
    · apply hull_right
      have z := piece_sound B (1/2) true t h (by norm_num; exact le_of_not_ge hh)
        (by norm_num; exact hu)
      have arg : 2*Real.pi*(t-((1/2:ℚ):ℝ))=2*Real.pi*t-Real.pi := by push_cast; ring
      change Contains (piece B (1/2) true) (-Real.cos (2*Real.pi*(t-((1/2:ℚ):ℝ)))) at z
      rw [arg,Real.cos_sub_pi,neg_neg] at z
      exact z

theorem trigWindow_sound (k : Anchor) (t : ℝ) (ht : Contains (arc k) t) :
    Contains (trigWindow k false) (Real.cos (2*Real.pi*t)) ∧
    Contains (trigWindow k true) (Real.sin (2*Real.pi*t)) := by
  have hlo : 0 ≤ ((arc k).lo : ℝ) :=
    Rat.cast_nonneg.mpr (le_max_left _ _)
  have hhi : ((arc k).hi : ℝ) ≤ 1 := by
    exact_mod_cast (min_le_left 1 ((k.val:ℚ)*cap))
  have t0 := hlo.trans ht.1
  have t1 := ht.2.trans hhi
  have p := subBounds_contains ht (pointBounds_contains (0:ℚ))
  have q := subBounds_contains ht (pointBounds_contains (1/4:ℚ))
  have hc := window_cos k false (t:=t) (by simpa [shifted] using p) (by linarith) t1
  have hs := window_cos k true (t:=t-(1/4:ℝ)) (by simpa [shifted] using q) (by linarith) (by linarith)
  have arg : 2*Real.pi*(t-1/4)=2*Real.pi*t-Real.pi/2 := by ring
  rw [arg,Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_add] at hs
  exact ⟨hc,hs⟩

end DiskCovering.N26.Lower.Candidate.Response

namespace DiskCovering.N26.Lower.Candidate.Response
open Geometry.Basic (sqNorm)
open Exact.Interval
open scoped BigOperators

def relative (ref j : Anchor) : Anchor :=
  ⟨(j.val+16-ref.val)%16,Nat.mod_lt _ (by decide)⟩

def responseBounds (p : Packet) (e : Rod) (j : Anchor) : Bounds :=
  ⟨coord p e j-1/10^8,coord p e j+1/10^8⟩

def projectionWindows : Array Bounds := Array.ofFn (fun i : Fin 32 =>
  trigWindow ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ (if 16 ≤ i.val then true else false))

def cell (k : Anchor) (s : Bool) : Bounds :=
  projectionWindows.getD (k.val + (if s then 16 else 0)) ⟨0,0⟩

theorem cell_spec (k : Anchor) (s : Bool) : cell k s=trigWindow k s := by
  have hk : k.val < 16 := k.isLt
  cases s
  · simp [cell,projectionWindows,Array.getD_eq_getD_getElem?,
      Nat.mod_eq_of_lt hk,show k.val < 32 by omega, show ¬ 16 ≤ k.val by omega]
  · simp [cell,projectionWindows,Array.getD_eq_getD_getElem?,
      show k.val + 16 < 32 by omega, show (k.val + 16) % 16 = k.val by omega]

def term (p : Packet) (e : Rod) (sine : Bool) (j : Anchor) : Bounds :=
  mulBounds (responseBounds p e j) (cell (relative (reference p e) j) sine)

def span (p : Packet) (e : Rod) (sine : Bool) : ℚ :=
  max (∑ j, (term p e sine j).hi) (-(∑ j, (term p e sine j).lo))

def capCheck (p : Packet) : Bool :=
  decide (∀ e : Rod, (span p e false)^2+(span p e true)^2 ≤ (27/10 : ℚ)*(11/200))

set_option maxRecDepth 8192 in
theorem cap_checked : capCheck proposal = true := by native_decide

/-- Physical angle differences supplied by the directed arc between two actual
    anchors.  Both trigonometric values are transported from the same turn. -/
def ArcDifferences (θ : Anchor → ℝ) : Prop :=
  ∀ a j : Anchor, ∃ t, Contains (arc (relative a j)) t ∧
    Real.cos (θ j-θ a)=Real.cos (2*Real.pi*t) ∧ Real.sin (θ j-θ a)=Real.sin (2*Real.pi*t)

noncomputable section

private theorem all_terms {p : Packet} {e : Rod} {D θ : Anchor → ℝ}
    (hb : ∀ j, Contains (responseBounds p e j) (D j)) (ht : ArcDifferences θ)
    (s : Bool) (j : Anchor) :
    Contains (term p e s j) (D j * (if s then Real.sin (θ j-θ (reference p e))
                                      else Real.cos (θ j-θ (reference p e)))) := by
  obtain ⟨t,hw,hc,hs⟩ := ht (reference p e) j
  apply mulBounds_contains (hb j)
  rw [cell_spec]
  obtain ⟨hc',hs'⟩ := trigWindow_sound _ t hw
  cases s
  · simpa [hc] using hc'
  · simpa [hs] using hs'

theorem rod_cap (e : Rod) (D θ : Anchor → ℝ) (s : ℝ) (hs : (11/200 : ℝ) ≤ s)
    (hb : ∀ j, Contains (responseBounds proposal e j) (D j)) (ht : ArcDifferences θ) :
    sqNorm (Energy.Harmonic.HarmonicFourier.point D θ) ≤ (27/10:ℝ)*s := by
  let r := reference proposal e
  let E := term proposal e
  have hsides := all_terms hb ht
  have first (b : Bool) : (∑ j, ((E b j).hi:ℝ)) ≤ (span proposal e b : ℝ) := by
    exact_mod_cast (le_max_left _ _ : _ ≤ span proposal e b)
  have second (b : Bool) : (∑ j, -((E b j).lo:ℝ)) ≤ (span proposal e b : ℝ) := by
    rw [Finset.sum_neg_distrib]
    exact_mod_cast (le_max_right _ _ : _ ≤ span proposal e b)
  have hbound := response_square_of_projections D θ r
    (fun j => ((E true j).hi:ℝ)) (fun j => -((E true j).lo:ℝ))
    (fun j => -((E false j).lo:ℝ)) (fun j => ((E false j).hi:ℝ))
    (span proposal e false) (span proposal e true)
    (fun j => (hsides false j).2) (fun j => neg_le_neg (hsides false j).1)
    (fun j => (hsides true j).2) (fun j => neg_le_neg (hsides true j).1)
    (first false) (second false) (first true) (second true)
  have hc := cap_checked
  unfold capCheck at hc
  have hq := (of_decide_eq_true hc) e
  have hR : ((span proposal e false:ℝ))^2+((span proposal e true:ℝ))^2 ≤ (27/10:ℝ)*(11/200) := by
    simpa only [Rat.cast_add,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).2 hq
  exact hbound.trans (hR.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))

end
end DiskCovering.N26.Lower.Candidate.Response
