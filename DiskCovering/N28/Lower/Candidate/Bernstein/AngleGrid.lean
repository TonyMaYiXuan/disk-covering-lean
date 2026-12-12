module

public import DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev
public import DiskCovering.Exact.Interval.HighPrecisionTrig

@[expose] public section

namespace DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid
open Exact.Interval DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev

def capQ : ℚ := 455374341/10^9

/-- Outward compression keeps doubling formulas and their products short. -/
def roundB (b : Bounds) : Bounds :=
  ⟨(⌊b.lo*10^46⌋ : ℚ)/10^46,(⌈b.hi*10^46⌉ : ℚ)/10^46⟩

theorem round_sound {b : Bounds} {x : ℝ} (h : Contains b x) : Contains (roundB b) x := by
  apply subset _ h
  constructor
  · exact (div_le_iff₀ (by norm_num)).mpr (Int.floor_le _)
  · exact (le_div_iff₀ (by norm_num)).mpr (Int.le_ceil _)

def small (q : ℚ) (f : ℚ → ℚ) : Bounds :=
  roundB ⟨f q-Exact.Interval.HighPrecisionTrig.taylorError,f q+Exact.Interval.HighPrecisionTrig.taylorError⟩

theorem small_sound (q : ℚ) (h : |q| ≤ 2) :
    Contains (small q Exact.Interval.RationalTrig.sinTaylor) (Real.sin q) ∧
    Contains (small q Exact.Interval.RationalTrig.cosTaylor) (Real.cos q) := by
  have hs := Exact.Interval.RationalTrig.sinTaylor_error_bound q 2 (by norm_num) (by norm_num) h
  have hc := Exact.Interval.RationalTrig.cosTaylor_error_bound q 2 (by norm_num) (by norm_num) h
  change |Real.sin q-(Exact.Interval.RationalTrig.sinTaylor q:ℝ)| ≤ (Exact.Interval.HighPrecisionTrig.taylorError:ℝ) at hs
  change |Real.cos q-(Exact.Interval.RationalTrig.cosTaylor q:ℝ)| ≤ (Exact.Interval.HighPrecisionTrig.taylorError:ℝ) at hc
  constructor
  all_goals
    apply round_sound
    unfold Contains
    push_cast
    first | constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2]
          | constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]

def twice (v : Bounds × Bounds) : Bounds × Bounds :=
  (scaleBounds (mulBounds v.1 v.2) 2, subBounds (mulBounds v.2 v.2) (mulBounds v.1 v.1))

theorem twice_sound {v : Bounds × Bounds} {a : ℝ}
    (h : Contains v.1 (Real.sin a) ∧ Contains v.2 (Real.cos a)) :
    Contains (twice v).1 (Real.sin (2*a)) ∧ Contains (twice v).2 (Real.cos (2*a)) := by
  rw [Real.sin_two_mul,Real.cos_two_mul']
  constructor
  · have hs := scaleBounds_contains (mulBounds_contains h.1 h.2) 2
    change Contains (twice v).1 _ at hs
    convert hs using 1
    push_cast
    ring
  · simpa [twice,pow_two] using subBounds_contains (mulBounds_contains h.2 h.2) (mulBounds_contains h.1 h.1)

structure Key where
  moment : Fin 29
  span : Fin 2
  mid : Fin 3
  deriving DecidableEq, Inhabited

def K (p : Key) : Int := (p.moment.val:Int)-14
def M (p : Key) : Int := (p.mid.val:Int)-2
def span (p : Key) : ℚ := (p.span.val:ℚ)+1
def arg (p : Key) : ℚ := (K p:ℚ)*capQ/4
noncomputable def center (p : Key) : ℝ := (K p:ℝ)*(capQ:ℝ)+(M p:ℝ)*Real.pi
noncomputable def radius (p : Key) : ℝ := (span p:ℝ)*(16*(capQ:ℝ)-2*Real.pi)/2

def samples : Vector (Bounds × Bounds) 29 := Vector.ofFn fun i =>
  let q := (((i.val:Int)-14: Int):ℚ)*capQ/4
  twice (twice (small q Exact.Interval.RationalTrig.sinTaylor, small q Exact.Interval.RationalTrig.cosTaylor))

def trig (p : Key) : Bounds × Bounds :=
  let v := samples[p.moment.val]
  (scaleBounds v.1 ((-1:ℚ)^(M p)),scaleBounds v.2 ((-1:ℚ)^(M p)))

theorem trig_sound (p : Key) :
    Contains (trig p).1 (Real.sin (center p)) ∧ Contains (trig p).2 (Real.cos (center p)) := by
  have ha : ∀ j : Fin 29, |((j.val:ℚ)-14)*capQ/4| ≤ 2 := by decide +kernel
  have harg : |arg p| ≤ 2 := by
    unfold arg K
    push_cast
    exact ha p.moment
  let v := (small (arg p) Exact.Interval.RationalTrig.sinTaylor,small (arg p) Exact.Interval.RationalTrig.cosTaylor)
  have h := twice_sound (v:=twice v) (twice_sound (v:=v) (small_sound (arg p) harg))
  have hid : 2*(2*(arg p:ℝ))=(K p:ℝ)*(capQ:ℝ) := by push_cast [arg]; ring
  rw [hid] at h
  have hs : samples[p.moment.val] = twice (twice v) := by
    simp only [samples, Vector.getElem_ofFn]
    rfl
  simp only [center,Real.sin_add_int_mul_pi,Real.cos_add_int_mul_pi]
  simp only [trig, hs]
  constructor
  · simpa only [Rat.cast_zpow, Rat.cast_neg, Rat.cast_one, mul_comm] using
      scaleBounds_contains h.1 ((-1:ℚ) ^ M p)
  · simpa only [Rat.cast_zpow, Rat.cast_neg, Rat.cast_one, mul_comm] using
      scaleBounds_contains h.2 ((-1:ℚ) ^ M p)

def rBox (p : Key) : Bounds := scaleBounds
  (subBounds (pointBounds (16*capQ)) (scaleBounds Exact.Interval.HighPrecisionTrig.piBounds 2)) (span p/2)

theorem rBox_pos (p : Key) : 0 ≤ (rBox p).lo := by
  have h : ∀ b : Fin 2, 0 ≤ (rBox ⟨0,b,0⟩).lo := by decide +kernel
  exact h p.span

theorem rBox_sound (p : Key) : Contains (rBox p) (radius p) := by
  have h := scaleBounds_contains (subBounds_contains (pointBounds_contains (16*capQ))
    (scaleBounds_contains Exact.Interval.HighPrecisionTrig.piBounds_contains 2)) (span p/2)
  change Contains (rBox p) _ at h
  convert h using 1
  unfold radius
  push_cast
  ring

def absB (b : Bounds) : Bounds := ⟨0,absUpper b⟩
theorem abs_sound {b : Bounds} {x : ℝ} (hx : Contains b x) : Contains (absB b) |x| :=
  ⟨by simp [absB], absUpper_sound hx⟩

def rest (r : Bounds) (ks : List Nat) : Bounds :=
  ks.foldr (fun k t => addBounds (absB (coeffB r k)) t)
    (scaleBounds (nonnegativePowBounds r 13) (1/6227020800))

def errorB (p : Key) : Bounds :=
  let r := rBox p
  let sc := trig p
  addBounds (mulBounds (absB sc.2) (rest r [4,6,8,10,12]))
    (mulBounds (absB sc.1) (rest r [3,5,7,9,11]))

private theorem c_sound (p : Key) (k : ℕ) :
    Contains (coeffB (rBox p) k) (coeff (radius p) k) :=
  coeffB_sound (rBox_pos p) (rBox_sound p) k

private theorem rest_sound (p : Key) (ks : List ℕ) :
    Contains (rest (rBox p) ks)
      (ks.foldr (fun k t => |coeff (radius p) k| + t) ((radius p)^13/6227020800)) := by
  induction ks with
  | nil =>
    have h := scaleBounds_contains (nonnegativePowBounds_contains (rBox_pos p) (rBox_sound p) 13)
      (1/6227020800)
    simpa only [rest, List.foldr_nil, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_inv, div_eq_mul_inv,
      one_mul] using h
  | cons k ks ih =>
    exact addBounds_contains (abs_sound (c_sound p k)) ih

theorem error_sound (p : Key) : Contains (errorB p) (err (radius p) (center p)) := by
  have hsc := trig_sound p
  have hc := mulBounds_contains (abs_sound hsc.2) (rest_sound p [4,6,8,10,12])
  have hs := mulBounds_contains (abs_sound hsc.1) (rest_sound p [3,5,7,9,11])
  have h := addBounds_contains hc hs
  change Contains (errorB p) _ at h
  simpa only [err, cosTail, sinTail, List.foldr_cons, List.foldr_nil, add_assoc] using h

/-- The six possible pairs of signed simplex vertices, modulo exchange. -/
def pair : Fin 6 → Int × Int := ![(0,0),(0,-1),(-1,-1),(1,0),(1,-1),(1,1)]

def linearB (p : Key) (sg : Bool) (v : Fin 6) : Bounds :=
  let a : ℚ := if sg then 1 else -1
  let sc := trig p
  let r := rBox p
  let ij := pair v
  let y₀ := scaleBounds (mulBounds sc.2 (subBounds (coeffB r 0) (coeffB r 2))) a
  let y₁ := scaleBounds (mulBounds sc.1 (coeffB r 1)) (-a*((ij.1:ℚ)+ij.2)/2)
  let y₂ := scaleBounds (mulBounds sc.2 (coeffB r 2)) (2*a*ij.1*ij.2)
  addBounds (addBounds (subBounds y₀ (errorB p)) y₁) y₂

noncomputable def unitValue (p : Key) (sg : Bool) (v : Fin 6) : ℝ :=
  let a : ℝ := if sg then 1 else -1
  let c := center p
  let R := radius p
  let ij := pair v
  a*Real.cos c*(coeff R 0-coeff R 2)-err R c -
    a*Real.sin c*coeff R 1*((ij.1:ℝ)+ij.2)/2 +
    2*a*Real.cos c*coeff R 2*ij.1*ij.2

theorem linear_sound (p : Key) (sg : Bool) (v : Fin 6) :
    Contains (linearB p sg v) (unitValue p sg v) := by
  have SC := trig_sound p
  let a : ℚ := if sg then 1 else -1
  let ij := pair v
  have t0 := scaleBounds_contains (mulBounds_contains SC.2
    (subBounds_contains (c_sound p 0) (c_sound p 2))) a
  have t1 := scaleBounds_contains (mulBounds_contains SC.1 (c_sound p 1))
    (-a*((ij.1:ℚ)+ij.2)/2)
  have t2 := scaleBounds_contains (mulBounds_contains SC.2 (c_sound p 2))
    (2*a*ij.1*ij.2)
  have h := addBounds_contains (addBounds_contains (subBounds_contains t0 (error_sound p)) t1) t2
  change Contains (linearB p sg v) _ at h
  convert h using 1
  unfold unitValue
  cases sg <;> simp only [a, ij, Bool.false_eq_true, ↓reduceIte, Rat.cast_neg, Rat.cast_mul,
    Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one] <;> ring

/- The tables live at closed constants. Each transcendental enclosure is computed
once per geometric key instead of once per Fourier mode or anchor pair. -/
def grid : Vector (Vector (Vector ((Vector ℚ 6) × (Vector ℚ 6)) 3) 2) 29 :=
  Vector.ofFn fun k => Vector.ofFn fun r => Vector.ofFn fun m =>
    let p : Key := ⟨k,r,m⟩
    let row := fun s => Vector.ofFn (fun v : Fin 6 => (roundB (linearB p s v)).lo)
    (row false,row true)

def atKey (p : Key) (s : Bool) (v : Fin 6) : ℚ :=
  let row := grid[p.moment.val][p.span.val][p.mid.val]
  (if s then row.2 else row.1)[v.val]

theorem atKey_sound (p : Key) (s : Bool) (v : Fin 6) : (atKey p s v : ℝ) ≤ unitValue p s v := by
  have he : atKey p s v=(roundB (linearB p s v)).lo := by
    rcases p with ⟨k,r,m⟩
    cases s <;> simp [atKey,grid]
  rw [he]
  exact (round_sound (linear_sound p s v)).1

end DiskCovering.N28.Lower.Candidate.Bernstein.AngleGrid
