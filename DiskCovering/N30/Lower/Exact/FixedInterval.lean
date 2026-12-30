module

public import DiskCovering.Exact.Interval.IntervalHorner
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic

@[expose] public section

/-!
Pure computable outward-rounded fixed-point integer intervals `FixedIv` at
power-of-two scale `S = 2^64`, together with kernel-checked real soundness
theorems for all elementary and inverse trigonometric primitives.

Design separation:
- The pure `Int`/`Nat` executable core avoids `ℚ` normalization in hot loops
  and can be mirrored directly into precompiled native kernels.
- Soundness proofs for `sqrt`, `asin`, `acos`, and `atan` never trust `Nat.sqrt`,
  Newton iteration, or bisection heuristics; they rely solely on explicit
  post-condition checks and exact real monotonicity (`sq`, `sin`, `cos`, `tan`).
- `pi` bounds derive directly from Mathlib's kernel-checked `Real.pi_gt_d20` /
  `Real.pi_lt_d20` using pure kernel proofs only.
-/

namespace DiskCovering.N30.Lower.Exact.FixedInterval

/-! ### Pure Computable Fixed-Point Core (`S = 2^64`) -/

/-- Fixed power-of-two scale `S = 2^64`. -/
def S : Int := 18446744073709551616

/-- Squared scale `S^2 = 2^128`. -/
def S2 : Int := S * S

/-- Certified 1-ULP endpoints for `π` at scale `2^64`. -/
def piLo : Int := 57952155664616982739
def piHi : Int := 57952155664616982740

/-- Certified 1-ULP endpoints for `π / 2` at scale `2^64`. -/
def halfPiLo : Int := 28976077832308491369
def halfPiHi : Int := 28976077832308491370

/-- Exact floor division `⌊a / d⌋` for positive `d > 0`. -/
@[inline] def fdivPos (a d : Int) : Int := a / d

/-- Exact ceiling division `⌈a / d⌉` for positive `d > 0`. -/
@[inline] def cdivPos (a d : Int) : Int := -((-a) / d)

/-- Outward-rounded fixed-point integer interval `[lo / S, hi / S]`. -/
structure FixedIv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace FixedIv

def zero : FixedIv := ⟨0, 0⟩
def one : FixedIv := ⟨S, S⟩
def pi : FixedIv := ⟨piLo, piHi⟩
def halfPi : FixedIv := ⟨halfPiLo, halfPiHi⟩
def twoPi : FixedIv := ⟨2 * piLo, 2 * piHi⟩

@[inline] def point (r : Int) : FixedIv := ⟨r, r⟩

@[inline] def ofInt (k : Int) : FixedIv := ⟨k * S, k * S⟩

/-- Exact outward-rounded rational fraction `num / den` (`den ≠ 0`). -/
def ofFrac (num den : Int) : FixedIv :=
  if 0 < den then
    ⟨fdivPos (num * S) den, cdivPos (num * S) den⟩
  else if den < 0 then
    ⟨fdivPos ((-num) * S) (-den), cdivPos ((-num) * S) (-den)⟩
  else
    zero

def ofRat (q : ℚ) : FixedIv := ofFrac q.num (q.den : Int)

@[inline] def add (a b : FixedIv) : FixedIv := ⟨a.lo + b.lo, a.hi + b.hi⟩

@[inline] def neg (a : FixedIv) : FixedIv := ⟨-a.hi, -a.lo⟩

@[inline] def sub (a b : FixedIv) : FixedIv := ⟨a.lo - b.hi, a.hi - b.lo⟩

@[inline] def scaleInt (k : Int) (a : FixedIv) : FixedIv :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

/-- Exact outward division by a positive integer `d > 0`. -/
@[inline] def divPosInt (a : FixedIv) (d : Int) : FixedIv :=
  ⟨fdivPos a.lo d, cdivPos a.hi d⟩

/-- Exact outward multiplication using all four corner products. -/
def mul (a b : FixedIv) : FixedIv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨fdivPos mn S, cdivPos mx S⟩

/-- Tight outward squaring (zero lower bound whenever `0 ∈ a`). -/
def sq (a : FixedIv) : FixedIv :=
  let l2 := a.lo * a.lo
  let h2 := a.hi * a.hi
  if a.lo ≤ 0 && 0 ≤ a.hi then
    ⟨0, cdivPos (max l2 h2) S⟩
  else
    ⟨fdivPos (min l2 h2) S, cdivPos (max l2 h2) S⟩

@[inline] def absMax (a : FixedIv) : Int :=
  max (a.lo.natAbs : Int) (a.hi.natAbs : Int)

@[inline] def hull (a b : FixedIv) : FixedIv :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

@[inline] def clampNonneg (a : FixedIv) : FixedIv :=
  ⟨max 0 a.lo, max 0 a.hi⟩

@[inline] def clampUnit (a : FixedIv) : FixedIv :=
  ⟨max (-S) a.lo, min S a.hi⟩

@[inline] def clamp (a : FixedIv) (lo hi : Int) : FixedIv :=
  ⟨max lo a.lo, min hi a.hi⟩

/-- Exact integer midpoint `⌊(lo + hi) / 2⌋` for binary subdivision. -/
@[inline] def midpoint (a : FixedIv) : Int := fdivPos (a.lo + a.hi) 2

/-- Half-width `max (m - lo) (hi - m)` around `m = a.midpoint`. -/
@[inline] def halfWidth (a : FixedIv) : Int :=
  max (a.midpoint - a.lo) (a.hi - a.midpoint)

/-- Split `[lo, hi]` into `[lo, m]` and `[m, hi]` at `m = a.midpoint`. -/
@[inline] def split (a : FixedIv) : FixedIv × FixedIv :=
  let m := a.midpoint
  (⟨a.lo, m⟩, ⟨m, a.hi⟩)

/-- Exact outward reciprocal, returning `none` if `0` may lie in `a`. -/
def inv (a : FixedIv) : Option FixedIv :=
  if 0 < a.lo && a.lo ≤ a.hi then
    some ⟨fdivPos S2 a.hi, cdivPos S2 a.lo⟩
  else if a.hi < 0 && a.lo ≤ a.hi then
    some ⟨fdivPos (-S2) (-a.hi), cdivPos (-S2) (-a.lo)⟩
  else
    none

/-- Exact outward division `a / b`, returning `none` if `0` may lie in `b`. -/
def div (a b : FixedIv) : Option FixedIv :=
  match inv b with
  | some bi => some (mul a bi)
  | none => none

/-- Helper upper integer square root `⌈√hs⌉` (untrusted: `sqrt` explicitly checks `hs ≤ h * h`). -/
def sqrtHiAux (hs : Nat) : Nat :=
  let h0 := Nat.sqrt hs
  if h0 * h0 < hs then h0 + 1 else h0

/-- Certified square root: explicitly verifies `l² ≤ a.lo * S` and `a.hi * S ≤ h²`. -/
def sqrt (a : FixedIv) : Option FixedIv :=
  if a.lo < 0 || a.hi < a.lo then
    none
  else
    let sNat := S.toNat
    let ls := a.lo.toNat * sNat
    let hs := a.hi.toNat * sNat
    let l := Nat.sqrt ls
    let h := sqrtHiAux hs
    if l * l ≤ ls && hs ≤ h * h then
      some ⟨(l : Int), (h : Int)⟩
    else
      none

/-! #### 25-Term Horner Sine and Cosine on `FixedIv` -/

def sinHornerAux (x2 : FixedIv) : Nat → FixedIv → FixedIv
  | 0, acc => acc
  | k + 1, acc =>
      let d : Int := (((2 * k + 2) * (2 * k + 3) : Nat) : Int)
      let term := divPosInt (mul acc x2) d
      sinHornerAux x2 k (sub one term)

def cosHornerAux (x2 : FixedIv) : Nat → FixedIv → FixedIv
  | 0, acc => acc
  | k + 1, acc =>
      let d : Int := (((2 * k + 1) * (2 * k + 2) : Nat) : Int)
      let term := divPosInt (mul acc x2) d
      cosHornerAux x2 k (sub one term)

def sinTaylorIv (x : FixedIv) : FixedIv :=
  mul x (sinHornerAux (sq x) 24 one)

def cosTaylorIv (x : FixedIv) : FixedIv :=
  cosHornerAux (sq x) 24 one

/-- Certified sine enclosure at the exact fixed-point value `r / S` (`|r| ≤ 7 * S`). -/
def sinPtRaw (r : Int) : FixedIv :=
  if -7 * S ≤ r && r ≤ 7 * S then
    let res := sinTaylorIv (point r)
    ⟨max (-S) (res.lo - 1), min S (res.hi + 1)⟩
  else
    ⟨-S, S⟩

/-- Certified cosine enclosure at the exact fixed-point value `r / S` (`|r| ≤ 7 * S`). -/
def cosPtRaw (r : Int) : FixedIv :=
  if -7 * S ≤ r && r ≤ 7 * S then
    let res := cosTaylorIv (point r)
    ⟨max (-S) (res.lo - 1), min S (res.hi + 1)⟩
  else
    ⟨-S, S⟩

/-- Exact outward sine enclosure over any `FixedIv` interval. -/
def sin (a : FixedIv) : FixedIv :=
  if a.lo < -7 * S || 7 * S < a.hi || a.hi < a.lo then
    ⟨-S, S⟩
  else
    let sa := sinPtRaw a.lo
    let sb := sinPtRaw a.hi
    let lo0 := min sa.lo sb.lo
    let hi0 := max sa.hi sb.hi
    let hitMax :=
      (a.lo ≤ -3 * halfPiLo && -3 * halfPiHi ≤ a.hi) ||
      (a.lo ≤ halfPiHi && halfPiLo ≤ a.hi)
    let hitMin :=
      (a.lo ≤ -halfPiLo && -halfPiHi ≤ a.hi) ||
      (a.lo ≤ 3 * halfPiHi && 3 * halfPiLo ≤ a.hi)
    let lo := if hitMin then -S else lo0
    let hi := if hitMax then S else hi0
    ⟨max (-S) lo, min S hi⟩

/-- Exact outward cosine enclosure over any `FixedIv` interval. -/
def cos (a : FixedIv) : FixedIv :=
  if a.lo < -7 * S || 7 * S < a.hi || a.hi < a.lo then
    ⟨-S, S⟩
  else
    let ca := cosPtRaw a.lo
    let cb := cosPtRaw a.hi
    let lo0 := min ca.lo cb.lo
    let hi0 := max ca.hi cb.hi
    let hitMax :=
      (a.lo ≤ -2 * piLo && -2 * piHi ≤ a.hi) ||
      (a.lo ≤ 0 && 0 ≤ a.hi) ||
      (a.lo ≤ 2 * piHi && 2 * piLo ≤ a.hi)
    let hitMin :=
      (a.lo ≤ -piLo && -piHi ≤ a.hi) ||
      (a.lo ≤ piHi && piLo ≤ a.hi)
    let lo := if hitMin then -S else lo0
    let hi := if hitMax then S else hi0
    ⟨max (-S) lo, min S hi⟩

/-! #### Monotonicity-Certified `asin`, `acos`, `atan` (Newton + Bisection Untrusted) -/

def certAsinLo (y lo : Int) : Bool :=
  lo == -halfPiHi || (-halfPiLo ≤ lo && lo ≤ halfPiLo && (sinPtRaw lo).hi ≤ y)

def certAsinHi (y hi : Int) : Bool :=
  hi == halfPiHi || (-halfPiLo ≤ hi && hi ≤ halfPiLo && y ≤ (sinPtRaw hi).lo)

def certAcosLo (y lo : Int) : Bool :=
  lo == 0 || (0 ≤ lo && lo ≤ piLo && y ≤ (cosPtRaw lo).lo)

def certAcosHi (y hi : Int) : Bool :=
  hi == piHi || (0 ≤ hi && hi ≤ piLo && (cosPtRaw hi).hi ≤ y)

def certAtanLo (y lo : Int) : Bool :=
  lo == -halfPiHi ||
    (-halfPiLo ≤ lo && lo ≤ halfPiLo &&
      let s := sinPtRaw lo
      let c := cosPtRaw lo
      0 < c.lo && s.hi * S ≤ y * c.lo && s.hi * S ≤ y * c.hi)

def certAtanHi (y hi : Int) : Bool :=
  hi == halfPiHi ||
    (-halfPiLo ≤ hi && hi ≤ halfPiLo &&
      let s := sinPtRaw hi
      let c := cosPtRaw hi
      0 < c.lo && y * c.lo ≤ s.lo * S && y * c.hi ≤ s.lo * S)

def bisectBracket (certLo certHi : Int → Bool) : Nat → Int → Int → Int × Int
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
      if hi - lo ≤ 1 then (lo, hi)
      else
        let m := fdivPos (lo + hi) 2
        if certLo m then bisectBracket certLo certHi n m hi
        else if certHi m then bisectBracket certLo certHi n lo m
        else (lo, hi)

def tryMargins (certLo certHi : Int → Bool) (est loDom hiDom : Int) :
    List Int → Option (Int × Int)
  | [] => none
  | m :: ms =>
      let lo := max loDom (est - m)
      let hi := min hiDom (est + m)
      if certLo lo && certHi hi then some (lo, hi)
      else tryMargins certLo certHi est loDom hiDom ms

def newtonAsin (y : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
      let tc := max (-halfPiLo) (min halfPiLo t)
      let sv := sinPtRaw tc
      let cv := cosPtRaw tc
      let sm := fdivPos (sv.lo + sv.hi) 2
      let cm := fdivPos (cv.lo + cv.hi) 2
      if cm ≤ 1024 then tc
      else
        let dt := fdivPos ((y - sm) * S) cm
        newtonAsin y n (max (-halfPiLo) (min halfPiLo (tc + dt)))

def findAsinBracket (y : Int) : Int × Int :=
  if y ≤ -S then (-halfPiHi, -halfPiLo)
  else if S ≤ y then (halfPiLo, halfPiHi)
  else if y == 0 then (0, 0)
  else
    let init :=
      if y > 0 && S - y < S / 10 then
        let d := ((Nat.sqrt (2 * (S - y).toNat * S.toNat)) : Int)
        max 0 (halfPiLo - d)
      else if y < 0 && S + y < S / 10 then
        let d := ((Nat.sqrt (2 * (S + y).toNat * S.toNat)) : Int)
        min 0 (-halfPiLo + d)
      else
        y
    let est := newtonAsin y 7 init
    match tryMargins (certAsinLo y) (certAsinHi y) est (-halfPiHi) halfPiHi [8, 64, 1024, 65536] with
    | some p => p
    | none => bisectBracket (certAsinLo y) (certAsinHi y) 68 (-halfPiHi) halfPiHi

def asinPtRaw (y : Int) : FixedIv :=
  let (lo, hi) := findAsinBracket y
  if certAsinLo y lo && certAsinHi y hi then ⟨lo, hi⟩
  else ⟨-halfPiHi, halfPiHi⟩

def asin (a : FixedIv) : Option FixedIv :=
  if a.lo < -S || S < a.hi || a.hi < a.lo then
    none
  else
    some ⟨(asinPtRaw a.lo).lo, (asinPtRaw a.hi).hi⟩

def newtonAcos (y : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
      let tc := max 0 (min piLo t)
      let sv := sinPtRaw tc
      let cv := cosPtRaw tc
      let sm := fdivPos (sv.lo + sv.hi) 2
      let cm := fdivPos (cv.lo + cv.hi) 2
      if sm ≤ 1024 then tc
      else
        let dt := fdivPos ((cm - y) * S) sm
        newtonAcos y n (max 0 (min piLo (tc + dt)))

def findAcosBracket (y : Int) : Int × Int :=
  if S ≤ y then (0, 0)
  else if y ≤ -S then (piLo, piHi)
  else if y == 0 then (halfPiLo, halfPiHi)
  else
    let init :=
      if y > 0 && S - y < S / 10 then
        ((Nat.sqrt (2 * (S - y).toNat * S.toNat)) : Int)
      else if y < 0 && S + y < S / 10 then
        piLo - ((Nat.sqrt (2 * (S + y).toNat * S.toNat)) : Int)
      else
        halfPiLo - y
    let est := newtonAcos y 7 init
    match tryMargins (certAcosLo y) (certAcosHi y) est 0 piHi [8, 64, 1024, 65536] with
    | some p => p
    | none => bisectBracket (certAcosLo y) (certAcosHi y) 68 0 piHi

def acosPtRaw (y : Int) : FixedIv :=
  let (lo, hi) := findAcosBracket y
  if certAcosLo y lo && certAcosHi y hi then ⟨lo, hi⟩
  else ⟨0, piHi⟩

def acos (a : FixedIv) : Option FixedIv :=
  if a.lo < -S || S < a.hi || a.hi < a.lo then
    none
  else
    some ⟨(acosPtRaw a.hi).lo, (acosPtRaw a.lo).hi⟩

def newtonAtanPos (u : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
      let tc := max 0 (min halfPiLo t)
      let sv := sinPtRaw tc
      let cv := cosPtRaw tc
      let sm := fdivPos (sv.lo + sv.hi) 2
      let cm := fdivPos (cv.lo + cv.hi) 2
      let num := (u * cm - S * sm) * cm
      let dt := fdivPos num S2
      newtonAtanPos u n (max 0 (min halfPiLo (tc + dt)))

def guessAtanNonneg (y : Int) : Int :=
  if y ≤ S then
    let den := S + fdivPos (y * y) (3 * S)
    let init := fdivPos (y * S) den
    newtonAtanPos y 6 init
  else
    let u := fdivPos S2 y
    let den := S + fdivPos (u * u) (3 * S)
    let init := fdivPos (u * S) den
    halfPiLo - newtonAtanPos u 6 init

def findAtanBracket (y : Int) : Int × Int :=
  if y == 0 then (0, 0)
  else
    let est := if 0 ≤ y then guessAtanNonneg y else -guessAtanNonneg (-y)
    match tryMargins (certAtanLo y) (certAtanHi y) est (-halfPiHi) halfPiHi [8, 64, 1024, 65536] with
    | some p => p
    | none => bisectBracket (certAtanLo y) (certAtanHi y) 68 (-halfPiHi) halfPiHi

def atanPtRaw (y : Int) : FixedIv :=
  let (lo, hi) := findAtanBracket y
  if certAtanLo y lo && certAtanHi y hi then ⟨lo, hi⟩
  else ⟨-halfPiHi, halfPiHi⟩

def atan (a : FixedIv) : FixedIv :=
  if a.hi < a.lo then
    ⟨-halfPiHi, halfPiHi⟩
  else
    ⟨(atanPtRaw a.lo).lo, (atanPtRaw a.hi).hi⟩

/-! ### Real Semantics and Soundness Theorems -/

noncomputable section

/-- Real containment predicate: `x ∈ [iv.lo / S, iv.hi / S]`. -/
def Contains (iv : FixedIv) (x : ℝ) : Prop :=
  (iv.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (iv.hi : ℝ) / (S : ℝ)

theorem S_pos : (0 : Int) < S := by decide

theorem S_pos_real : (0 : ℝ) < (S : ℝ) := by
  exact_mod_cast S_pos

theorem S_ne_zero_real : (S : ℝ) ≠ 0 := S_pos_real.ne'

theorem S_eq_pow : S = (2 : Int) ^ 64 := by decide

theorem contains_iff_mul (iv : FixedIv) (x : ℝ) :
    iv.Contains x ↔ (iv.lo : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (iv.hi : ℝ) := by
  unfold Contains
  rw [div_le_iff₀ S_pos_real, le_div_iff₀ S_pos_real, mul_comm x (S : ℝ)]

theorem fdivPos_mul_le (a d : Int) (hd : 0 < d) : fdivPos a d * d ≤ a :=
  Int.ediv_mul_le a (ne_of_gt hd)

theorem le_cdivPos_mul (a d : Int) (hd : 0 < d) : a ≤ cdivPos a d * d := by
  have h := fdivPos_mul_le (-a) d hd
  dsimp [cdivPos, fdivPos] at h ⊢
  linarith

theorem fdivPos_le_real (a d : Int) (hd : 0 < d) :
    (fdivPos a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  exact_mod_cast fdivPos_mul_le a d hd

theorem real_le_cdivPos (a d : Int) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (cdivPos a d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  exact_mod_cast le_cdivPos_mul a d hd

theorem zero_contains : zero.Contains 0 := by
  simp [Contains, zero]

theorem one_contains : one.Contains 1 := by
  simp [Contains, one, div_self S_ne_zero_real]

theorem point_contains (r : Int) : (point r).Contains ((r : ℝ) / (S : ℝ)) :=
  ⟨le_rfl, le_rfl⟩

theorem ofInt_contains (k : Int) : (ofInt k).Contains (k : ℝ) := by
  rw [contains_iff_mul]
  simp [ofInt, mul_comm]

theorem ofFrac_contains {num den : Int} (hd : den ≠ 0) :
    (ofFrac num den).Contains ((num : ℝ) / (den : ℝ)) := by
  rw [contains_iff_mul]
  unfold ofFrac
  split_ifs with hpos hneg
  · have hdR : (0 : ℝ) < den := by exact_mod_cast hpos
    have h1 := fdivPos_le_real (num * S) den hpos
    have h2 := real_le_cdivPos (num * S) den hpos
    push_cast at h1 h2
    have hid : (S : ℝ) * ((num : ℝ) / (den : ℝ)) = (num : ℝ) * (S : ℝ) / (den : ℝ) := by
      field_simp [hdR.ne']
    rw [hid]
    exact ⟨h1, h2⟩
  · have hpos' : 0 < -den := by omega
    have hdR : (0 : ℝ) < -(den : ℝ) := by exact_mod_cast hpos'
    have h1 := fdivPos_le_real ((-num) * S) (-den) hpos'
    have h2 := real_le_cdivPos ((-num) * S) (-den) hpos'
    push_cast at h1 h2
    have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hd
    have hid : (S : ℝ) * ((num : ℝ) / (den : ℝ)) = -(num : ℝ) * (S : ℝ) / -(den : ℝ) := by
      field_simp [hdenR, hdR.ne']
    rw [hid]
    exact ⟨h1, h2⟩
  · omega

theorem ofRat_contains (q : ℚ) : (ofRat q).Contains (q : ℝ) := by
  have hden : (q.den : Int) ≠ 0 := by exact_mod_cast q.den_nz
  have h := ofFrac_contains (num := q.num) (den := (q.den : Int)) hden
  have hcast : (q : ℝ) = ((q.num : Int) : ℝ) / ((q.den : Int) : ℝ) := by
    rw [Rat.cast_def]
    simp
  rwa [← hcast] at h

theorem add_contains {a b : FixedIv} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (add a b).Contains (x + y) := by
  rw [contains_iff_mul] at hx hy ⊢
  dsimp [add]
  push_cast
  constructor <;> linarith

theorem neg_contains {a : FixedIv} {x : ℝ}
    (hx : a.Contains x) : (neg a).Contains (-x) := by
  rw [contains_iff_mul] at hx ⊢
  dsimp [neg]
  push_cast
  constructor <;> linarith

theorem sub_contains {a b : FixedIv} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (sub a b).Contains (x - y) := by
  rw [contains_iff_mul] at hx hy ⊢
  dsimp [sub]
  push_cast
  constructor <;> linarith

theorem scaleInt_contains {a : FixedIv} {x : ℝ} (k : Int)
    (hx : a.Contains x) : (scaleInt k a).Contains ((k : ℝ) * x) := by
  rw [contains_iff_mul] at hx ⊢
  unfold scaleInt
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp
    push_cast
    constructor <;> nlinarith
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    dsimp
    push_cast
    constructor <;> nlinarith

theorem divPosInt_contains {a : FixedIv} {x : ℝ} {d : Int} (hd : 0 < d)
    (hx : a.Contains x) : (divPosInt a d).Contains (x / (d : ℝ)) := by
  rw [contains_iff_mul] at hx ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  dsimp [divPosInt]
  have h1 := fdivPos_le_real a.lo d hd
  have h2 := real_le_cdivPos a.hi d hd
  have hmul : (S : ℝ) * (x / (d : ℝ)) = ((S : ℝ) * x) / (d : ℝ) := by ring
  rw [hmul]
  constructor
  · exact h1.trans (div_le_div_of_nonneg_right hx.1 hdR.le)
  · exact (div_le_div_of_nonneg_right hx.2 hdR.le).trans h2

/-- Multiplication soundness reusing `IntervalHorner.rectangle_{lower,upper}`. -/
theorem mul_contains {a b : FixedIv} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (mul a b).Contains (x * y) := by
  rw [contains_iff_mul] at hx hy ⊢
  dsimp [mul]
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  have hmn1 : mn ≤ p1 := (min_le_left _ _).trans (min_le_left _ _)
  have hmn2 : mn ≤ p2 := (min_le_left _ _).trans (min_le_right _ _)
  have hmn3 : mn ≤ p3 := (min_le_right _ _).trans (min_le_left _ _)
  have hmn4 : mn ≤ p4 := (min_le_right _ _).trans (min_le_right _ _)
  have hmx1 : p1 ≤ mx := (le_max_left _ _).trans (le_max_left _ _)
  have hmx2 : p2 ≤ mx := (le_max_right _ _).trans (le_max_left _ _)
  have hmx3 : p3 ≤ mx := (le_max_left _ _).trans (le_max_right _ _)
  have hmx4 : p4 ≤ mx := (le_max_right _ _).trans (le_max_right _ _)
  have hmn : (mn : ℝ) ≤ ((S : ℝ) * x) * ((S : ℝ) * y) :=
    DiskCovering.Exact.Interval.IntervalHorner.rectangle_lower hx hy
      ⟨by exact_mod_cast hmn1, by exact_mod_cast hmn2,
       by exact_mod_cast hmn3, by exact_mod_cast hmn4⟩
  have hmx : ((S : ℝ) * x) * ((S : ℝ) * y) ≤ (mx : ℝ) :=
    DiskCovering.Exact.Interval.IntervalHorner.rectangle_upper hx hy
      ⟨by exact_mod_cast hmx1, by exact_mod_cast hmx2,
       by exact_mod_cast hmx3, by exact_mod_cast hmx4⟩
  have h1 := fdivPos_le_real mn S S_pos
  have h2 := real_le_cdivPos mx S S_pos
  have hid : ((S : ℝ) * x) * ((S : ℝ) * y) / (S : ℝ) = (S : ℝ) * (x * y) := by
    field_simp [S_ne_zero_real]
  have h1' : (mn : ℝ) / (S : ℝ) ≤ (S : ℝ) * (x * y) := by
    rw [← hid]; exact div_le_div_of_nonneg_right hmn S_pos_real.le
  have h2' : (S : ℝ) * (x * y) ≤ (mx : ℝ) / (S : ℝ) := by
    rw [← hid]; exact div_le_div_of_nonneg_right hmx S_pos_real.le
  exact ⟨h1.trans h1', h2'.trans h2⟩

theorem sq_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (sq a).Contains (x ^ 2) := by
  rw [contains_iff_mul] at hx ⊢
  unfold sq
  have hid : ((S : ℝ) * x) ^ 2 / (S : ℝ) = (S : ℝ) * x ^ 2 := by
    field_simp [S_ne_zero_real]
  have hmx_i1 : a.lo * a.lo ≤ max (a.lo * a.lo) (a.hi * a.hi) := le_max_left _ _
  have hmx_i2 : a.hi * a.hi ≤ max (a.lo * a.lo) (a.hi * a.hi) := le_max_right _ _
  have hl : (a.lo : ℝ) * (a.lo : ℝ) ≤ ((max (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) := by
    exact_mod_cast hmx_i1
  have hu : (a.hi : ℝ) * (a.hi : ℝ) ≤ ((max (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) := by
    exact_mod_cast hmx_i2
  have hmx : ((S : ℝ) * x) ^ 2 ≤ ((max (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) := by
    by_cases hs : 0 ≤ (S : ℝ) * x
    · nlinarith [hx.2, hu]
    · nlinarith [hx.1, hl]
  have hmx_div : (S : ℝ) * x ^ 2 ≤ ((max (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) / (S : ℝ) := by
    rw [← hid]; exact div_le_div_of_nonneg_right hmx S_pos_real.le
  have hhi : (S : ℝ) * x ^ 2 ≤ (cdivPos (max (a.lo * a.lo) (a.hi * a.hi)) S : ℝ) :=
    hmx_div.trans (real_le_cdivPos _ S S_pos)
  split_ifs with hzero
  · refine ⟨by dsimp; norm_num; exact mul_nonneg S_pos_real.le (sq_nonneg x), hhi⟩
  · refine ⟨?_, hhi⟩
    have hnot : ¬ (a.lo ≤ 0 ∧ 0 ≤ a.hi) := by simpa [Bool.and_eq_true] using hzero
    have hmn_i1 : min (a.lo * a.lo) (a.hi * a.hi) ≤ a.lo * a.lo := min_le_left _ _
    have hmn_i2 : min (a.lo * a.lo) (a.hi * a.hi) ≤ a.hi * a.hi := min_le_right _ _
    have hml : ((min (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) ≤ (a.lo : ℝ) * (a.lo : ℝ) := by
      exact_mod_cast hmn_i1
    have hmu : ((min (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) ≤ (a.hi : ℝ) * (a.hi : ℝ) := by
      exact_mod_cast hmn_i2
    have hmn : ((min (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) ≤ ((S : ℝ) * x) ^ 2 := by
      by_cases h1 : a.lo ≤ 0
      · have h2 : a.hi < 0 := lt_of_not_ge (fun h => hnot ⟨h1, h⟩)
        have h2R : (a.hi : ℝ) < 0 := by exact_mod_cast h2
        nlinarith [hx.2, hmu]
      · have h1R : (0 : ℝ) < a.lo := by exact_mod_cast (lt_of_not_ge h1)
        nlinarith [hx.1, hml]
    have hmn_div : ((min (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) / (S : ℝ) ≤ (S : ℝ) * x ^ 2 := by
      rw [← hid]; exact div_le_div_of_nonneg_right hmn S_pos_real.le
    exact (fdivPos_le_real _ S S_pos).trans hmn_div

theorem absMax_sound {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    |x| ≤ (absMax a : ℝ) / (S : ℝ) := by
  rw [contains_iff_mul] at hx
  rw [le_div_iff₀ S_pos_real, mul_comm, ← abs_of_pos S_pos_real, ← abs_mul, abs_le]
  have hl : -(absMax a : Int) ≤ a.lo := by
    unfold absMax
    have h1 : (a.lo.natAbs : Int) ≤ max (a.lo.natAbs : Int) (a.hi.natAbs : Int) :=
      le_max_left _ _
    have h2 : -(a.lo.natAbs : Int) ≤ a.lo := by
      have hneg := Int.le_natAbs (a := -a.lo)
      rw [Int.natAbs_neg] at hneg
      linarith
    linarith
  have hu : a.hi ≤ absMax a := by
    unfold absMax
    have h1 : (a.hi.natAbs : Int) ≤ max (a.lo.natAbs : Int) (a.hi.natAbs : Int) :=
      le_max_right _ _
    have h2 : a.hi ≤ (a.hi.natAbs : Int) := Int.le_natAbs
    linarith
  have hlR : -(absMax a : ℝ) ≤ a.lo := by exact_mod_cast hl
  have huR : (a.hi : ℝ) ≤ absMax a := by exact_mod_cast hu
  exact ⟨hlR.trans hx.1, hx.2.trans huR⟩

theorem absMax_nonneg (a : FixedIv) : (0 : ℝ) ≤ (absMax a : ℝ) / (S : ℝ) := by
  have h : (0 : Int) ≤ absMax a := by
    unfold absMax
    exact le_trans (Int.natCast_nonneg _) (le_max_left _ _)
  exact div_nonneg (by exact_mod_cast h) S_pos_real.le

theorem hull_contains_left {a b : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (hull a b).Contains x := by
  rw [contains_iff_mul] at hx ⊢
  dsimp [hull]
  exact ⟨(by exact_mod_cast min_le_left a.lo b.lo : ((min a.lo b.lo : Int) : ℝ) ≤ a.lo).trans hx.1,
    hx.2.trans (by exact_mod_cast le_max_left a.hi b.hi)⟩

theorem hull_contains_right {a b : FixedIv} {x : ℝ} (hx : b.Contains x) :
    (hull a b).Contains x := by
  rw [contains_iff_mul] at hx ⊢
  dsimp [hull]
  exact ⟨(by exact_mod_cast min_le_right a.lo b.lo : ((min a.lo b.lo : Int) : ℝ) ≤ b.lo).trans hx.1,
    hx.2.trans (by exact_mod_cast le_max_right a.hi b.hi)⟩

theorem clampNonneg_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) (hx0 : 0 ≤ x) :
    (clampNonneg a).Contains x := by
  rw [contains_iff_mul] at hx ⊢
  dsimp [clampNonneg]
  have h0 : (0 : ℝ) ≤ (S : ℝ) * x := mul_nonneg S_pos_real.le hx0
  constructor
  · have : ((max 0 a.lo : Int) : ℝ) = max (0 : ℝ) (a.lo : ℝ) := by push_cast; rfl
    rw [this]; exact max_le h0 hx.1
  · exact hx.2.trans (by exact_mod_cast le_max_right 0 a.hi)

theorem clamp_contains {a : FixedIv} {x : ℝ} {lo hi : Int}
    (hx : a.Contains x) (hlo : (lo : ℝ) / (S : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ) / (S : ℝ)) :
    (clamp a lo hi).Contains x := by
  rw [contains_iff_mul] at hx ⊢
  rw [div_le_iff₀ S_pos_real, mul_comm x (S : ℝ)] at hlo
  rw [le_div_iff₀ S_pos_real, mul_comm x (S : ℝ)] at hhi
  dsimp [clamp]
  constructor
  · have : ((max lo a.lo : Int) : ℝ) = max (lo : ℝ) (a.lo : ℝ) := by push_cast; rfl
    rw [this]; exact max_le hlo hx.1
  · have : ((min hi a.hi : Int) : ℝ) = min (hi : ℝ) (a.hi : ℝ) := by push_cast; rfl
    rw [this]; exact le_min hhi hx.2

theorem split_cover {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (a.split).1.Contains x ∨ (a.split).2.Contains x := by
  rw [contains_iff_mul] at hx
  dsimp [split]
  by_cases h : (S : ℝ) * x ≤ (a.midpoint : ℝ)
  · left; rw [contains_iff_mul]; exact ⟨hx.1, h⟩
  · right; rw [contains_iff_mul]; exact ⟨le_of_not_ge h, hx.2⟩

theorem midpoint_contains {a : FixedIv} (hord : a.lo ≤ a.hi) :
    a.Contains ((a.midpoint : ℝ) / (S : ℝ)) := by
  rw [contains_iff_mul]
  have hid : (S : ℝ) * ((a.midpoint : ℝ) / (S : ℝ)) = (a.midpoint : ℝ) :=
    mul_div_cancel₀ _ S_ne_zero_real
  rw [hid]
  have hdiv := Int.mul_ediv_add_emod (a.lo + a.hi) 2
  have hmod0 : 0 ≤ (a.lo + a.hi) % 2 := Int.emod_nonneg _ (by decide)
  have hmod2 : (a.lo + a.hi) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  have hm1 : a.lo ≤ a.midpoint := by
    unfold midpoint fdivPos
    omega
  have hm2 : a.midpoint ≤ a.hi := by
    unfold midpoint fdivPos
    omega
  exact ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩

theorem abs_sub_midpoint_le {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    |x - (a.midpoint : ℝ) / (S : ℝ)| ≤ (a.halfWidth : ℝ) / (S : ℝ) := by
  rw [contains_iff_mul] at hx
  have h1i : a.midpoint - a.lo ≤ a.halfWidth := le_max_left _ _
  have h2i : a.hi - a.midpoint ≤ a.halfWidth := le_max_right _ _
  have h1 : (a.midpoint : ℝ) - (a.halfWidth : ℝ) ≤ (a.lo : ℝ) := by
    have : a.midpoint - a.halfWidth ≤ a.lo := by linarith
    exact_mod_cast this
  have h2 : (a.hi : ℝ) ≤ (a.midpoint : ℝ) + (a.halfWidth : ℝ) := by
    have : a.hi ≤ a.midpoint + a.halfWidth := by linarith
    exact_mod_cast this
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← neg_div, ← add_div, div_le_iff₀ S_pos_real, mul_comm x (S : ℝ)]
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ S_pos_real, mul_comm x (S : ℝ)]
    linarith

theorem inv_contains {a r : FixedIv} {x : ℝ}
    (h : inv a = some r) (hx : a.Contains x) : r.Contains x⁻¹ ∧ x ≠ 0 := by
  rw [contains_iff_mul] at hx
  unfold inv at h
  by_cases hpos : (0 < a.lo && a.lo ≤ a.hi) = true
  · simp only [hpos, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hpos' : 0 < a.lo ∧ a.lo ≤ a.hi := by simpa [Bool.and_eq_true] using hpos
    have halo : (0 : ℝ) < a.lo := by exact_mod_cast hpos'.1
    have hahi : (0 : ℝ) < a.hi := lt_of_lt_of_le halo (by exact_mod_cast hpos'.2)
    have hxpos : 0 < x := by nlinarith [S_pos_real, hx.1]
    have hlo_div : (a.lo : ℝ) / (S : ℝ) ≤ x := (div_le_iff₀ S_pos_real).mpr (by linarith [hx.1])
    have hhi_div : x ≤ (a.hi : ℝ) / (S : ℝ) := (le_div_iff₀ S_pos_real).mpr (by linarith [hx.2])
    have h1 := fdivPos_le_real S2 a.hi (by omega)
    have h2 := real_le_cdivPos S2 a.lo hpos'.1
    have hS2 : (S2 : ℝ) = (S : ℝ) * (S : ℝ) := by simp [S2]
    refine ⟨(contains_iff_mul _ _).mpr ⟨?_, ?_⟩, hxpos.ne'⟩
    · refine h1.trans ?_
      rw [hS2]
      have hinv := (inv_le_inv₀ (div_pos hahi S_pos_real) hxpos).mpr hhi_div
      calc
        (S : ℝ) * (S : ℝ) / (a.hi : ℝ) = (S : ℝ) * ((a.hi : ℝ) / (S : ℝ))⁻¹ := by
          field_simp [S_ne_zero_real, hahi.ne']
        _ ≤ (S : ℝ) * x⁻¹ := mul_le_mul_of_nonneg_left hinv S_pos_real.le
    · refine le_trans ?_ h2
      rw [hS2]
      have hinv := (inv_le_inv₀ hxpos (div_pos halo S_pos_real)).mpr hlo_div
      calc
        (S : ℝ) * x⁻¹ ≤ (S : ℝ) * ((a.lo : ℝ) / (S : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv S_pos_real.le
        _ = (S : ℝ) * (S : ℝ) / (a.lo : ℝ) := by
          field_simp [S_ne_zero_real, halo.ne']
  · simp [hpos] at h
    by_cases hneg : a.hi < 0 ∧ a.lo ≤ a.hi
    · simp [hneg] at h
      subst h
      have hneg' : a.hi < 0 ∧ a.lo ≤ a.hi := hneg
      have hahi : (a.hi : ℝ) < 0 := by exact_mod_cast hneg'.1
      have halo : (a.lo : ℝ) < 0 := lt_of_le_of_lt (by exact_mod_cast hneg'.2) hahi
      have hxneg : x < 0 := by nlinarith [S_pos_real, hx.2]
      have hlo_div : (a.lo : ℝ) / (S : ℝ) ≤ x := (div_le_iff₀ S_pos_real).mpr (by linarith [hx.1])
      have hhi_div : x ≤ (a.hi : ℝ) / (S : ℝ) := (le_div_iff₀ S_pos_real).mpr (by linarith [hx.2])
      have h1 := fdivPos_le_real (-S2) (-a.hi) (by omega)
      have h2 := real_le_cdivPos (-S2) (-a.lo) (by omega)
      have hS2 : (S2 : ℝ) = (S : ℝ) * (S : ℝ) := by simp [S2]
      refine ⟨(contains_iff_mul _ _).mpr ⟨?_, ?_⟩, hxneg.ne⟩
      · refine h1.trans ?_
        push_cast
        rw [hS2]
        have hinv := (inv_le_inv_of_neg (div_neg_of_neg_of_pos hahi S_pos_real) hxneg).mpr hhi_div
        calc
          -((S : ℝ) * (S : ℝ)) / -(a.hi : ℝ) = (S : ℝ) * ((a.hi : ℝ) / (S : ℝ))⁻¹ := by
            field_simp [S_ne_zero_real, hahi.ne]
          _ ≤ (S : ℝ) * x⁻¹ := mul_le_mul_of_nonneg_left hinv S_pos_real.le
      · refine le_trans ?_ h2
        push_cast
        rw [hS2]
        have hinv := (inv_le_inv_of_neg hxneg (div_neg_of_neg_of_pos halo S_pos_real)).mpr hlo_div
        calc
          (S : ℝ) * x⁻¹ ≤ (S : ℝ) * ((a.lo : ℝ) / (S : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv S_pos_real.le
          _ = -((S : ℝ) * (S : ℝ)) / -(a.lo : ℝ) := by
            field_simp [S_ne_zero_real, halo.ne]
    · simp [hneg] at h

theorem div_contains {a b r : FixedIv} {x y : ℝ}
    (h : div a b = some r) (hx : a.Contains x) (hy : b.Contains y) :
    r.Contains (x / y) ∧ y ≠ 0 := by
  unfold div at h
  cases hinv : inv b with
  | none => rw [hinv] at h; cases h
  | some bi =>
    rw [hinv] at h
    cases h
    obtain ⟨hbi, hne⟩ := inv_contains hinv hy
    rw [div_eq_mul_inv]
    exact ⟨mul_contains hx hbi, hne⟩

/-- Soundness of `sqrt`: depends ONLY on the explicit square checks `l² ≤ ls` and `hs ≤ h²`. -/
theorem sqrt_contains {a r : FixedIv} {x : ℝ}
    (h : sqrt a = some r) (hx : a.Contains x) : r.Contains (Real.sqrt x) ∧ 0 ≤ x := by
  rw [contains_iff_mul] at hx
  dsimp only [sqrt] at h
  split_ifs at h with hbad hchk
  cases h
  have hnotbad : ¬ (a.lo < 0 ∨ a.hi < a.lo) := by simpa [Bool.or_eq_true] using hbad
  have halo0 : 0 ≤ a.lo := le_of_not_gt (fun hc => hnotbad (Or.inl hc))
  have hahi0 : 0 ≤ a.hi := halo0.trans (le_of_not_gt (fun hc => hnotbad (Or.inr hc)))
  have hS0 : 0 ≤ S := S_pos.le
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast halo0
    nlinarith [S_pos_real, hx.1]
  set sNat := S.toNat
  set ls := a.lo.toNat * sNat
  set hs := a.hi.toNat * sNat
  set lNat := Nat.sqrt ls
  set hNat := sqrtHiAux hs
  obtain ⟨hl_sq, hh_sq⟩ : lNat * lNat ≤ ls ∧ hs ≤ hNat * hNat := by
    simpa [Bool.and_eq_true, sNat, ls, hs, lNat, hNat] using hchk
  have hlR : ((lNat : Int) : ℝ) ^ 2 ≤ (a.lo : ℝ) * (S : ℝ) := by
    have h1 : (lNat : ℝ) * (lNat : ℝ) ≤ (a.lo.toNat : ℝ) * (S.toNat : ℝ) := by
      exact_mod_cast hl_sq
    have hlo_eq : (a.lo.toNat : ℝ) = (a.lo : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg halo0
    have hS_eq : (S.toNat : ℝ) = (S : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hS0
    rw [hlo_eq, hS_eq] at h1
    push_cast; nlinarith
  have hhR : (a.hi : ℝ) * (S : ℝ) ≤ ((hNat : Int) : ℝ) ^ 2 := by
    have h1 : (a.hi.toNat : ℝ) * (S.toNat : ℝ) ≤ (hNat : ℝ) * (hNat : ℝ) := by
      exact_mod_cast hh_sq
    have hhi_eq : (a.hi.toNat : ℝ) = (a.hi : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hahi0
    have hS_eq : (S.toNat : ℝ) = (S : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hS0
    rw [hhi_eq, hS_eq] at h1
    push_cast; nlinarith
  have hsq : ((S : ℝ) * Real.sqrt x) ^ 2 = (S : ℝ) * ((S : ℝ) * x) := by
    rw [mul_pow, Real.sq_sqrt hx0]; ring
  have hsr0 : 0 ≤ (S : ℝ) * Real.sqrt x := mul_nonneg S_pos_real.le (Real.sqrt_nonneg x)
  have hl0 : (0 : ℝ) ≤ ((lNat : Int) : ℝ) := by positivity
  have hh0 : (0 : ℝ) ≤ ((hNat : Int) : ℝ) := by positivity
  refine ⟨(contains_iff_mul _ _).mpr ⟨?_, ?_⟩, hx0⟩
  · nlinarith [hx.1, S_pos_real]
  · nlinarith [hx.2, S_pos_real]

/-! ### Certified `π`, `sin`, `cos` Soundness -/

theorem pi_contains : pi.Contains Real.pi := by
  rw [contains_iff_mul]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  dsimp [pi, piLo, piHi, S]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem halfPi_contains : halfPi.Contains (Real.pi / 2) := by
  rw [contains_iff_mul]
  have hp := (contains_iff_mul pi Real.pi).mp pi_contains
  dsimp [halfPi, halfPiLo, halfPiHi, pi, piLo, piHi, S] at hp ⊢
  constructor <;> norm_num at hp ⊢ <;> linarith

theorem twoPi_contains : twoPi.Contains (2 * Real.pi) := by
  rw [contains_iff_mul]
  have hp := (contains_iff_mul pi Real.pi).mp pi_contains
  dsimp [twoPi, pi, piLo, piHi, S] at hp ⊢
  constructor <;> norm_num at hp ⊢ <;> linarith

private theorem halfPiLo_lt_real : (halfPiLo : ℝ) / (S : ℝ) < Real.pi / 2 := by
  have h1 := Real.pi_gt_d20
  rw [div_lt_iff₀ S_pos_real]
  dsimp [halfPiLo, S]
  norm_num at h1 ⊢
  linarith

private theorem real_lt_halfPiHi : Real.pi / 2 < (halfPiHi : ℝ) / (S : ℝ) := by
  have h2 := Real.pi_lt_d20
  rw [lt_div_iff₀ S_pos_real]
  dsimp [halfPiHi, S]
  norm_num at h2 ⊢
  linarith

private theorem piLo_lt_real : (piLo : ℝ) / (S : ℝ) < Real.pi := by
  have h1 := Real.pi_gt_d20
  rw [div_lt_iff₀ S_pos_real]
  dsimp [piLo, S]
  norm_num at h1 ⊢
  linarith

private theorem real_lt_piHi : Real.pi < (piHi : ℝ) / (S : ℝ) := by
  have h2 := Real.pi_lt_d20
  rw [lt_div_iff₀ S_pos_real]
  dsimp [piHi, S]
  norm_num at h2 ⊢
  linarith

/-! #### Horner Equivalence with `RationalTrig.{sin,cos}Taylor` -/

private theorem sinHornerAux_contains (x2 : FixedIv) (n : Nat) (acc : FixedIv) {y v : ℝ}
    (hy : x2.Contains y) (hv : acc.Contains v) :
    (sinHornerAux x2 n acc).Contains
      (Nat.rec (motive := fun _ => ℝ → ℝ) id
        (fun k ih a => ih (1 - a * y / (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ))) n v) := by
  induction n generalizing acc v with
  | zero => exact hv
  | succ k ih =>
    dsimp [sinHornerAux]
    have hdpos : (0 : Int) < (((2 * k + 2) * (2 * k + 3) : Nat) : Int) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < 2 * k + 2) (by omega : 0 < 2 * k + 3)
    have hstep : (sub one (divPosInt (mul acc x2) (((2 * k + 2) * (2 * k + 3) : Nat) : Int))).Contains
        (1 - v * y / (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ)) := by
      have hdiv := divPosInt_contains hdpos (mul_contains hv hy)
      simpa only [Int.cast_natCast] using sub_contains one_contains hdiv
    exact ih _ hstep

private theorem cosHornerAux_contains (x2 : FixedIv) (n : Nat) (acc : FixedIv) {y v : ℝ}
    (hy : x2.Contains y) (hv : acc.Contains v) :
    (cosHornerAux x2 n acc).Contains
      (Nat.rec (motive := fun _ => ℝ → ℝ) id
        (fun k ih a => ih (1 - a * y / (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ))) n v) := by
  induction n generalizing acc v with
  | zero => exact hv
  | succ k ih =>
    dsimp [cosHornerAux]
    have hdpos : (0 : Int) < (((2 * k + 1) * (2 * k + 2) : Nat) : Int) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < 2 * k + 1) (by omega : 0 < 2 * k + 2)
    have hstep : (sub one (divPosInt (mul acc x2) (((2 * k + 1) * (2 * k + 2) : Nat) : Int))).Contains
        (1 - v * y / (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ)) := by
      have hdiv := divPosInt_contains hdpos (mul_contains hv hy)
      simpa only [Int.cast_natCast] using sub_contains one_contains hdiv
    exact ih _ hstep

private theorem sinHorner_rec_eq (N : Nat) (x : ℝ) :
    ∀ k ≤ N,
      Nat.rec (motive := fun _ => ℝ → ℝ) id
        (fun j ih a => ih (1 - a * x ^ 2 / (((2 * j + 2) * (2 * j + 3) : ℕ) : ℝ))) k
        (∑ j ∈ Finset.range (N - k + 1),
          (-1 : ℝ) ^ j * x ^ (2 * j) * (Nat.factorial (2 * k + 1) : ℝ) /
            (Nat.factorial (2 * (k + j) + 1) : ℝ)) =
      ∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j + 1) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [Nat.factorial]
  | succ k ih =>
    intro hk
    dsimp only
    rw [← ih (by omega)]
    apply congrArg (Nat.rec (motive := fun _ => ℝ → ℝ) id
      (fun j ih a => ih (1 - a * x ^ 2 / (((2 * j + 2) * (2 * j + 3) : ℕ) : ℝ))) k)
    have hlen : N - k + 1 = (N - (k + 1) + 1) + 1 := by omega
    conv_rhs =>
      rw [hlen, Finset.sum_range_succ']
    have h0 : (-1 : ℝ) ^ 0 * x ^ (2 * 0) * (Nat.factorial (2 * k + 1) : ℝ) /
        (Nat.factorial (2 * (k + 0) + 1) : ℝ) = 1 := by
      have hfne : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by positivity
      simp [div_self hfne]
    rw [h0]
    conv_rhs => rw [add_comm]
    rw [sub_eq_add_neg, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply congrArg ((1 : ℝ) + ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hidx : 2 * (k + (j + 1)) + 1 = 2 * (k + 1 + j) + 1 := by omega
    rw [hidx, hstep, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h1]
    have hne1 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : x ^ (2 * (j + 1)) = x ^ (2 * j) * x ^ 2 := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
    rw [hpow, pow_succ]
    push_cast
    field_simp [hne1, hne2]
    ring

private theorem cosHorner_rec_eq (N : Nat) (x : ℝ) :
    ∀ k ≤ N,
      Nat.rec (motive := fun _ => ℝ → ℝ) id
        (fun j ih a => ih (1 - a * x ^ 2 / (((2 * j + 1) * (2 * j + 2) : ℕ) : ℝ))) k
        (∑ j ∈ Finset.range (N - k + 1),
          (-1 : ℝ) ^ j * x ^ (2 * j) * (Nat.factorial (2 * k) : ℝ) /
            (Nat.factorial (2 * (k + j)) : ℝ)) =
      ∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [Nat.factorial]
  | succ k ih =>
    intro hk
    dsimp only
    rw [← ih (by omega)]
    apply congrArg (Nat.rec (motive := fun _ => ℝ → ℝ) id
      (fun j ih a => ih (1 - a * x ^ 2 / (((2 * j + 1) * (2 * j + 2) : ℕ) : ℝ))) k)
    have hlen : N - k + 1 = (N - (k + 1) + 1) + 1 := by omega
    conv_rhs =>
      rw [hlen, Finset.sum_range_succ']
    have h0 : (-1 : ℝ) ^ 0 * x ^ (2 * 0) * (Nat.factorial (2 * k) : ℝ) /
        (Nat.factorial (2 * (k + 0)) : ℝ) = 1 := by
      have hfne : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
      simp [div_self hfne]
    rw [h0]
    conv_rhs => rw [add_comm]
    rw [sub_eq_add_neg, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply congrArg ((1 : ℝ) + ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstep : 2 * (k + 1) = (2 * k) + 2 := by omega
    have hidx : 2 * (k + (j + 1)) = 2 * (k + 1 + j) := by omega
    rw [hidx, hstep, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) =
        ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h1]
    have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : x ^ (2 * (j + 1)) = x ^ (2 * j) * x ^ 2 := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
    rw [hpow, pow_succ]
    push_cast
    field_simp [hne1, hne2]
    ring

private theorem sinTaylorState_eq_sum_real (q : ℚ) (n : Nat) :
    ((DiskCovering.Exact.Interval.RationalTrig.sinTaylorState q n).1 : ℝ) =
      (-1 : ℝ) ^ n * (q : ℝ) ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) ∧
    ((DiskCovering.Exact.Interval.RationalTrig.sinTaylorState q n).2 : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (q : ℝ) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
  induction n with
  | zero =>
    simp [DiskCovering.Exact.Interval.RationalTrig.sinTaylorState, Nat.factorial]
  | succ n ih =>
    have hstep :
        ((-((DiskCovering.Exact.Interval.RationalTrig.sinTaylorState q n).1 : ℝ) * (q : ℝ) ^ 2) /
          (((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ))) =
        (-1 : ℝ) ^ (n + 1) * (q : ℝ) ^ (2 * (n + 1) + 1) / (Nat.factorial (2 * (n + 1) + 1) : ℝ) := by
      rw [ih.1]
      have hfac : (Nat.factorial (2 * (n + 1) + 1) : ℝ) =
          ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ) := by
        have he : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
        rw [he, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hpow : (q : ℝ) ^ (2 * (n + 1) + 1) = (q : ℝ) ^ (2 * n + 1) * (q : ℝ) ^ 2 := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      rw [hfac, hpow]
      have hf : (Nat.factorial (2 * n + 1) : ℝ) ≠ 0 := by positivity
      have h1 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hf, h1, h2]
      rw [pow_succ (-1 : ℝ) n]
      ring
    constructor
    · simp only [DiskCovering.Exact.Interval.RationalTrig.sinTaylorState,
        Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_ofNat]
      simpa [Nat.cast_add, Nat.cast_mul] using hstep
    · rw [Finset.sum_range_succ, ← ih.2]
      simp only [DiskCovering.Exact.Interval.RationalTrig.sinTaylorState,
        Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_ofNat]
      congr 1
      simpa [Nat.cast_add, Nat.cast_mul] using hstep

private theorem cosTaylorState_eq_sum_real (q : ℚ) (n : Nat) :
    ((DiskCovering.Exact.Interval.RationalTrig.cosTaylorState q n).1 : ℝ) =
      (-1 : ℝ) ^ n * (q : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) ∧
    ((DiskCovering.Exact.Interval.RationalTrig.cosTaylorState q n).2 : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (q : ℝ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
  induction n with
  | zero =>
    simp [DiskCovering.Exact.Interval.RationalTrig.cosTaylorState, Nat.factorial]
  | succ n ih =>
    have hstep :
        ((-((DiskCovering.Exact.Interval.RationalTrig.cosTaylorState q n).1 : ℝ) * (q : ℝ) ^ 2) /
          (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ))) =
        (-1 : ℝ) ^ (n + 1) * (q : ℝ) ^ (2 * (n + 1)) / (Nat.factorial (2 * (n + 1)) : ℝ) := by
      rw [ih.1]
      have hfac : (Nat.factorial (2 * (n + 1)) : ℝ) =
          ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * (Nat.factorial (2 * n) : ℝ) := by
        have he : 2 * (n + 1) = (2 * n) + 2 := by omega
        rw [he, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hpow : (q : ℝ) ^ (2 * (n + 1)) = (q : ℝ) ^ (2 * n) * (q : ℝ) ^ 2 := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      rw [hfac, hpow]
      have hf : (Nat.factorial (2 * n) : ℝ) ≠ 0 := by positivity
      have h1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hf, h1, h2]
      rw [pow_succ (-1 : ℝ) n]
      ring
    constructor
    · simp only [DiskCovering.Exact.Interval.RationalTrig.cosTaylorState,
        Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_ofNat]
      simpa [Nat.cast_add, Nat.cast_mul] using hstep
    · rw [Finset.sum_range_succ, ← ih.2]
      simp only [DiskCovering.Exact.Interval.RationalTrig.cosTaylorState,
        Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_ofNat]
      congr 1
      simpa [Nat.cast_add, Nat.cast_mul] using hstep

private theorem sinTaylorIv_contains_rational (q : ℚ) {a : FixedIv} (hx : a.Contains (q : ℝ)) :
    (sinTaylorIv a).Contains (DiskCovering.Exact.Interval.RationalTrig.sinTaylor q : ℝ) := by
  have h1 := sinHornerAux_contains (sq a) 24 one (sq_contains hx) one_contains
  have hbase :
      (∑ j ∈ Finset.range (24 - 24 + 1),
        (-1 : ℝ) ^ j * (q : ℝ) ^ (2 * j) * (Nat.factorial (2 * 24 + 1) : ℝ) /
          (Nat.factorial (2 * (24 + j) + 1) : ℝ)) = 1 := by
    have hf : (Nat.factorial 49 : ℝ) ≠ 0 := by positivity
    simp [div_self hf]
  have heq := sinHorner_rec_eq 24 (q : ℝ) 24 le_rfl
  rw [hbase] at heq
  rw [heq] at h1
  have hmul := mul_contains hx h1
  unfold sinTaylorIv
  convert hmul using 1
  rw [DiskCovering.Exact.Interval.RationalTrig.sinTaylor, (sinTaylorState_eq_sum_real q 24).2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

private theorem cosTaylorIv_contains_rational (q : ℚ) {a : FixedIv} (hx : a.Contains (q : ℝ)) :
    (cosTaylorIv a).Contains (DiskCovering.Exact.Interval.RationalTrig.cosTaylor q : ℝ) := by
  have h1 := cosHornerAux_contains (sq a) 24 one (sq_contains hx) one_contains
  have hbase :
      (∑ j ∈ Finset.range (24 - 24 + 1),
        (-1 : ℝ) ^ j * (q : ℝ) ^ (2 * j) * (Nat.factorial (2 * 24) : ℝ) /
          (Nat.factorial (2 * (24 + j)) : ℝ)) = 1 := by
    have hf : (Nat.factorial 48 : ℝ) ≠ 0 := by positivity
    simp [div_self hf]
  have heq := cosHorner_rec_eq 24 (q : ℝ) 24 le_rfl
  rw [hbase] at heq
  rw [heq] at h1
  unfold cosTaylorIv
  convert h1 using 1
  rw [DiskCovering.Exact.Interval.RationalTrig.cosTaylor, (cosTaylorState_eq_sum_real q 24).2]

private theorem taylor50_err_lt_ulp :
    (((2 * (7 : ℚ) ^ 50 / (Nat.factorial 50 : ℚ) : ℚ) : ℝ)) ≤ 1 / (S : ℝ) := by
  have hq : (2 * (7 : ℚ) ^ 50 / (Nat.factorial 50 : ℚ) : ℚ) ≤ 1 / (S : ℚ) := by
    norm_num [Nat.factorial, S]
  exact_mod_cast hq

theorem sinPtRaw_contains (r : Int) :
    (sinPtRaw r).Contains (Real.sin ((r : ℝ) / (S : ℝ))) := by
  unfold sinPtRaw
  split_ifs with hdom
  · have hdom' : -7 * S ≤ r ∧ r ≤ 7 * S := by simpa [Bool.and_eq_true] using hdom
    let q : ℚ := (r : ℚ) / (S : ℚ)
    have hqR : (q : ℝ) = (r : ℝ) / (S : ℝ) := by simp [q]
    have hqAbs : |q| ≤ 7 := by
      rw [abs_le]
      have hS_q : (0 : ℚ) < (S : ℚ) := by exact_mod_cast S_pos
      have h1 : (-7 * (S : ℚ)) ≤ (r : ℚ) := by exact_mod_cast hdom'.1
      have h2 : (r : ℚ) ≤ 7 * (S : ℚ) := by exact_mod_cast hdom'.2
      exact ⟨(le_div_iff₀ hS_q).mpr (by linarith), (div_le_iff₀ hS_q).mpr (by linarith)⟩
    have herr := DiskCovering.Exact.Interval.RationalTrig.sinTaylor_error_bound q 7
      (by norm_num) le_rfl hqAbs
    have herr' : |Real.sin (q : ℝ) - (DiskCovering.Exact.Interval.RationalTrig.sinTaylor q : ℝ)| ≤
        1 / (S : ℝ) := herr.trans taylor50_err_lt_ulp
    have htay := sinTaylorIv_contains_rational q (hqR ▸ point_contains r)
    rw [contains_iff_mul] at htay ⊢
    have hsin_lo : -(S : ℝ) ≤ (S : ℝ) * Real.sin ((r : ℝ) / (S : ℝ)) := by
      nlinarith [Real.neg_one_le_sin ((r : ℝ) / (S : ℝ)), S_pos_real]
    have hsin_hi : (S : ℝ) * Real.sin ((r : ℝ) / (S : ℝ)) ≤ (S : ℝ) := by
      nlinarith [Real.sin_le_one ((r : ℝ) / (S : ℝ)), S_pos_real]
    have habs := abs_le.mp herr'
    have hSerr1 : -1 ≤ (S : ℝ) * Real.sin (q : ℝ) -
        (S : ℝ) * (DiskCovering.Exact.Interval.RationalTrig.sinTaylor q : ℝ) := by
      have := mul_le_mul_of_nonneg_left habs.1 S_pos_real.le
      rw [mul_neg, mul_one_div_cancel S_ne_zero_real, mul_sub] at this
      exact this
    have hSerr2 : (S : ℝ) * Real.sin (q : ℝ) -
        (S : ℝ) * (DiskCovering.Exact.Interval.RationalTrig.sinTaylor q : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left habs.2 S_pos_real.le
      rw [mul_one_div_cancel S_ne_zero_real, mul_sub] at this
      exact this
    rw [hqR] at hSerr1 hSerr2
    constructor
    · dsimp
      have hmax : ((max (-S) ((sinTaylorIv (point r)).lo - 1) : Int) : ℝ) =
          max (-(S : ℝ)) (((sinTaylorIv (point r)).lo : ℝ) - 1) := by push_cast; rfl
      rw [hmax]
      exact max_le hsin_lo (by linarith [htay.1, hSerr1])
    · dsimp
      have hmin : ((min S ((sinTaylorIv (point r)).hi + 1) : Int) : ℝ) =
          min (S : ℝ) (((sinTaylorIv (point r)).hi : ℝ) + 1) := by push_cast; rfl
      rw [hmin]
      exact le_min hsin_hi (by linarith [htay.2, hSerr2])
  · rw [contains_iff_mul]
    dsimp
    push_cast
    exact ⟨by nlinarith [Real.neg_one_le_sin ((r : ℝ) / (S : ℝ)), S_pos_real],
      by nlinarith [Real.sin_le_one ((r : ℝ) / (S : ℝ)), S_pos_real]⟩

theorem cosPtRaw_contains (r : Int) :
    (cosPtRaw r).Contains (Real.cos ((r : ℝ) / (S : ℝ))) := by
  unfold cosPtRaw
  split_ifs with hdom
  · have hdom' : -7 * S ≤ r ∧ r ≤ 7 * S := by simpa [Bool.and_eq_true] using hdom
    let q : ℚ := (r : ℚ) / (S : ℚ)
    have hqR : (q : ℝ) = (r : ℝ) / (S : ℝ) := by simp [q]
    have hqAbs : |q| ≤ 7 := by
      rw [abs_le]
      have hS_q : (0 : ℚ) < (S : ℚ) := by exact_mod_cast S_pos
      have h1 : (-7 * (S : ℚ)) ≤ (r : ℚ) := by exact_mod_cast hdom'.1
      have h2 : (r : ℚ) ≤ 7 * (S : ℚ) := by exact_mod_cast hdom'.2
      exact ⟨(le_div_iff₀ hS_q).mpr (by linarith), (div_le_iff₀ hS_q).mpr (by linarith)⟩
    have herr := DiskCovering.Exact.Interval.RationalTrig.cosTaylor_error_bound q 7
      (by norm_num) le_rfl hqAbs
    have herr' : |Real.cos (q : ℝ) - (DiskCovering.Exact.Interval.RationalTrig.cosTaylor q : ℝ)| ≤
        1 / (S : ℝ) := herr.trans taylor50_err_lt_ulp
    have htay := cosTaylorIv_contains_rational q (hqR ▸ point_contains r)
    rw [contains_iff_mul] at htay ⊢
    have hcos_lo : -(S : ℝ) ≤ (S : ℝ) * Real.cos ((r : ℝ) / (S : ℝ)) := by
      nlinarith [Real.neg_one_le_cos ((r : ℝ) / (S : ℝ)), S_pos_real]
    have hcos_hi : (S : ℝ) * Real.cos ((r : ℝ) / (S : ℝ)) ≤ (S : ℝ) := by
      nlinarith [Real.cos_le_one ((r : ℝ) / (S : ℝ)), S_pos_real]
    have habs := abs_le.mp herr'
    have hSerr1 : -1 ≤ (S : ℝ) * Real.cos (q : ℝ) -
        (S : ℝ) * (DiskCovering.Exact.Interval.RationalTrig.cosTaylor q : ℝ) := by
      have := mul_le_mul_of_nonneg_left habs.1 S_pos_real.le
      rw [mul_neg, mul_one_div_cancel S_ne_zero_real, mul_sub] at this
      exact this
    have hSerr2 : (S : ℝ) * Real.cos (q : ℝ) -
        (S : ℝ) * (DiskCovering.Exact.Interval.RationalTrig.cosTaylor q : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left habs.2 S_pos_real.le
      rw [mul_one_div_cancel S_ne_zero_real, mul_sub] at this
      exact this
    rw [hqR] at hSerr1 hSerr2
    constructor
    · dsimp
      have hmax : ((max (-S) ((cosTaylorIv (point r)).lo - 1) : Int) : ℝ) =
          max (-(S : ℝ)) (((cosTaylorIv (point r)).lo : ℝ) - 1) := by push_cast; rfl
      rw [hmax]
      exact max_le hcos_lo (by linarith [htay.1, hSerr1])
    · dsimp
      have hmin : ((min S ((cosTaylorIv (point r)).hi + 1) : Int) : ℝ) =
          min (S : ℝ) (((cosTaylorIv (point r)).hi : ℝ) + 1) := by push_cast; rfl
      rw [hmin]
      exact le_min hcos_hi (by linarith [htay.2, hSerr2])
  · rw [contains_iff_mul]
    dsimp
    push_cast
    exact ⟨by nlinarith [Real.neg_one_le_cos ((r : ℝ) / (S : ℝ)), S_pos_real],
      by nlinarith [Real.cos_le_one ((r : ℝ) / (S : ℝ)), S_pos_real]⟩

/-! #### Interval `sin` and `cos` Soundness via Piecewise Monotonicity on `[-7, 7]` -/

private theorem sin_mono_piece_inc {u v : ℝ} (hu : -(Real.pi / 2) ≤ u) (hv : v ≤ Real.pi / 2)
    (huv : u ≤ v) : Real.sin u ≤ Real.sin v :=
  Real.sin_le_sin_of_le_of_le_pi_div_two hu hv huv

private theorem sin_mono_piece_dec {u v : ℝ} (hu : Real.pi / 2 ≤ u) (hv : v ≤ 3 * Real.pi / 2)
    (huv : u ≤ v) : Real.sin v ≤ Real.sin u := by
  have h1 : Real.sin u = Real.sin (Real.pi - u) := (Real.sin_pi_sub u).symm
  have h2 : Real.sin v = Real.sin (Real.pi - v) := (Real.sin_pi_sub v).symm
  rw [h1, h2]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private theorem sin_mono_piece_inc_hi {u v : ℝ} (hu : 3 * Real.pi / 2 ≤ u) (hv : v ≤ 5 * Real.pi / 2)
    (huv : u ≤ v) : Real.sin u ≤ Real.sin v := by
  have h1 : Real.sin u = Real.sin (u - 2 * Real.pi) := by rw [Real.sin_sub_two_pi]
  have h2 : Real.sin v = Real.sin (v - 2 * Real.pi) := by rw [Real.sin_sub_two_pi]
  rw [h1, h2]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private theorem sin_mono_piece_dec_lo {u v : ℝ} (hu : -(3 * Real.pi / 2) ≤ u) (hv : v ≤ -(Real.pi / 2))
    (huv : u ≤ v) : Real.sin v ≤ Real.sin u := by
  have h := sin_mono_piece_dec (u := -v) (v := -u) (by linarith) (by linarith) (by linarith)
  simp only [Real.sin_neg] at h
  linarith

private theorem sin_mono_piece_inc_lo {u v : ℝ} (hu : -(5 * Real.pi / 2) ≤ u) (hv : v ≤ -(3 * Real.pi / 2))
    (huv : u ≤ v) : Real.sin u ≤ Real.sin v := by
  have h := sin_mono_piece_inc_hi (u := -v) (v := -u) (by linarith) (by linarith) (by linarith)
  simp only [Real.sin_neg] at h
  linarith

theorem sin_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (sin a).Contains (Real.sin x) := by
  unfold sin
  split_ifs with hbad
  · rw [contains_iff_mul]; dsimp; push_cast
    exact ⟨by nlinarith [Real.neg_one_le_sin x, S_pos_real],
      by nlinarith [Real.sin_le_one x, S_pos_real]⟩
  · have hok : -(7 * S) ≤ a.lo ∧ a.hi ≤ 7 * S ∧ a.lo ≤ a.hi := by
      have h : (-(7 * S) ≤ a.lo ∧ a.hi ≤ 7 * S) ∧ a.lo ≤ a.hi := by
        simpa [Bool.or_eq_true] using hbad
      exact ⟨h.1.1, h.1.2, h.2⟩
    have hx_lo : (a.lo : ℝ) / (S : ℝ) ≤ x := hx.1
    have hx_hi : x ≤ (a.hi : ℝ) / (S : ℝ) := hx.2
    have ha_lo7 : (-7 : ℝ) ≤ (a.lo : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ S_pos_real]
      have : (-(7 * S) : Int) ≤ a.lo := hok.1
      have hR : (-(7 * (S : ℝ))) ≤ (a.lo : ℝ) := by exact_mod_cast this
      linarith
    have ha_hi7 : (a.hi : ℝ) / (S : ℝ) ≤ 7 := by
      rw [div_le_iff₀ S_pos_real]; exact_mod_cast hok.2.1
    have hx_lo7 : (-7 : ℝ) ≤ x := ha_lo7.trans hx_lo
    have hx_hi7 : x ≤ 7 := hx_hi.trans ha_hi7
    have hpi3 := Real.pi_gt_three
    have hsa := sinPtRaw_contains a.lo
    have hsb := sinPtRaw_contains a.hi
    set sa := sinPtRaw a.lo
    set sb := sinPtRaw a.hi
    set lo0 := min sa.lo sb.lo
    set hi0 := max sa.hi sb.hi
    set hitMax : Bool :=
      (a.lo ≤ -3 * halfPiLo && -3 * halfPiHi ≤ a.hi) || (a.lo ≤ halfPiHi && halfPiLo ≤ a.hi)
    set hitMin : Bool :=
      (a.lo ≤ -halfPiLo && -halfPiHi ≤ a.hi) || (a.lo ≤ 3 * halfPiHi && 3 * halfPiLo ≤ a.hi)
    have hlo0_a : (lo0 : ℝ) / (S : ℝ) ≤ Real.sin ((a.lo : ℝ) / (S : ℝ)) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left sa.lo sb.lo) S_pos_real.le).trans hsa.1
    have hlo0_b : (lo0 : ℝ) / (S : ℝ) ≤ Real.sin ((a.hi : ℝ) / (S : ℝ)) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right sa.lo sb.lo) S_pos_real.le).trans hsb.1
    have hhi0_a : Real.sin ((a.lo : ℝ) / (S : ℝ)) ≤ (hi0 : ℝ) / (S : ℝ) :=
      hsa.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left sa.hi sb.hi) S_pos_real.le)
    have hhi0_b : Real.sin ((a.hi : ℝ) / (S : ℝ)) ≤ (hi0 : ℝ) / (S : ℝ) :=
      hsb.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right sa.hi sb.hi) S_pos_real.le)
    have hhit_m3 : (a.lo : ℝ) / (S : ℝ) ≤ -(3 * Real.pi / 2) → -(3 * Real.pi / 2) ≤ (a.hi : ℝ) / (S : ℝ) →
        hitMax = true := by
      intro h1 h2
      have hc1 : a.lo ≤ -(3 * halfPiLo) := by
        have hlt := halfPiLo_lt_real
        have : (a.lo : ℝ) < (-(3 * halfPiLo) : Int) := by
          push_cast; rw [div_le_iff₀ S_pos_real] at h1; rw [div_lt_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      have hc2 : -(3 * halfPiHi) ≤ a.hi := by
        have hlt := real_lt_halfPiHi
        have : (-(3 * halfPiHi) : Int) < (a.hi : ℝ) := by
          push_cast; rw [le_div_iff₀ S_pos_real] at h2; rw [lt_div_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      simp [hitMax, hc1, hc2]
    have hhit_p1 : (a.lo : ℝ) / (S : ℝ) ≤ Real.pi / 2 → Real.pi / 2 ≤ (a.hi : ℝ) / (S : ℝ) →
        hitMax = true := by
      intro h1 h2
      have hc1 : a.lo ≤ halfPiHi := by
        have hlt := real_lt_halfPiHi
        have : (a.lo : ℝ) < (halfPiHi : ℝ) := by
          rw [div_le_iff₀ S_pos_real] at h1; rw [lt_div_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      have hc2 : halfPiLo ≤ a.hi := by
        have hlt := halfPiLo_lt_real
        have : (halfPiLo : ℝ) < (a.hi : ℝ) := by
          rw [le_div_iff₀ S_pos_real] at h2; rw [div_lt_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      simp [hitMax, hc1, hc2]
    have hhit_m1 : (a.lo : ℝ) / (S : ℝ) ≤ -(Real.pi / 2) → -(Real.pi / 2) ≤ (a.hi : ℝ) / (S : ℝ) →
        hitMin = true := by
      intro h1 h2
      have hc1 : a.lo ≤ -halfPiLo := by
        have hlt := halfPiLo_lt_real
        have : (a.lo : ℝ) < (-halfPiLo : Int) := by
          push_cast; rw [div_le_iff₀ S_pos_real] at h1; rw [div_lt_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      have hc2 : -halfPiHi ≤ a.hi := by
        have hlt := real_lt_halfPiHi
        have : (-halfPiHi : Int) < (a.hi : ℝ) := by
          push_cast; rw [le_div_iff₀ S_pos_real] at h2; rw [lt_div_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      simp [hitMin, hc1, hc2]
    have hhit_p3 : (a.lo : ℝ) / (S : ℝ) ≤ 3 * Real.pi / 2 → 3 * Real.pi / 2 ≤ (a.hi : ℝ) / (S : ℝ) →
        hitMin = true := by
      intro h1 h2
      have hc1 : a.lo ≤ 3 * halfPiHi := by
        have hlt := real_lt_halfPiHi
        have : (a.lo : ℝ) < (3 * halfPiHi : Int) := by
          push_cast; rw [div_le_iff₀ S_pos_real] at h1; rw [lt_div_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      have hc2 : 3 * halfPiLo ≤ a.hi := by
        have hlt := halfPiLo_lt_real
        have : (3 * halfPiLo : Int) < (a.hi : ℝ) := by
          push_cast; rw [le_div_iff₀ S_pos_real] at h2; rw [div_lt_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      simp [hitMin, hc1, hc2]
    have hlo_ok : ((if hitMin then -S else lo0 : Int) : ℝ) / (S : ℝ) ≤ Real.sin x := by
      by_cases hm : hitMin = true
      · simp [hm, neg_div, div_self S_ne_zero_real, Real.neg_one_le_sin]
      · simp only [hm]
        by_cases h1 : x ≤ -(3 * Real.pi / 2)
        · exact hlo0_a.trans (sin_mono_piece_inc_lo (by linarith) h1 hx_lo)
        · by_cases h2 : x ≤ -(Real.pi / 2)
          · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ -(Real.pi / 2)
            · exact hlo0_b.trans (sin_mono_piece_dec_lo (by linarith) hb hx_hi)
            · exact (hm (hhit_m1 (by linarith) (le_of_not_ge hb))).elim
          · by_cases h3 : x ≤ Real.pi / 2
            · by_cases ha : -(Real.pi / 2) ≤ (a.lo : ℝ) / (S : ℝ)
              · exact hlo0_a.trans (sin_mono_piece_inc ha h3 hx_lo)
              · exact (hm (hhit_m1 (le_of_not_ge ha) (by linarith))).elim
            · by_cases h4 : x ≤ 3 * Real.pi / 2
              · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ 3 * Real.pi / 2
                · exact hlo0_b.trans (sin_mono_piece_dec (by linarith) hb hx_hi)
                · exact (hm (hhit_p3 (by linarith) (le_of_not_ge hb))).elim
              · by_cases ha : 3 * Real.pi / 2 ≤ (a.lo : ℝ) / (S : ℝ)
                · exact hlo0_a.trans (sin_mono_piece_inc_hi ha (by linarith) hx_lo)
                · exact (hm (hhit_p3 (le_of_not_ge ha) (by linarith))).elim
    have hhi_ok : Real.sin x ≤ ((if hitMax then S else hi0 : Int) : ℝ) / (S : ℝ) := by
      by_cases hm : hitMax = true
      · simp [hm, div_self S_ne_zero_real, Real.sin_le_one]
      · simp only [hm]
        by_cases h1 : x ≤ -(3 * Real.pi / 2)
        · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ -(3 * Real.pi / 2)
          · exact (sin_mono_piece_inc_lo (by linarith) hb hx_hi).trans hhi0_b
          · exact (hm (hhit_m3 (by linarith) (le_of_not_ge hb))).elim
        · by_cases h2 : x ≤ -(Real.pi / 2)
          · by_cases ha : -(3 * Real.pi / 2) ≤ (a.lo : ℝ) / (S : ℝ)
            · exact (sin_mono_piece_dec_lo ha h2 hx_lo).trans hhi0_a
            · exact (hm (hhit_m3 (le_of_not_ge ha) (by linarith))).elim
          · by_cases h3 : x ≤ Real.pi / 2
            · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ Real.pi / 2
              · exact (sin_mono_piece_inc (by linarith) hb hx_hi).trans hhi0_b
              · exact (hm (hhit_p1 (by linarith) (le_of_not_ge hb))).elim
            · by_cases h4 : x ≤ 3 * Real.pi / 2
              · by_cases ha : Real.pi / 2 ≤ (a.lo : ℝ) / (S : ℝ)
                · exact (sin_mono_piece_dec ha h4 hx_lo).trans hhi0_a
                · exact (hm (hhit_p1 (le_of_not_ge ha) (by linarith))).elim
              · exact (sin_mono_piece_inc_hi (by linarith) (by linarith) hx_hi).trans hhi0_b
    constructor
    · dsimp
      rw [div_le_iff₀ S_pos_real]
      have hmax : ((max (-S) (if hitMin then -S else lo0) : Int) : ℝ) =
          max (-(S : ℝ)) (((if hitMin then -S else lo0 : Int) : ℝ)) := by push_cast; rfl
      rw [hmax]
      exact max_le (by nlinarith [Real.neg_one_le_sin x, S_pos_real])
        ((div_le_iff₀ S_pos_real).mp hlo_ok)
    · dsimp
      rw [le_div_iff₀ S_pos_real]
      have hmin : ((min S (if hitMax then S else hi0) : Int) : ℝ) =
          min (S : ℝ) (((if hitMax then S else hi0 : Int) : ℝ)) := by push_cast; rfl
      rw [hmin]
      exact le_min (by nlinarith [Real.sin_le_one x, S_pos_real])
        ((le_div_iff₀ S_pos_real).mp hhi_ok)

private theorem cos_mono_piece_dec {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ Real.pi)
    (huv : u ≤ v) : Real.cos v ≤ Real.cos u :=
  Real.antitoneOn_cos ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv

private theorem cos_mono_piece_inc {u v : ℝ} (hu : Real.pi ≤ u) (hv : v ≤ 2 * Real.pi)
    (huv : u ≤ v) : Real.cos u ≤ Real.cos v := by
  have h1 : Real.cos u = Real.cos (2 * Real.pi - u) := by rw [Real.cos_two_pi_sub]
  have h2 : Real.cos v = Real.cos (2 * Real.pi - v) := by rw [Real.cos_two_pi_sub]
  rw [h1, h2]
  exact cos_mono_piece_dec (by linarith) (by linarith) (by linarith)

private theorem cos_mono_piece_dec_hi {u v : ℝ} (hu : 2 * Real.pi ≤ u) (hv : v ≤ 3 * Real.pi)
    (huv : u ≤ v) : Real.cos v ≤ Real.cos u := by
  have h1 : Real.cos u = Real.cos (u - 2 * Real.pi) := by rw [Real.cos_sub_two_pi]
  have h2 : Real.cos v = Real.cos (v - 2 * Real.pi) := by rw [Real.cos_sub_two_pi]
  rw [h1, h2]
  exact cos_mono_piece_dec (by linarith) (by linarith) (by linarith)

private theorem cos_mono_piece_inc_lo {u v : ℝ} (hu : -Real.pi ≤ u) (hv : v ≤ 0)
    (huv : u ≤ v) : Real.cos u ≤ Real.cos v := by
  have h := cos_mono_piece_dec (u := -v) (v := -u) (by linarith) (by linarith) (by linarith)
  simpa [Real.cos_neg] using h

private theorem cos_mono_piece_dec_lo {u v : ℝ} (hu : -(2 * Real.pi) ≤ u) (hv : v ≤ -Real.pi)
    (huv : u ≤ v) : Real.cos v ≤ Real.cos u := by
  have h := cos_mono_piece_inc (u := -v) (v := -u) (by linarith) (by linarith) (by linarith)
  simpa [Real.cos_neg] using h

private theorem cos_mono_piece_inc_lo2 {u v : ℝ} (hu : -(3 * Real.pi) ≤ u) (hv : v ≤ -(2 * Real.pi))
    (huv : u ≤ v) : Real.cos u ≤ Real.cos v := by
  have h := cos_mono_piece_dec_hi (u := -v) (v := -u) (by linarith) (by linarith) (by linarith)
  simpa [Real.cos_neg] using h

theorem cos_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (cos a).Contains (Real.cos x) := by
  unfold cos
  split_ifs with hbad
  · rw [contains_iff_mul]; dsimp; push_cast
    exact ⟨by nlinarith [Real.neg_one_le_cos x, S_pos_real],
      by nlinarith [Real.cos_le_one x, S_pos_real]⟩
  · have hok : -(7 * S) ≤ a.lo ∧ a.hi ≤ 7 * S ∧ a.lo ≤ a.hi := by
      have h : (-(7 * S) ≤ a.lo ∧ a.hi ≤ 7 * S) ∧ a.lo ≤ a.hi := by
        simpa [Bool.or_eq_true] using hbad
      exact ⟨h.1.1, h.1.2, h.2⟩
    have hx_lo : (a.lo : ℝ) / (S : ℝ) ≤ x := hx.1
    have hx_hi : x ≤ (a.hi : ℝ) / (S : ℝ) := hx.2
    have ha_lo7 : (-7 : ℝ) ≤ (a.lo : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ S_pos_real]
      have : (-(7 * S) : Int) ≤ a.lo := hok.1
      have hR : (-(7 * (S : ℝ))) ≤ (a.lo : ℝ) := by exact_mod_cast this
      linarith
    have ha_hi7 : (a.hi : ℝ) / (S : ℝ) ≤ 7 := by
      rw [div_le_iff₀ S_pos_real]; exact_mod_cast hok.2.1
    have hx_lo7 : (-7 : ℝ) ≤ x := ha_lo7.trans hx_lo
    have hx_hi7 : x ≤ 7 := hx_hi.trans ha_hi7
    have hpi3 := Real.pi_gt_three
    have hca := cosPtRaw_contains a.lo
    have hcb := cosPtRaw_contains a.hi
    set ca := cosPtRaw a.lo
    set cb := cosPtRaw a.hi
    set lo0 := min ca.lo cb.lo
    set hi0 := max ca.hi cb.hi
    set hitMax : Bool :=
      (a.lo ≤ -2 * piLo && -2 * piHi ≤ a.hi) || (a.lo ≤ 0 && 0 ≤ a.hi) ||
      (a.lo ≤ 2 * piHi && 2 * piLo ≤ a.hi)
    set hitMin : Bool :=
      (a.lo ≤ -piLo && -piHi ≤ a.hi) || (a.lo ≤ piHi && piLo ≤ a.hi)
    have hlo0_a : (lo0 : ℝ) / (S : ℝ) ≤ Real.cos ((a.lo : ℝ) / (S : ℝ)) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left ca.lo cb.lo) S_pos_real.le).trans hca.1
    have hlo0_b : (lo0 : ℝ) / (S : ℝ) ≤ Real.cos ((a.hi : ℝ) / (S : ℝ)) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right ca.lo cb.lo) S_pos_real.le).trans hcb.1
    have hhi0_a : Real.cos ((a.lo : ℝ) / (S : ℝ)) ≤ (hi0 : ℝ) / (S : ℝ) :=
      hca.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left ca.hi cb.hi) S_pos_real.le)
    have hhi0_b : Real.cos ((a.hi : ℝ) / (S : ℝ)) ≤ (hi0 : ℝ) / (S : ℝ) :=
      hcb.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right ca.hi cb.hi) S_pos_real.le)
    have hhit_m2 : (a.lo : ℝ) / (S : ℝ) ≤ -(2 * Real.pi) → -(2 * Real.pi) ≤ (a.hi : ℝ) / (S : ℝ) →
        hitMax = true := by
      intro h1 h2
      have hc1 : a.lo ≤ -(2 * piLo) := by
        have hlt := piLo_lt_real
        have : (a.lo : ℝ) < (-(2 * piLo) : Int) := by
          push_cast; rw [div_le_iff₀ S_pos_real] at h1; rw [div_lt_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      have hc2 : -(2 * piHi) ≤ a.hi := by
        have hlt := real_lt_piHi
        have : (-(2 * piHi) : Int) < (a.hi : ℝ) := by
          push_cast; rw [le_div_iff₀ S_pos_real] at h2; rw [lt_div_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      simp [hitMax, hc1, hc2]
    have hhit_0 : (a.lo : ℝ) / (S : ℝ) ≤ 0 → 0 ≤ (a.hi : ℝ) / (S : ℝ) → hitMax = true := by
      intro h1 h2
      have hc1 : a.lo ≤ 0 := by
        have : (a.lo : ℝ) ≤ 0 := by rw [div_le_iff₀ S_pos_real] at h1; linarith
        exact_mod_cast this
      have hc2 : 0 ≤ a.hi := by
        have : (0 : ℝ) ≤ a.hi := by rw [le_div_iff₀ S_pos_real] at h2; linarith
        exact_mod_cast this
      simp [hitMax, hc1, hc2]
    have hhit_p2 : (a.lo : ℝ) / (S : ℝ) ≤ 2 * Real.pi → 2 * Real.pi ≤ (a.hi : ℝ) / (S : ℝ) →
        hitMax = true := by
      intro h1 h2
      have hc1 : a.lo ≤ 2 * piHi := by
        have hlt := real_lt_piHi
        have : (a.lo : ℝ) < (2 * piHi : Int) := by
          push_cast; rw [div_le_iff₀ S_pos_real] at h1; rw [lt_div_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      have hc2 : 2 * piLo ≤ a.hi := by
        have hlt := piLo_lt_real
        have : (2 * piLo : Int) < (a.hi : ℝ) := by
          push_cast; rw [le_div_iff₀ S_pos_real] at h2; rw [div_lt_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      simp [hitMax, hc1, hc2]
    have hhit_m1 : (a.lo : ℝ) / (S : ℝ) ≤ -Real.pi → -Real.pi ≤ (a.hi : ℝ) / (S : ℝ) →
        hitMin = true := by
      intro h1 h2
      have hc1 : a.lo ≤ -piLo := by
        have hlt := piLo_lt_real
        have : (a.lo : ℝ) < (-piLo : Int) := by
          push_cast; rw [div_le_iff₀ S_pos_real] at h1; rw [div_lt_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      have hc2 : -piHi ≤ a.hi := by
        have hlt := real_lt_piHi
        have : (-piHi : Int) < (a.hi : ℝ) := by
          push_cast; rw [le_div_iff₀ S_pos_real] at h2; rw [lt_div_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      simp [hitMin, hc1, hc2]
    have hhit_p1 : (a.lo : ℝ) / (S : ℝ) ≤ Real.pi → Real.pi ≤ (a.hi : ℝ) / (S : ℝ) →
        hitMin = true := by
      intro h1 h2
      have hc1 : a.lo ≤ piHi := by
        have hlt := real_lt_piHi
        have : (a.lo : ℝ) < (piHi : ℝ) := by
          rw [div_le_iff₀ S_pos_real] at h1; rw [lt_div_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      have hc2 : piLo ≤ a.hi := by
        have hlt := piLo_lt_real
        have : (piLo : ℝ) < (a.hi : ℝ) := by
          rw [le_div_iff₀ S_pos_real] at h2; rw [div_lt_iff₀ S_pos_real] at hlt; linarith
        exact_mod_cast this.le
      simp [hitMin, hc1, hc2]
    have hlo_ok : ((if hitMin then -S else lo0 : Int) : ℝ) / (S : ℝ) ≤ Real.cos x := by
      by_cases hm : hitMin = true
      · simp [hm, neg_div, div_self S_ne_zero_real, Real.neg_one_le_cos]
      · simp only [hm]
        by_cases h1 : x ≤ -(2 * Real.pi)
        · exact hlo0_a.trans (cos_mono_piece_inc_lo2 (by linarith) h1 hx_lo)
        · by_cases h2 : x ≤ -Real.pi
          · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ -Real.pi
            · exact hlo0_b.trans (cos_mono_piece_dec_lo (by linarith) hb hx_hi)
            · exact (hm (hhit_m1 (by linarith) (le_of_not_ge hb))).elim
          · by_cases h3 : x ≤ 0
            · by_cases ha : -Real.pi ≤ (a.lo : ℝ) / (S : ℝ)
              · exact hlo0_a.trans (cos_mono_piece_inc_lo ha h3 hx_lo)
              · exact (hm (hhit_m1 (le_of_not_ge ha) (by linarith))).elim
            · by_cases h4 : x ≤ Real.pi
              · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ Real.pi
                · exact hlo0_b.trans (cos_mono_piece_dec (by linarith) hb hx_hi)
                · exact (hm (hhit_p1 (by linarith) (le_of_not_ge hb))).elim
              · by_cases h5 : x ≤ 2 * Real.pi
                · by_cases ha : Real.pi ≤ (a.lo : ℝ) / (S : ℝ)
                  · exact hlo0_a.trans (cos_mono_piece_inc ha h5 hx_lo)
                  · exact (hm (hhit_p1 (le_of_not_ge ha) (by linarith))).elim
                · exact hlo0_b.trans (cos_mono_piece_dec_hi (by linarith) (by linarith) hx_hi)
    have hhi_ok : Real.cos x ≤ ((if hitMax then S else hi0 : Int) : ℝ) / (S : ℝ) := by
      by_cases hm : hitMax = true
      · simp [hm, div_self S_ne_zero_real, Real.cos_le_one]
      · simp only [hm]
        by_cases h1 : x ≤ -(2 * Real.pi)
        · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ -(2 * Real.pi)
          · exact (cos_mono_piece_inc_lo2 (by linarith) hb hx_hi).trans hhi0_b
          · exact (hm (hhit_m2 (by linarith) (le_of_not_ge hb))).elim
        · by_cases h2 : x ≤ -Real.pi
          · by_cases ha : -(2 * Real.pi) ≤ (a.lo : ℝ) / (S : ℝ)
            · exact (cos_mono_piece_dec_lo ha h2 hx_lo).trans hhi0_a
            · exact (hm (hhit_m2 (le_of_not_ge ha) (by linarith))).elim
          · by_cases h3 : x ≤ 0
            · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ 0
              · exact (cos_mono_piece_inc_lo (by linarith) hb hx_hi).trans hhi0_b
              · exact (hm (hhit_0 (by linarith) (le_of_not_ge hb))).elim
            · by_cases h4 : x ≤ Real.pi
              · by_cases ha : 0 ≤ (a.lo : ℝ) / (S : ℝ)
                · exact (cos_mono_piece_dec ha h4 hx_lo).trans hhi0_a
                · exact (hm (hhit_0 (le_of_not_ge ha) (by linarith))).elim
              · by_cases h5 : x ≤ 2 * Real.pi
                · by_cases hb : (a.hi : ℝ) / (S : ℝ) ≤ 2 * Real.pi
                  · exact (cos_mono_piece_inc (by linarith) hb hx_hi).trans hhi0_b
                  · exact (hm (hhit_p2 (by linarith) (le_of_not_ge hb))).elim
                · by_cases ha : 2 * Real.pi ≤ (a.lo : ℝ) / (S : ℝ)
                  · exact (cos_mono_piece_dec_hi ha (by linarith) hx_lo).trans hhi0_a
                  · exact (hm (hhit_p2 (le_of_not_ge ha) (by linarith))).elim
    constructor
    · dsimp
      rw [div_le_iff₀ S_pos_real]
      have hmax : ((max (-S) (if hitMin then -S else lo0) : Int) : ℝ) =
          max (-(S : ℝ)) (((if hitMin then -S else lo0 : Int) : ℝ)) := by push_cast; rfl
      rw [hmax]
      exact max_le (by nlinarith [Real.neg_one_le_cos x, S_pos_real])
        ((div_le_iff₀ S_pos_real).mp hlo_ok)
    · dsimp
      rw [le_div_iff₀ S_pos_real]
      have hmin : ((min S (if hitMax then S else hi0) : Int) : ℝ) =
          min (S : ℝ) (((if hitMax then S else hi0 : Int) : ℝ)) := by push_cast; rfl
      rw [hmin]
      exact le_min (by nlinarith [Real.cos_le_one x, S_pos_real])
        ((le_div_iff₀ S_pos_real).mp hhi_ok)

/-! ### Monotonicity-Certified `asin`, `acos`, `atan` Soundness -/

theorem certAsinLo_sound {y lo : Int} {x : ℝ}
    (h : certAsinLo y lo = true) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : (y : ℝ) / (S : ℝ) ≤ x) :
    (lo : ℝ) / (S : ℝ) ≤ Real.arcsin x := by
  unfold certAsinLo at h
  rcases Bool.or_eq_true_iff.mp h with htriv | hchk
  · have hlo : lo = -halfPiHi := by simpa using htriv
    subst hlo
    have hlt := real_lt_halfPiHi
    have : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by
      push_cast; ring
    rw [this]
    linarith [Real.neg_pi_div_two_le_arcsin x]
  · obtain ⟨⟨h1, h2⟩, h3⟩ : (-halfPiLo ≤ lo ∧ lo ≤ halfPiLo) ∧ (sinPtRaw lo).hi ≤ y := by
      simpa [Bool.and_eq_true] using hchk
    have hlo_dom : (lo : ℝ) / (S : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hlt := halfPiLo_lt_real
      have h1R : ((-halfPiLo : Int) : ℝ) / (S : ℝ) ≤ (lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h1) S_pos_real.le
      have h2R : (lo : ℝ) / (S : ℝ) ≤ (halfPiLo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos_real.le
      have hneg : ((-halfPiLo : Int) : ℝ) / (S : ℝ) = -((halfPiLo : ℝ) / (S : ℝ)) := by
        push_cast; ring
      exact ⟨by linarith, by linarith⟩
    have hsin : Real.sin ((lo : ℝ) / (S : ℝ)) ≤ x := by
      have hs := (sinPtRaw_contains lo).2
      have h3R : ((sinPtRaw lo).hi : ℝ) / (S : ℝ) ≤ (y : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h3) S_pos_real.le
      exact hs.trans (h3R.trans hy)
    exact (Real.le_arcsin_iff_sin_le hlo_dom hx).mpr hsin

theorem certAsinHi_sound {y hi : Int} {x : ℝ}
    (h : certAsinHi y hi = true) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : x ≤ (y : ℝ) / (S : ℝ)) :
    Real.arcsin x ≤ (hi : ℝ) / (S : ℝ) := by
  unfold certAsinHi at h
  rcases Bool.or_eq_true_iff.mp h with htriv | hchk
  · have hhi : hi = halfPiHi := by simpa using htriv
    subst hhi
    linarith [Real.arcsin_le_pi_div_two x, real_lt_halfPiHi]
  · obtain ⟨⟨h1, h2⟩, h3⟩ : (-halfPiLo ≤ hi ∧ hi ≤ halfPiLo) ∧ y ≤ (sinPtRaw hi).lo := by
      simpa [Bool.and_eq_true] using hchk
    have hhi_dom : (hi : ℝ) / (S : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hlt := halfPiLo_lt_real
      have h1R : ((-halfPiLo : Int) : ℝ) / (S : ℝ) ≤ (hi : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h1) S_pos_real.le
      have h2R : (hi : ℝ) / (S : ℝ) ≤ (halfPiLo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos_real.le
      have hneg : ((-halfPiLo : Int) : ℝ) / (S : ℝ) = -((halfPiLo : ℝ) / (S : ℝ)) := by
        push_cast; ring
      exact ⟨by linarith, by linarith⟩
    have hsin : x ≤ Real.sin ((hi : ℝ) / (S : ℝ)) := by
      have hs := (sinPtRaw_contains hi).1
      have h3R : (y : ℝ) / (S : ℝ) ≤ ((sinPtRaw hi).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h3) S_pos_real.le
      exact hy.trans (h3R.trans hs)
    exact (Real.arcsin_le_iff_le_sin hx hhi_dom).mpr hsin

theorem asinPtRaw_contains {y : Int} (hy : -S ≤ y ∧ y ≤ S) :
    (asinPtRaw y).Contains (Real.arcsin ((y : ℝ) / (S : ℝ))) := by
  have hmem : (y : ℝ) / (S : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1R : -(S : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy.1
    have h2R : (y : ℝ) ≤ (S : ℝ) := by exact_mod_cast hy.2
    exact ⟨(le_div_iff₀ S_pos_real).mpr (by linarith), (div_le_iff₀ S_pos_real).mpr (by linarith)⟩
  rcases hbr : findAsinBracket y with ⟨lo, hi⟩
  simp only [asinPtRaw, hbr]
  split_ifs with h
  · obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨certAsinLo_sound hlo hmem le_rfl, certAsinHi_sound hhi hmem le_rfl⟩
  · constructor
    · dsimp
      have hneg : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by
        push_cast; ring
      rw [hneg]
      linarith [Real.neg_pi_div_two_le_arcsin ((y : ℝ) / (S : ℝ)), real_lt_halfPiHi]
    · dsimp
      linarith [Real.arcsin_le_pi_div_two ((y : ℝ) / (S : ℝ)), real_lt_halfPiHi]

theorem asin_contains {a r : FixedIv} {x : ℝ}
    (h : asin a = some r) (hx : a.Contains x) :
    r.Contains (Real.arcsin x) ∧ x ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold asin at h
  by_cases hbad : (a.lo < -S || S < a.hi || a.hi < a.lo) = true
  · simp [hbad] at h
  · simp [hbad] at h
    subst h
    have hok : -S ≤ a.lo ∧ a.hi ≤ S ∧ a.lo ≤ a.hi := by
      have h1 : (-S ≤ a.lo ∧ a.hi ≤ S) ∧ a.lo ≤ a.hi := by simpa [Bool.or_eq_true] using hbad
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    have hlo_pt := asinPtRaw_contains (y := a.lo) ⟨hok.1, hok.2.2.trans hok.2.1⟩
    have hhi_pt := asinPtRaw_contains (y := a.hi) ⟨hok.1.trans hok.2.2, hok.2.1⟩
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1R : -(S : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hok.1
      have h2R : (a.hi : ℝ) ≤ (S : ℝ) := by exact_mod_cast hok.2.1
      exact ⟨((le_div_iff₀ S_pos_real).mpr (by linarith)).trans hx.1,
        hx.2.trans ((div_le_iff₀ S_pos_real).mpr (by linarith))⟩
    refine ⟨⟨?_, ?_⟩, hx_mem⟩
    · exact hlo_pt.1.trans (Real.arcsin_le_arcsin hx.1)
    · exact (Real.arcsin_le_arcsin hx.2).trans hhi_pt.2

theorem certAcosLo_sound {y lo : Int} {x : ℝ}
    (h : certAcosLo y lo = true) (hy : x ≤ (y : ℝ) / (S : ℝ)) :
    (lo : ℝ) / (S : ℝ) ≤ Real.arccos x := by
  unfold certAcosLo at h
  rcases Bool.or_eq_true_iff.mp h with htriv | hchk
  · have hlo : lo = 0 := by simpa using htriv
    subst hlo
    simpa using Real.arccos_nonneg x
  · obtain ⟨⟨h1, h2⟩, h3⟩ : (0 ≤ lo ∧ lo ≤ piLo) ∧ y ≤ (cosPtRaw lo).lo := by
      simpa [Bool.and_eq_true] using hchk
    have hlo0 : (0 : ℝ) ≤ (lo : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast h1) S_pos_real.le
    have hloPi : (lo : ℝ) / (S : ℝ) ≤ Real.pi := by
      have h2R : (lo : ℝ) / (S : ℝ) ≤ (piLo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos_real.le
      exact h2R.trans piLo_lt_real.le
    have hcos : x ≤ Real.cos ((lo : ℝ) / (S : ℝ)) := by
      have hc := (cosPtRaw_contains lo).1
      have h3R : (y : ℝ) / (S : ℝ) ≤ ((cosPtRaw lo).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h3) S_pos_real.le
      exact hy.trans (h3R.trans hc)
    have hanti := Real.antitone_arccos hcos
    rwa [Real.arccos_cos hlo0 hloPi] at hanti

theorem certAcosHi_sound {y hi : Int} {x : ℝ}
    (h : certAcosHi y hi = true) (hy : (y : ℝ) / (S : ℝ) ≤ x) :
    Real.arccos x ≤ (hi : ℝ) / (S : ℝ) := by
  unfold certAcosHi at h
  rcases Bool.or_eq_true_iff.mp h with htriv | hchk
  · have hhi : hi = piHi := by simpa using htriv
    subst hhi
    exact (Real.arccos_le_pi x).trans real_lt_piHi.le
  · obtain ⟨⟨h1, h2⟩, h3⟩ : (0 ≤ hi ∧ hi ≤ piLo) ∧ (cosPtRaw hi).hi ≤ y := by
      simpa [Bool.and_eq_true] using hchk
    have hhi0 : (0 : ℝ) ≤ (hi : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast h1) S_pos_real.le
    have hhiPi : (hi : ℝ) / (S : ℝ) ≤ Real.pi := by
      have h2R : (hi : ℝ) / (S : ℝ) ≤ (piLo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos_real.le
      exact h2R.trans piLo_lt_real.le
    have hcos : Real.cos ((hi : ℝ) / (S : ℝ)) ≤ x := by
      have hc := (cosPtRaw_contains hi).2
      have h3R : ((cosPtRaw hi).hi : ℝ) / (S : ℝ) ≤ (y : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h3) S_pos_real.le
      exact hc.trans (h3R.trans hy)
    have hanti := Real.antitone_arccos hcos
    rwa [Real.arccos_cos hhi0 hhiPi] at hanti

theorem acosPtRaw_contains (y : Int) :
    (acosPtRaw y).Contains (Real.arccos ((y : ℝ) / (S : ℝ))) := by
  rcases hbr : findAcosBracket y with ⟨lo, hi⟩
  simp only [acosPtRaw, hbr]
  split_ifs with h
  · obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨certAcosLo_sound hlo le_rfl, certAcosHi_sound hhi le_rfl⟩
  · constructor
    · simpa using Real.arccos_nonneg ((y : ℝ) / (S : ℝ))
    · exact (Real.arccos_le_pi _).trans real_lt_piHi.le

theorem acos_contains {a r : FixedIv} {x : ℝ}
    (h : acos a = some r) (hx : a.Contains x) :
    r.Contains (Real.arccos x) ∧ x ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold acos at h
  by_cases hbad : (a.lo < -S || S < a.hi || a.hi < a.lo) = true
  · simp [hbad] at h
  · simp [hbad] at h
    subst h
    have hok : -S ≤ a.lo ∧ a.hi ≤ S ∧ a.lo ≤ a.hi := by
      have h1 : (-S ≤ a.lo ∧ a.hi ≤ S) ∧ a.lo ≤ a.hi := by simpa [Bool.or_eq_true] using hbad
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    have hlo_pt := acosPtRaw_contains a.hi
    have hhi_pt := acosPtRaw_contains a.lo
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1R : -(S : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hok.1
      have h2R : (a.hi : ℝ) ≤ (S : ℝ) := by exact_mod_cast hok.2.1
      exact ⟨((le_div_iff₀ S_pos_real).mpr (by linarith)).trans hx.1,
        hx.2.trans ((div_le_iff₀ S_pos_real).mpr (by linarith))⟩
    refine ⟨⟨?_, ?_⟩, hx_mem⟩
    · exact hlo_pt.1.trans (Real.arccos_le_arccos hx.2)
    · exact (Real.arccos_le_arccos hx.1).trans hhi_pt.2

theorem certAtanLo_sound {y lo : Int} {x : ℝ}
    (h : certAtanLo y lo = true) (hy : (y : ℝ) / (S : ℝ) ≤ x) :
    (lo : ℝ) / (S : ℝ) ≤ Real.arctan x := by
  unfold certAtanLo at h
  rcases Bool.or_eq_true_iff.mp h with htriv | hchk
  · have hlo : lo = -halfPiHi := by simpa using htriv
    subst hlo
    have hneg : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by
      push_cast; ring
    rw [hneg]
    linarith [Real.neg_pi_div_two_lt_arctan x, real_lt_halfPiHi]
  · obtain ⟨⟨h1, h2⟩, ⟨hcpos, hml⟩, hmh⟩ :
        (-halfPiLo ≤ lo ∧ lo ≤ halfPiLo) ∧
          (0 < (cosPtRaw lo).lo ∧ (sinPtRaw lo).hi * S ≤ y * (cosPtRaw lo).lo) ∧
          (sinPtRaw lo).hi * S ≤ y * (cosPtRaw lo).hi := by
      simpa [Bool.and_eq_true] using hchk
    have hlt := halfPiLo_lt_real
    have hneg : ((-halfPiLo : Int) : ℝ) / (S : ℝ) = -((halfPiLo : ℝ) / (S : ℝ)) := by
      push_cast; ring
    have hlo_gt : -(Real.pi / 2) < (lo : ℝ) / (S : ℝ) := by
      have h1R : ((-halfPiLo : Int) : ℝ) / (S : ℝ) ≤ (lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h1) S_pos_real.le
      linarith
    have hlo_lt : (lo : ℝ) / (S : ℝ) < Real.pi / 2 := by
      have h2R : (lo : ℝ) / (S : ℝ) ≤ (halfPiLo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos_real.le
      linarith
    have hcos_iv := (contains_iff_mul _ _).mp (cosPtRaw_contains lo)
    have hsin_iv := (contains_iff_mul _ _).mp (sinPtRaw_contains lo)
    have hcos_pos : 0 < Real.cos ((lo : ℝ) / (S : ℝ)) := by
      have hcp : (0 : ℝ) < ((cosPtRaw lo).lo : ℝ) := by exact_mod_cast hcpos
      nlinarith [S_pos_real, hcos_iv.1]
    have hmlR : ((sinPtRaw lo).hi : ℝ) * (S : ℝ) ≤ (y : ℝ) * ((cosPtRaw lo).lo : ℝ) := by
      exact_mod_cast hml
    have hmhR : ((sinPtRaw lo).hi : ℝ) * (S : ℝ) ≤ (y : ℝ) * ((cosPtRaw lo).hi : ℝ) := by
      exact_mod_cast hmh
    have hprod : ((sinPtRaw lo).hi : ℝ) * (S : ℝ) ≤ (y : ℝ) * ((S : ℝ) * Real.cos ((lo : ℝ) / (S : ℝ))) := by
      by_cases hy0 : (0 : ℝ) ≤ y
      · exact hmlR.trans (mul_le_mul_of_nonneg_left hcos_iv.1 hy0)
      · exact hmhR.trans (mul_le_mul_of_nonpos_left hcos_iv.2 (le_of_not_ge hy0))
    have hsin_le_ycos : Real.sin ((lo : ℝ) / (S : ℝ)) ≤ ((y : ℝ) / (S : ℝ)) * Real.cos ((lo : ℝ) / (S : ℝ)) := by
      have h1' : (S : ℝ) * ((S : ℝ) * Real.sin ((lo : ℝ) / (S : ℝ))) ≤
          (y : ℝ) * ((S : ℝ) * Real.cos ((lo : ℝ) / (S : ℝ))) := by
        nlinarith [S_pos_real, hsin_iv.2, hprod]
      have h2' : (S : ℝ) * Real.sin ((lo : ℝ) / (S : ℝ)) ≤ (y : ℝ) * Real.cos ((lo : ℝ) / (S : ℝ)) := by
        nlinarith [S_pos_real]
      rw [div_mul_eq_mul_div, le_div_iff₀ S_pos_real]
      linarith
    have htan : Real.tan ((lo : ℝ) / (S : ℝ)) ≤ x := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
      exact hsin_le_ycos.trans (mul_le_mul_of_nonneg_right hy hcos_pos.le)
    have hmono := Real.arctan_mono htan
    rwa [Real.arctan_tan hlo_gt hlo_lt] at hmono

theorem certAtanHi_sound {y hi : Int} {x : ℝ}
    (h : certAtanHi y hi = true) (hy : x ≤ (y : ℝ) / (S : ℝ)) :
    Real.arctan x ≤ (hi : ℝ) / (S : ℝ) := by
  unfold certAtanHi at h
  rcases Bool.or_eq_true_iff.mp h with htriv | hchk
  · have hhi : hi = halfPiHi := by simpa using htriv
    subst hhi
    linarith [Real.arctan_lt_pi_div_two x, real_lt_halfPiHi]
  · obtain ⟨⟨h1, h2⟩, ⟨hcpos, hml⟩, hmh⟩ :
        (-halfPiLo ≤ hi ∧ hi ≤ halfPiLo) ∧
          (0 < (cosPtRaw hi).lo ∧ y * (cosPtRaw hi).lo ≤ (sinPtRaw hi).lo * S) ∧
          y * (cosPtRaw hi).hi ≤ (sinPtRaw hi).lo * S := by
      simpa [Bool.and_eq_true] using hchk
    have hlt := halfPiLo_lt_real
    have hneg : ((-halfPiLo : Int) : ℝ) / (S : ℝ) = -((halfPiLo : ℝ) / (S : ℝ)) := by
      push_cast; ring
    have hhi_gt : -(Real.pi / 2) < (hi : ℝ) / (S : ℝ) := by
      have h1R : ((-halfPiLo : Int) : ℝ) / (S : ℝ) ≤ (hi : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h1) S_pos_real.le
      linarith
    have hhi_lt : (hi : ℝ) / (S : ℝ) < Real.pi / 2 := by
      have h2R : (hi : ℝ) / (S : ℝ) ≤ (halfPiLo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos_real.le
      linarith
    have hcos_iv := (contains_iff_mul _ _).mp (cosPtRaw_contains hi)
    have hsin_iv := (contains_iff_mul _ _).mp (sinPtRaw_contains hi)
    have hcos_pos : 0 < Real.cos ((hi : ℝ) / (S : ℝ)) := by
      have hcp : (0 : ℝ) < ((cosPtRaw hi).lo : ℝ) := by exact_mod_cast hcpos
      nlinarith [S_pos_real, hcos_iv.1]
    have hmlR : (y : ℝ) * ((cosPtRaw hi).lo : ℝ) ≤ ((sinPtRaw hi).lo : ℝ) * (S : ℝ) := by
      exact_mod_cast hml
    have hmhR : (y : ℝ) * ((cosPtRaw hi).hi : ℝ) ≤ ((sinPtRaw hi).lo : ℝ) * (S : ℝ) := by
      exact_mod_cast hmh
    have hprod : (y : ℝ) * ((S : ℝ) * Real.cos ((hi : ℝ) / (S : ℝ))) ≤ ((sinPtRaw hi).lo : ℝ) * (S : ℝ) := by
      by_cases hy0 : (0 : ℝ) ≤ y
      · exact (mul_le_mul_of_nonneg_left hcos_iv.2 hy0).trans hmhR
      · exact (mul_le_mul_of_nonpos_left hcos_iv.1 (le_of_not_ge hy0)).trans hmlR
    have hycos_le_sin : ((y : ℝ) / (S : ℝ)) * Real.cos ((hi : ℝ) / (S : ℝ)) ≤ Real.sin ((hi : ℝ) / (S : ℝ)) := by
      have h1' : (y : ℝ) * ((S : ℝ) * Real.cos ((hi : ℝ) / (S : ℝ))) ≤
          (S : ℝ) * ((S : ℝ) * Real.sin ((hi : ℝ) / (S : ℝ))) := by
        nlinarith [S_pos_real, hsin_iv.1, hprod]
      have h2' : (y : ℝ) * Real.cos ((hi : ℝ) / (S : ℝ)) ≤ (S : ℝ) * Real.sin ((hi : ℝ) / (S : ℝ)) := by
        nlinarith [S_pos_real]
      rw [div_mul_eq_mul_div, div_le_iff₀ S_pos_real]
      linarith
    have htan : x ≤ Real.tan ((hi : ℝ) / (S : ℝ)) := by
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
      exact (mul_le_mul_of_nonneg_right hy hcos_pos.le).trans hycos_le_sin
    have hmono := Real.arctan_mono htan
    rwa [Real.arctan_tan hhi_gt hhi_lt] at hmono

theorem atanPtRaw_contains (y : Int) :
    (atanPtRaw y).Contains (Real.arctan ((y : ℝ) / (S : ℝ))) := by
  rcases hbr : findAtanBracket y with ⟨lo, hi⟩
  simp only [atanPtRaw, hbr]
  split_ifs with h
  · obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨certAtanLo_sound hlo le_rfl, certAtanHi_sound hhi le_rfl⟩
  · constructor
    · dsimp
      have hneg : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by
        push_cast; ring
      rw [hneg]
      linarith [Real.neg_pi_div_two_lt_arctan ((y : ℝ) / (S : ℝ)), real_lt_halfPiHi]
    · dsimp
      linarith [Real.arctan_lt_pi_div_two ((y : ℝ) / (S : ℝ)), real_lt_halfPiHi]

theorem atan_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (atan a).Contains (Real.arctan x) := by
  unfold atan
  split_ifs with hbad
  · constructor
    · dsimp
      have hneg : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by
        push_cast; ring
      rw [hneg]
      linarith [Real.neg_pi_div_two_lt_arctan x, real_lt_halfPiHi]
    · dsimp
      linarith [Real.arctan_lt_pi_div_two x, real_lt_halfPiHi]
  · have hlo_pt := atanPtRaw_contains a.lo
    have hhi_pt := atanPtRaw_contains a.hi
    exact ⟨hlo_pt.1.trans (Real.arctan_mono hx.1),
      (Real.arctan_mono hx.2).trans hhi_pt.2⟩

end

end FixedIv
end DiskCovering.N30.Lower.Exact.FixedInterval
