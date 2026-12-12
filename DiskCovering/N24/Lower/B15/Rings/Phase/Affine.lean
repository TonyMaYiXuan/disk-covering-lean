module

public import DiskCovering.N24.Lower.B16.StressPacket
public import DiskCovering.N24.Lower.Exact.AffineReplay
public import DiskCovering.Energy.Analytic.CosineCurvature

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.PhaseAffine
open DiskCovering.N24.Lower.Minimality (comparisonQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Interval.AffineBound DiskCovering.N24.Lower.Exact.AffineReplay Exact.Certificate.CompactStream
open scoped BigOperators

abbrev Axis := Fin 14
abbrev Constraint := Fin 36
abbrev Plane := Fin 3

structure Channel where
  direction : Array ℚ
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Inhabited

structure Cell where
  word : List ℕ
  source : ℕ
  index : List ℕ
  channels : Array Channel
  empty : Bool
  constant : ℚ
  gradient : Array ℚ
  dual : Array (ℕ × ℚ)

def channel (c : Cell) (k : ℕ) : Channel :=
  c.channels.getD k ⟨#[],0,0⟩

def basis (k : ℕ) (i : Axis) : ℚ :=
  if h : k<14 then (if i=⟨k,h⟩ then 1 else 0) else 0

def gapTerm (k : ℕ) (i : Axis) : ℚ :=
  basis k i - (if k=0 then 0 else basis (k-1) i)

def sys (c : Cell) : System 14 36 where
  A j i := if j.val<30 then
    (if j.val%2=0 then 1 else -1)*gapTerm (j.val/2) i
    else (if j.val%2=0 then 1 else -1)*(channel c ((j.val-30)/2)).direction.getD i.val 0
  rhs j := if j.val<30 then
    (if j.val%2=0 then -(if j.val/2=14 then 1 else 0)
      else (if j.val/2=14 then 1 else 0)-(9861/125000:ℚ))
    else if j.val%2=0 then (channel c ((j.val-30)/2)).lower
    else -(channel c ((j.val-30)/2)).upper
  box _ := ⟨0,1⟩

def coeff (c : Cell) (i : Axis) : ℚ := if c.empty then 0 else c.gradient.getD i.val 0
def price (c : Cell) (j : Constraint) : ℚ :=
  ((c.dual.toList.filter (fun p => p.1=j.val)).map Prod.snd).sum

def code (c : Cell) : PriceCode 14 36 := .explicit (price c)
def boxCoeff (c : Cell) (i : Axis) := DiskCovering.Exact.Interval.pointBounds (coeff c i)
def paid (c : Cell) := DiskCovering.Exact.Interval.AffineBound.value (sys c) (propose (sys c) (boxCoeff c) (code c))

abbrev roundingPayment : ℚ := 0

def check (c : Cell) := decide (c.word.length=8 ∧ c.index.length=3 ∧ c.channels.size=3 ∧
  (∀ a∈c.channels.toList, a.direction.size=14 ∧ a.lower≤a.upper) ∧
  (∀ p∈c.dual.toList, p.1<36 ∧ 0<p.2) ∧
  (if c.empty then c.gradient.size=0 ∧ 0<paid c
   else c.gradient.size=14 ∧ comparisonQ^2<c.constant-roundingPayment+paid c))

noncomputable def support (c : Cell) (x : Axis → ℝ) : ℝ :=
  (c.constant:ℝ)-(roundingPayment:ℝ)+DiskCovering.Exact.Interval.AffineBound.dot (fun i => (coeff c i:ℝ)) x

/-- All affine residuals are charged at the endpoints of the same coordinate box. -/
theorem sound (c : Cell) (ok : check c=true) {x : Axis → ℝ} (hx : (sys c).Holds x)
    {E : ℝ} (tangent : c.empty=false → support c x≤E) : (comparisonQ:ℝ)^2<E := by
  obtain ⟨_,_,_,_,_,h⟩ := of_decide_eq_true ok
  have lower := propose_sound (sys c) (boxCoeff c) (code c)
    (fun i => (coeff c i:ℝ)) x (fun i => DiskCovering.Exact.Interval.pointBounds_contains _) hx
  change (paid c:ℝ) ≤ DiskCovering.Exact.Interval.AffineBound.dot (fun i => (coeff c i:ℝ)) x at lower
  cases he : c.empty with
  | true =>
    simp only [he, ite_true] at h
    have zero : DiskCovering.Exact.Interval.AffineBound.dot (fun i => (coeff c i:ℝ)) x = 0 := by
      simp [DiskCovering.Exact.Interval.AffineBound.dot, coeff, he]
    rw [zero] at lower
    have hp : (0:ℝ)<paid c := by exact_mod_cast h.2
    linarith
  | false =>
    simp only [he] at h
    have hp : (comparisonQ:ℝ)^2<(c.constant:ℝ)-(roundingPayment:ℝ)+paid c := by exact_mod_cast h.2
    have paid_le_support : (c.constant : ℝ) - roundingPayment + paid c ≤ support c x := by
      unfold support
      gcongr
    exact (hp.trans_le paid_le_support).trans_le (tangent he)

def readChannel : Reader Channel := fun c => do
  let (a,c) ← readMany B16.StressPacket.readRat 14 c
  let (l,c) ← B16.StressPacket.readRat c
  let (u,c) ← B16.StressPacket.readRat c
  return (⟨a.toArray,l,u⟩,c)

def readDual : Reader (ℕ × ℚ) := fun c => do
  let (j,c) ← readNat c
  let (w,c) ← B16.StressPacket.readRat c
  return ((j,w),c)

def readCell : Reader Cell := fun c => do
  let (word,c) ← readMany readNat 8 c
  let (source,c) ← readNat c
  let (index,c) ← readMany readNat 3 c
  let (channels,c) ← readMany readChannel 3 c
  let (tag,c) ← readNat c
  if tag>1 then none else
    let (k,c) ← B16.StressPacket.readRat c
    let (g,c) ← readList B16.StressPacket.readRat c
    let (d,c) ← readList readDual c
    return (⟨word,source,index,channels.toArray,tag=1,k,g.toArray,d.toArray⟩,c)

end DiskCovering.N24.Lower.B15.Rings.Phase.PhaseAffine
