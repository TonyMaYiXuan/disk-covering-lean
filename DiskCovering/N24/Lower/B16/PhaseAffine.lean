module

public import DiskCovering.N24.Lower.B16.StressPacket
public import DiskCovering.N24.Lower.Exact.AffineReplay
public import DiskCovering.Energy.Analytic.CosineCurvature

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseAffine
open DiskCovering.N24.Lower.Minimality (comparisonQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Interval.AffineBound DiskCovering.N24.Lower.Exact.AffineReplay Exact.Certificate.CompactStream
open scoped BigOperators

abbrev Axis := Fin 15
abbrev Constraint := Fin 36
abbrev Plane := Fin 2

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
  if h : k<15 then (if i=⟨k,h⟩ then 1 else 0) else 0

def gapTerm (k : ℕ) (i : Axis) : ℚ :=
  basis k i - (if k=0 then 0 else basis (k-1) i)

def sys (c : Cell) : System 15 36 where
  A j i := if j.val<32 then
    (if j.val%2=0 then 1 else -1)*gapTerm (j.val/2) i
    else (if j.val%2=0 then 1 else -1)*(channel c ((j.val-32)/2)).direction.getD i.val 0
  rhs j := if j.val<32 then
    (if j.val%2=0 then -(if j.val/2=15 then 1 else 0)
      else (if j.val/2=15 then 1 else 0)-(9861/125000:ℚ))
    else if j.val%2=0 then (channel c ((j.val-32)/2)).lower
    else -(channel c ((j.val-32)/2)).upper
  box _ := ⟨0,1⟩

def coeff (c : Cell) (i : Axis) : ℚ := if c.empty then 0 else c.gradient.getD i.val 0
def price (c : Cell) (j : Constraint) : ℚ :=
  ((c.dual.toList.filter (fun p => p.1=j.val)).map Prod.snd).sum

def code (c : Cell) : PriceCode 15 36 := .explicit (price c)
def boxCoeff (c : Cell) (i : Axis) := DiskCovering.Exact.Interval.pointBounds (coeff c i)
def paid (c : Cell) := DiskCovering.Exact.Interval.AffineBound.value (sys c) (propose (sys c) (boxCoeff c) (code c))

abbrev roundingPayment : ℚ := 1/10^11

def check (c : Cell) := decide (c.word.length=7 ∧ c.index.length=2 ∧ c.channels.size=2 ∧
  (∀ a∈c.channels.toList, a.direction.size=15 ∧ a.lower≤a.upper) ∧
  (∀ p∈c.dual.toList, p.1<36 ∧ 0<p.2) ∧
  (if c.empty then c.gradient.size=0 ∧ 0<paid c
   else c.gradient.size=15 ∧ comparisonQ^2<c.constant-roundingPayment+paid c))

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

structure PairPlane where
  lo : ℚ
  hi : ℚ
  curvature : ℚ
  weight : ℝ
  anchor : ℝ
  angle : ℝ

/-- Common-phase supporting quadratics, summed before any curvature payment. -/
theorem pair_support {n : ℕ} (p : Fin n → PairPlane)
    (checked : ∀ i, Energy.Analytic.CosineCurvature.check (p i).lo (p i).hi (p i).curvature=true)
    (hw : ∀ i, 0≤(p i).weight)
    (ha : ∀ i, (p i).anchor∈Set.Icc ((p i).lo:ℝ) ((p i).hi:ℝ))
    (ht : ∀ i, (p i).angle∈Set.Icc ((p i).lo:ℝ) ((p i).hi:ℝ)) :
    (∑ i, (2*(p i).weight*(1-Real.cos (2*Real.pi*(p i).anchor))+
      4*Real.pi*(p i).weight*Real.sin (2*Real.pi*(p i).anchor)*((p i).angle-(p i).anchor)+
      (8*Real.pi^2*(p i).weight*((p i).curvature:ℝ)/2)*((p i).angle-(p i).anchor)^2))
      ≤ ∑ i, 2*(p i).weight*(1-Real.cos (2*Real.pi*(p i).angle)) := by
  apply Finset.sum_le_sum
  intro i _
  exact Energy.Analytic.CosineCurvature.pair_tangent _ _ _ (checked i) _ _ _ (hw i) (ha i) (ht i)

def readChannel : Reader Channel := fun c => do
  let (a,c) ← readMany DiskCovering.N24.Lower.B16.StressPacket.readRat 15 c
  let (l,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  let (u,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  return (⟨a.toArray,l,u⟩,c)

def readDual : Reader (ℕ × ℚ) := fun c => do
  let (j,c) ← readNat c
  let (w,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  return ((j,w),c)

def readCell : Reader Cell := fun c => do
  let (word,c) ← readMany readNat 7 c
  let (source,c) ← readNat c
  let (index,c) ← readMany readNat 2 c
  let (channels,c) ← readMany readChannel 2 c
  let (tag,c) ← readNat c
  if tag>1 then none else
    let (k,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
    let (g,c) ← readList DiskCovering.N24.Lower.B16.StressPacket.readRat c
    let (d,c) ← readList readDual c
    return (⟨word,source,index,channels.toArray,tag=1,k,g.toArray,d.toArray⟩,c)

end DiskCovering.N24.Lower.B16.PhaseAffine
