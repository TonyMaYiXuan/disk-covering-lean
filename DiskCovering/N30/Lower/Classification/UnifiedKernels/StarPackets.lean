module

public import DiskCovering.N30.Lower.Classification.UnifiedKernels.GridTransfer
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.UnifiedKernels.StarPackets
open Geometry.Basic (length)

open DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport Exact.Interval

/-- Preorder node records. Each leaf carries one rational angle and two square-root bounds. -/
def readTree : ℕ → List ℕ → Option (Geometry.Circle.HarmonicCapTree.Tree × List ℕ)
  | 0, _ => none
  | fuel+1, 0 :: rest => do
    let (left, rest) ← readTree fuel rest
    let (right, rest) ← readTree fuel rest
    return (.split left right, rest)
  | _+1, tag :: a :: b :: c :: rest => do
    let mode ← match tag with
      | 1 => some Geometry.Circle.HarmonicCapTree.Mode.direct
      | 2 => some .increasing
      | 3 => some .decreasing
      | _ => none
    return (.leaf mode ⟨(a : ℚ)/1073741824, ⟨(b : ℚ)/1073741824, (c : ℚ)/1073741824⟩⟩, rest)
  | _+1, _ => none

structure Source where
  tick : ℕ
  limit : ℚ
  code : Exact.Certificate.CompactStream.Payload

def decode (r : Source) : Option Pair := do
  let arr ← r.code.decode
  let cells := arr.toList.map Int.toNat
  let (lo, next) ← readTree cells.length cells
  let (hi, left) ← readTree next.length next
  if left.isEmpty then return ⟨lo, hi⟩ else none

def b : ℚ := -253/100
def c : ℚ := 163/100
def E : ℚ := 11274645/27254929
def Source.radius (r : Source) : ℚ := (r.tick : ℚ)/65536

def Source.accept (r : Source) : Bool :=
  decide (1 + E < r.radius) &&
    match decode r with
    | none => false
    | some pair => DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport.check b c E r.radius r.limit pair

theorem Source.sound (r : Source) (ok : r.accept = true)
    {s : ℝ} (hs : 0 < s) (inside : Contains (radialBox E r.radius) s) :
    max (Geometry.Circle.HarmonicCircleMass.capMass b c r.radius s (((r.radius : ℝ)-s)^2))
      (Geometry.Circle.HarmonicCircleMass.capMass b c r.radius s ((E : ℝ)^2)) ≤ (r.limit : ℝ) := by
  unfold Source.accept at ok
  have paid := (Bool.and_eq_true_iff.mp ok).2
  cases de : decode r with
  | none => simp [de] at paid
  | some p =>
    exact endpoints_sound (by simpa only [de] using paid :
      DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport.check b c E r.radius r.limit p = true) hs inside

theorem Source.moved (r : Source) (ok : r.accept = true)
    {t s : ℝ} (outer : (r.radius : ℝ) ≤ t) (hs : 0 < s) (near : s ≤ 2)
    (eccentricity : (t-s)^2 ≤ (E : ℝ)^2) :
    max (Geometry.Circle.HarmonicCircleMass.capMass b c t s ((t-s)^2))
      (Geometry.Circle.HarmonicCircleMass.capMass b c t s ((E : ℝ)^2)) ≤ (r.limit : ℝ) := by
  unfold Source.accept at ok
  obtain ⟨outside, paid⟩ := Bool.and_eq_true_iff.mp ok
  have hE : 0 ≤ E := by norm_num [E]
  have hc : 0 < c := by norm_num [c]
  have density : 0 ≤ Geometry.Circle.HarmonicCircleMass.densityMinimum (b : ℝ) c E := by
    norm_num [Geometry.Circle.HarmonicCircleMass.densityMinimum, Geometry.Circle.HarmonicCircleMass.minimumPoint, b, c, E]
  cases de : decode r with
  | none => simp [de] at paid
  | some p =>
    have chk : DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport.check b c E r.radius r.limit p = true := by simpa only [de] using paid
    exact DiskCovering.N30.Lower.Classification.UnifiedKernels.GridTransfer.supported chk hc hE (of_decide_eq_true (by exact outside)) density outer hs near eccentricity

end DiskCovering.N30.Lower.Classification.UnifiedKernels.StarPackets
