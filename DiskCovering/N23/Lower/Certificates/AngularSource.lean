module

public import DiskCovering.N23.Lower.Certificates.Source
public import DiskCovering.Geometry.Rod.RodAngleCertificate

@[expose] public section

/-! A short-path certificate records the oriented gap span and its explicit
complementary-arc guard.  A short chord alone never chooses the short arc. -/
namespace DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular
open Root (gapCap)

/-- One physical short-window witness. `wrap` records the original cut.
The safe-window check, rather than cyclic index distance alone, decides
whether the short-arc implication is available. -/
structure Window where
  source : ℕ
  target : ℕ
  span : ℕ
  steps : ℕ
  path : List ℕ
  capNumerator : ℕ
  wrap : ℕ
  deriving DecidableEq, Repr

def angleDenominator : ℕ := 10^10

def capNumerator (steps : ℕ) : ℕ :=
  if steps = 2 then 804154286 else
  if steps = 4 then 1666326900 else
  if steps = 6 then 2698798198 else
  if steps = 8 then 4938788813 else 0

def Window.toWindow (w : Window) : Geometry.Rod.RodAngleCertificate.Window where
  start := (w.source : ℤ)
  span := w.span
  steps := w.steps
  path := w.path
  cap := (w.capNumerator : ℚ) / angleDenominator

def Window.toEdge (w : Window) : Exact.Root.IntegerDifferenceClosure.Edge where
  source := w.source
  target := w.target
  weight := (w.capNumerator : ℤ) - (w.wrap : ℤ) * angleDenominator

def Window.check (s : DiskCovering.N23.Lower.Certificates.AreaCertificate.Source) (w : Window) : Bool :=
  decide (w.source < s.boundary ∧ w.target < s.boundary ∧
    0 < w.span ∧ w.span < s.boundary ∧ w.wrap ≤ 1 ∧
    w.source + w.span = w.target + w.wrap * s.boundary ∧
    (w.steps = 2 ∨ w.steps = 4 ∨ w.steps = 6 ∨ w.steps = 8) ∧
    w.capNumerator = Angular.capNumerator w.steps) &&
  Geometry.Rod.RodAngleCertificate.pathCheck s.rods w.steps w.source w.target w.path &&
  decide ((w.span : ℚ) * gapCap < 1 - (w.capNumerator : ℚ) / angleDenominator)

structure Record where
  key : String
  source : DiskCovering.N23.Lower.Certificates.AreaCertificate.Source
  windows : List Window
  deriving DecidableEq, Repr

end DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular
