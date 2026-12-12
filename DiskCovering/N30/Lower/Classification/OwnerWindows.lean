module

public import DiskCovering.N30.Root.Comparison
meta import DiskCovering.N30.Root.Comparison
public import DiskCovering.N30.Configuration
public import DiskCovering.Exact.Interval.RationalTrig50
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.Geometry.Rod.RodAngleCertificate
meta import DiskCovering.N30.Configuration
meta import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
meta import DiskCovering.Geometry.Rod.RodAngleCertificate

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerWindows
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length vsub)

open Exact.Interval Geometry.UnitDiskVoronoi

def maxTurn : ℚ := 69966142/10^9

theorem gap_sine : Exact.Interval.RationalTrig50.checkSinPi maxTurn
    ⟨21803943380553/10^14,21803943380556/10^14⟩ = true := by native_decide

theorem actual_gap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i < (maxTurn : ℝ) := by
  refine (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [maxTurn]) ?_ i
  have hs := (Exact.Interval.RationalTrig50.checkSinPi_sound gap_sine).1
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at hs
  exact hU.trans ((show upperRadius < (21803943380553/100000000000000 : ℝ) by
    norm_num [upperRadius, upperRadiusQ]).trans_le hs)

inductive LengthBand where
  | four | six | eight
  deriving DecidableEq, Repr

instance : Fintype LengthBand :=
  Fintype.ofList [.four, .six, .eight] (by intro l; cases l <;> simp)

def LengthBand.steps : LengthBand → ℕ
  | .four => 4 | .six => 6 | .eight => 8

def LengthBand.cap : LengthBand → ℚ
  | .four => 143634/10^6 | .six => 226961/10^6 | .eight => 337280/10^6

def LengthBand.lowerNumerator : LengthBand → ℕ
  | .four => 43608132116032 | .six => 65412029927942 | .eight => 87215808795028

def LengthBand.box (l : LengthBand) : Bounds :=
  ⟨(l.lowerNumerator : ℚ)/10^14, ((l.lowerNumerator+3 : ℕ) : ℚ)/10^14⟩

theorem checked (l : LengthBand) :
    Exact.Interval.RationalTrig50.checkSinPi l.cap l.box = true ∧
      (l.steps : ℚ)*upperRadiusQ < 2*l.box.lo := by cases l <;> native_decide

theorem margin (l : LengthBand) : (l.steps : ℝ)*upperRadius < 2*Real.sin (Real.pi*(l.cap : ℝ)) := by
  have hlow : (l.steps : ℝ)*upperRadius < 2*(l.box.lo : ℝ) := by
    change (l.steps : ℝ)*(upperRadiusQ : ℝ) < 2*(l.box.lo : ℝ)
    exact_mod_cast (checked l).2
  linarith [(Exact.Interval.RationalTrig50.checkSinPi_sound (checked l).1).1]

/-- A bound for a marked interval of the actual owner lift, paid by a walk of four,
six or eight rods on the same physical graph. The short-arc test excludes the
opposite branch of the chord-sine equation. -/
theorem actual_window (rods : List (ℕ × ℕ)) (anchorNode : ℤ → ℕ)
    (point : ℕ → Point) (θ : ℤ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hU : ρ ≤ upperRadius)
    (physical : ∀ e ∈ rods, length (vsub (point e.1) (point e.2)) ≤ ρ)
    (anchor_eq : ∀ i, point (anchorNode i) = boundaryPoint (θ i))
    (gaps : ∀ i, 0 ≤ θ (i+1)-θ i ∧ θ (i+1)-θ i ≤ (maxTurn : ℝ))
    (l : LengthBand) (w : Geometry.Rod.RodAngleCertificate.Window) (hs : w.steps = l.steps)
    (hc : w.cap = l.cap) (hpath : w.check rods anchorNode maxTurn = true) :
    θ w.stop - θ w.start ≤ (l.cap : ℝ) := by
  rw [← hc]
  apply Geometry.Rod.RodAngleCertificate.window_sound hpath hρ hU physical anchor_eq gaps
  simpa only [hs,hc] using margin l

end DiskCovering.N30.Lower.Classification.OwnerWindows
