module

public import DiskCovering.Exact.Interval.Interval

@[expose] public section

/-! Checked outward rational rounding, with a safe exact fallback.

Only the proposal uses integer division. Soundness does not assume a floor
algorithm, a positive scale, correct rounding, or bounded numerator sizes:
the original exact interval is retained unless the rational subset test
accepts the proposal. This changes arithmetic representation, not the real
set to which a subsequent theorem applies.
-/
namespace DiskCovering.Exact.Interval.Rounded

/-- Keep a proposal only if it contains the entire original interval. -/
def accept (original proposed : Bounds) : Bounds :=
  if CheckSubset original proposed then proposed else original

theorem accept_contains (original proposed : Bounds) {x : ℝ}
    (hx : Contains original x) : Contains (accept original proposed) x := by
  unfold accept
  split_ifs with h
  · exact DiskCovering.Exact.Interval.subset h hx
  · exact hx

/-- Integer division is an untrusted proposal mechanism. Zero scale is
allowed: it can never invalidate the independent subset check. -/
def proposal (scale : ℕ) (a : Bounds) : Bounds :=
  let lo : ℤ := (a.lo.num * (scale : ℤ)) / (a.lo.den : ℤ)
  let hi : ℤ := - ((-a.hi.num * (scale : ℤ)) / (a.hi.den : ℤ))
  ⟨(lo : ℚ)/(scale : ℚ), (hi : ℚ)/(scale : ℚ)⟩

def outward (scale : ℕ) (a : Bounds) : Bounds := accept a (proposal scale a)

theorem outward_contains (scale : ℕ) (a : Bounds) {x : ℝ}
    (hx : Contains a x) : Contains (outward scale a) x :=
  accept_contains a (proposal scale a) hx

/-- A proposed inward rounding is rejected; negative endpoints matter. -/
example : accept ⟨-3/7,3/7⟩ ⟨-2/5,2/5⟩=⟨-3/7,3/7⟩ := by decide +kernel
example : outward 10 ⟨-3/7,3/7⟩=⟨-1/2,1/2⟩ := by decide +kernel
example : outward 0 ⟨-3/7,3/7⟩=⟨-3/7,3/7⟩ := by decide +kernel


end DiskCovering.Exact.Interval.Rounded
