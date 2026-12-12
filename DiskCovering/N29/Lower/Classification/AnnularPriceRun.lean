module

public import DiskCovering.N29.Lower.Classification.AnnularPhysical
public import DiskCovering.N29.Lower.Classification.AnnularPriceData
public import DiskCovering.N29.Lower.Classification.AnnularSinglePrice

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Exact.Interval Geometry.Circle.HarmonicCapTree Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.Classification.TenInnerRadial

def price15 : Price := ⟨rate15,slope15,intercept15⟩
def price17 : Price := ⟨rate17,slope17,intercept17⟩

def run (c : Price) (V W T : Bounds) : ℕ→Bool
  | 0 => leaf c V W T
  | k+1 => leaf c V W T || (
      if 2*(T.hi-T.lo)≥max (V.hi-V.lo) (W.hi-W.lo) then
        run c V W (leftHalf T) k && run c V W (rightHalf T) k
      else if V.hi-V.lo≥W.hi-W.lo then
        run c (leftHalf V) W T k && run c (rightHalf V) W T k
      else run c V (leftHalf W) T k && run c V (rightHalf W) T k)

theorem run_sound {c : Price} {v w t d R β A : ℝ} (H : Local v w t d R β A) (k : ℕ)
    {V W T : Bounds} (sv : Contains V v) (sw : Contains W w) (st : Contains T t)
    (ok : run c V W T k=true) : (c.slope:ℝ)*t+c.intercept≤v*w*Real.sin t/2-(A+(c.rate:ℝ)*β) := by
  induction k generalizing V W T with
  | zero => exact leaf_sound H sv sw st ok
  | succ k ih =>
    rw [run,Bool.or_eq_true_iff] at ok
    rcases ok with paid|both
    · exact leaf_sound H sv sw st paid
    split at both
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
      exact (midpoint_cases st).elim (fun s => ih sv sw s l) (fun s => ih sv sw s r)
    · split at both
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sv).elim (fun s => ih s sw st l) (fun s => ih s sw st r)
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sw).elim (fun s => ih sv s st l) (fun s => ih sv s st r)

end DiskCovering.N29.Lower.Classification.AnnularPrice
