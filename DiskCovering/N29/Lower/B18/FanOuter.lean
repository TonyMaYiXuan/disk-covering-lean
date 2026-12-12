module

public import DiskCovering.N29.Lower.B18.FanCharge
meta import DiskCovering.N29.Lower.B18.FanCharge

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open Exact.Interval Geometry.Circle.HarmonicCapTree

def outerLeaf (V : Bounds) := massCheck V && decide (upperMass V≤181/1000)
def outerRun (V : Bounds) : ℕ → Bool
  | 0 => outerLeaf V
  | k+1 => outerLeaf V || (outerRun (leftHalf V) k && outerRun (rightHalf V) k)

theorem outerRun_sound {V : Bounds} (k : ℕ) (h : outerRun V k=true) {v : ℝ} (hv : Contains V v) :
    mass v≤181/1000 := by
  have leaf {T : Bounds} (C : outerLeaf T=true) (hT : Contains T v) : mass v≤181/1000 := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp C
    exact (upperMass_sound a hT).trans (by
      have h : upperMass T ≤ (181/1000:ℚ) := of_decide_eq_true b
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h)
  induction k generalizing V with
  | zero => exact leaf h hv
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp h with ha|hb
    · exact leaf ha hv
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hb
      rcases midpoint_cases hv with left|right
      · exact ih hl left
      · exact ih hr right

/-- The complete one-dimensional owner price uses a bounded dyadic
replay on the closed original physical interval. -/
theorem full_outer {v : ℝ} (lo : 351/100≤v) (hi : v≤451/100) : mass v≤181/1000 :=
  outerRun_sound (V:=⟨351/100,451/100⟩) 24 (by native_decide) (by
    constructor <;> push_cast <;> assumption)

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
