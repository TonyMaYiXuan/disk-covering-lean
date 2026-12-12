module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordGrid

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Bridge.Receiver.BridgeLeaf (turnLimit)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain
open B17.Classification.SeventeenEleven.Ear.Compound Exact.Interval Classification.TenInnerRadial Classification.OriginalArea
open scoped BigOperators Classical

/-- Lower bound on the cosine at a jump, using the true radial difference and 2-rod chord. -/
def cosine (A B : Bounds) :=
  let g:=gap A B
  1-(4-(mulBounds g g).lo)/(2*A.lo*B.lo)
def limit (jump : Bool) (A B : Bounds) : ℚ := if jump then proposeAngle (cosine A B) else B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false A+B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false B

def threshold (jump : Bool) (A B : Bounds) := decide (0<A.lo ∧ 0<B.lo) &&
  (if jump then Exact.Interval.InverseTrigUpper.acosCheck (cosine A B) (limit true A B) else (B17.Classification.SeventeenEleven.Ear.Compound.Price.good false A && B17.Classification.SeventeenEleven.Ear.Compound.Price.good false B))

noncomputable section
theorem limit_sound {jump : Bool} {A B : Bounds} {x y t z : ℝ} (checked : threshold jump A B=true)
    (hx : Contains A x) (hy : Contains B y) (pos : 0≤t) (hi : t≤Real.pi)
    (distance : z=(x-y)^2+2*x*y*(1-Real.cos t)) (chord : z≤4)
    (ordinary : jump=false → t≤B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false x+B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false y) : t≤(limit jump A B:ℝ) := by
  obtain ⟨positive,cut⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨A0,B0⟩:=of_decide_eq_true positive
  cases jump
  · obtain ⟨ga,gb⟩:=Bool.and_eq_true_iff.mp cut
    simpa only [limit,Bool.false_eq_true,ite_false,Rat.cast_add] using
      (ordinary rfl).trans (add_le_add (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound ga A0 hx) (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound gb B0 hy))
  · have a0 : 0<(A.lo:ℝ) := by exact_mod_cast A0
    have b0 : 0<(B.lo:ℝ) := by exact_mod_cast B0
    have diff : Contains (gap A B) (x-y) := subBounds_contains hx hy
    have squared:=(mulBounds_contains diff diff).1
    have prod:=mul_le_mul hx.1 hy.1 b0.le (a0.le.trans hx.1)
    have one:=sub_nonneg.mpr (Real.cos_le_one t)
    have h : (cosine A B:ℝ)≤Real.cos t := by
      have price : 1-Real.cos t≤(4-((mulBounds (gap A B) (gap A B)).lo:ℝ))/(2*(A.lo:ℝ)*(B.lo:ℝ)) := by
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith only [distance,chord,squared,mul_le_mul_of_nonneg_right prod one]
      unfold cosine;push_cast;linarith only [price]
    have key:=Exact.Interval.InverseTrigUpper.acos_sound (by simpa using cut) h
    rwa [Real.arccos_cos pos hi] at key

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
