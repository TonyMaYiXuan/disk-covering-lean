module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! A closed-interval maximum is either an endpoint or an interior
stationary point. The fixed positive-basis cover and value certificates
then give an upper bound on the entire interval, including roots added
by the necessary squarings. No Descartes rule or single-peak oracle is
used by this transport lemma. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMaximum

open DiskCovering.Exact.Interval DiskCovering.N23.Lower.Exact.PositiveBasisRootCover DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound
noncomputable section

theorem rootInput_of_covered {lo hi : ℚ} {segments : List Segment} {x : ℝ}
    (hx : Covered segments x) :
    ∃ input ∈ rootInputs lo hi segments, Contains input x := by
  obtain ⟨s,hs,hr,hx⟩ := hx
  refine ⟨⟨s.lo,s.hi⟩,?_,hx⟩
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,hr⟩,rfl⟩

theorem expression_global_upper
    {p : Poly} {expected : Expression} {lo hi upper : ℚ}
    {segments : List Segment} {cs : List Certificate}
    (hcover : checkFrom p hi lo segments = true)
    (hne : segments ≠ [])
    (hvalues : checkList expected upper (rootInputs lo hi segments) cs = true)
    (hcontinuous : ContinuousOn (evaluate expected) (Set.Icc (lo : ℝ) hi))
    (hstationary : ∀ t ∈ Set.Ioo (lo : ℝ) hi,
      IsLocalMax (evaluate expected) t → eval p t = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) hi) :
    evaluate expected x ≤ (upper : ℝ) := by
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hcontinuous
  have hbound : evaluate expected z ≤ (upper : ℝ) := by
    by_cases hlo : z = (lo : ℝ)
    · apply checkList_sound hvalues
        (input := ⟨lo,lo⟩) (by simp only [rootInputs,List.mem_cons,true_or])
      exact ⟨by rw [hlo],by rw [hlo]⟩
    by_cases hhi : z = (hi : ℝ)
    · apply checkList_sound hvalues
        (input := ⟨hi,hi⟩) (by simp only [rootInputs,List.mem_cons,true_or,or_true])
      exact ⟨by rw [hhi],by rw [hhi]⟩
    have hinterior : z ∈ Set.Ioo (lo : ℝ) hi :=
      ⟨lt_of_le_of_ne hz.1 (Ne.symm hlo),lt_of_le_of_ne hz.2 hhi⟩
    have hlocal : IsLocalMax (evaluate expected) z :=
      hmax.isLocalMax (Icc_mem_nhds hinterior.1 hinterior.2)
    have hroot := hstationary z hinterior hlocal
    obtain ⟨input,hin,hcontains⟩ := rootInput_of_covered (lo := lo) (hi := hi)
      (root_covered hcover hz hroot hne)
    exact checkList_sound hvalues hin hcontains
  exact ((isMaxOn_iff.mp hmax) x hx).trans hbound

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMaximum
