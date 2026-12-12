module

public import DiskCovering.N30.Lower.B15.PositiveCells.StrictSurround

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot sqNorm)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

theorem sweep_mono (i : Fin (original M).val.B) : Monotone (sweep M i) := by
  intro x y h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun k _ _ => ((assigned_budget M).2 _).1)

theorem sweep_period (i : Fin (original M).val.B) : sweep M i (original M).val.B=Real.pi := by
  let D:=(original M).val
  have inj:=sweep_inj M i D.B le_rfl
  have hc : (sweptArcs M i D.B).card=D.B:=(Finset.card_image_of_injOn inj).trans (Finset.card_range _)
  have all : sweptArcs M i D.B=Finset.univ:=Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_univ,Fintype.card_fin,hc])
  have sum : (∑ j∈sweptArcs M i D.B,assignedArc M j)=sweep M i D.B:=Finset.sum_image inj
  rw [all,(assigned_budget M).1] at sum
  exact sum.symm

theorem sweep_full (hB : M.diagram.B=15) (i : Fin (original M).val.B) : sweep M i 15=Real.pi := by
  have hb : (original M).val.B=15:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  simpa only [hb] using sweep_period M i

/-- Any open interval of original switches containing no positive pin has
strictly less than a half-circle of angular sweep, including when the two
ends themselves are loaded and when the interval crosses index zero. -/
theorem gap_of_surround {w : Leg (original M).val → ℝ}
    (surround : ∀ n : Point,n≠(0,0) → ∃ j,0<radialWeight (scaled M) w j ∧ dot n ((scaled M).q j)<0)
    (i : Fin (original M).val.B) (k : ℕ) (hk : k≤(original M).val.B)
    (empty : ∀ t : ℕ, 0<t → t<k → radialWeight (scaled M) w (afterPin M i t)≤0) :
    sweep M i k<Real.pi/2 := by
  let s:=scaled M
  let θ:=sweep M i k
  let p:=s.q i
  let n : Point:=(-Real.cos θ*p.1+Real.sin θ*p.2,-Real.cos θ*p.2-Real.sin θ*p.1)
  have hp : sqNorm p=s.Q^2 := (admissible M).2.1 _
  have hnorm : sqNorm n=sqNorm p := by
    dsimp [n,sqNorm]
    linear_combination (p.1^2+p.2^2)*(Real.sin_sq_add_cos_sq θ)
  have hn : n≠(0,0) := by
    intro hz
    rw [hz,hp] at hnorm
    have hQ : 0<s.Q:=zero_lt_one.trans (admissible M).1
    norm_num [sqNorm] at hnorm
    nlinarith only [hnorm,sq_pos_of_pos hQ]
  by_contra! half
  have hθ : Real.pi/2≤θ:=half
  have hπ : θ≤Real.pi := (sweep_mono M i hk).trans_eq (sweep_period M i)
  obtain ⟨j,hj,neg⟩:=surround n hn
  obtain ⟨t,ht⟩:= (rotateAt_bijective i).2 j
  change afterPin M i t.val = j at ht
  let a:=sweep M i t.val
  have top : a≤Real.pi := (sweep_mono M i t.isLt.le).trans_eq (sweep_period M i)
  have co : Real.cos (2*a-θ)≤0 := by
    by_cases zero : t.val=0
    · have ha : a=0 := by simp [a,zero,sweep]
      rw [ha, mul_zero,zero_sub,Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [Real.pi_pos])
    · have late : k≤t.val := by
        by_contra! early
        have hbad:=empty t.val (by omega) early
        rw [ht] at hbad
        exact (not_lt_of_ge hbad) hj
      have alo : θ≤a:=sweep_mono M i late
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hframe:=sweep_frame_any M i t.val
  rw [ht] at hframe
  have id : dot n (s.q j) = -(s.Q^2*Real.cos (2*a-θ)) := by
    have h : dot n (s.q j)= -Real.cos θ*dot p (s.q j)-Real.sin θ*cross p (s.q j) := by
      dsimp [n,dot,cross]; ring
    rw [h,hframe.1,hframe.2,Real.cos_sub]
    ring
  have hv:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s.Q) co
  linarith only [hv,id,neg]

theorem short_positive_gap (hB : M.diagram.B=15) {w : Leg (original M).val → ℝ}
    (H : Balanced (scaled M) w) (i : Fin (original M).val.B) (k : ℕ) (hk : k≤15)
    (empty : ∀ t : ℕ, 0<t → t<k → radialWeight (scaled M) w (afterPin M i t)≤0) :
    sweep M i k<Real.pi/2 := by
  have hb : (original M).val.B=15:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  exact gap_of_surround M (no_closed_semicircle M hB H) i k (by omega) empty

end
end DiskCovering.N30.Lower.B15.PositiveCells
