module

public import DiskCovering.N30.Lower.B16.LongCells.TightPins

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.MinimumStress Classification.FaceStressModel
open Classification.MinimumWeights Classification.LocalBalance B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

/-- A zero-angle owner outside a regular gap would spend 220 additional
units on top of that gap's minimum charge of 166, exceeding the circle. -/
theorem collapse_inside (hb : M.diagram.B=16) (S : ReactionSum.Gaps M w)
    (G : IsolatedGap M w) {j : Fin (original M).val.B} (coll : j∈LimitPins.collapsed M) :
    j∈gapArcs M G := by
  let A:=gapArcs M G
  let cost (i : Fin (original M).val.B):=(11/50:ℝ)-assignedArc M i
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have rpos : 0<optimalRadius M.count:=lt_trans (by norm_num : (0:ℝ)<1/5) M.above_fifth
  have up:=B15.PositiveCells.alpha_bound rpos (radius_bound M)
  have non (i : Fin (original M).val.B) : 0≤cost i:=sub_nonneg.mpr (((assigned_budget M).2 i).2.trans up)
  obtain ⟨C,fi,sz⟩:=extract_cell M hb S G
  have price:=price_loss _ _ _ (minimum_price M hb S C)
  simp only [fi,sz] at price
  have mincost : (166:ℝ)≤loss (kind C.band G.inside):=by
    have lower : ∀ j : Fin 5,166≤loss j:=by decide +kernel
    exact_mod_cast lower _
  have inj:=sweep_inj M G.first (G.inside+2) G.room
  have count : A.card=G.inside+2:=(Finset.card_image_of_injOn inj).trans (Finset.card_range _)
  have mass : (∑ i∈A,assignedArc M i)=sweep M G.first (G.inside+2):=Finset.sum_image inj
  have pay : (166:ℝ)≤1000*∑ i∈A,cost i:=by
    simp only [cost,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,count,mass]
    exact mincost.trans price
  by_contra outside
  have spent:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert j A)) (f:=cost)
    (fun i _ _=>non i)
  change j∉A at outside
  rw [Finset.sum_insert outside] at spent
  have full : (∑ i,cost i)=16*(11/50)-Real.pi:=by
    simp only [cost,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      Fintype.card_fin,card,Nat.cast_ofNat,(assigned_budget M).1]
  have fee : cost j=11/50:=by simp [cost,LimitPins.empty_angle M j coll]
  linarith only [spent,fee,full,pay,Real.pi_gt_d2]

private theorem cannot_meet (G : IsolatedGap M w) (j : Fin (original M).val.B)
    (two : 2≤(original M).val.B) (col : j∈LimitPins.collapsed M)
    (load : 0<radialWeight (scaled M) w j ∨ 0<radialWeight (scaled M) w ((original M).val.boundary.next j)) :
    j∉gapArcs M G := by
  intro h
  obtain ⟨a,ha,ea⟩:=Finset.mem_image.mp h
  have apos : 0<a:=by
    by_contra! z
    have az : a=0:=by omega
    rw [az] at ea
    change G.first=j at ea
    have unique:=(Finset.mem_filter.mp G.left).2
    rw [ea] at unique
    exact ((original M).val.boundary.next_ne_self two j) (unique _ (Finset.mem_filter.mp col).2.symm)
  have ub:=Finset.mem_range.mp ha
  change a<G.inside+2 at ub
  rcases load with l|l
  · exact (G.gap a apos ub).not_gt (ea.symm ▸ l)
  · have next : afterPin M G.first (a+1)=(original M).val.boundary.next j:=by rw [after_step,ea]
    by_cases last : a+1=G.inside+2
    · have unique:=(Finset.mem_filter.mp G.right).2
      rw [←last,next] at unique
      exact ((original M).val.boundary.next_ne_self two j) (unique j (Finset.mem_filter.mp col).2).symm
    · exact (G.gap (a+1) (by omega) (by omega)).not_gt (next.symm ▸ l)

theorem no_runs_at_loaded_collapse (hb : M.diagram.B=16) (S : ReactionSum.Gaps M w)
    {i j : Fin (original M).val.B} (load : 0<radialWeight (scaled M) w i)
    (col : j∈LimitPins.collapsed M) (eq : (scaled M).q i=(scaled M).q j) : originalRuns M w=∅ := by
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have one : (LimitPins.collapsed M).card≤1:=by have b:=LimitPins.collapsed_budget M;omega
  have side : i=j ∨ (original M).val.boundary.next j=i:=by
    rcases LimitPins.neighbors_only M hb eq with same|⟨_,ic⟩|⟨succ,_⟩
    · exact Or.inl same
    · exact Or.inl (Finset.card_le_one.mp one i ic j col)
    · exact Or.inr succ
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨G,_,_⟩:=(Finset.mem_filter.mp hd).2
  have loaded : 0<radialWeight (scaled M) w j ∨ 0<radialWeight (scaled M) w ((original M).val.boundary.next j):=by
    rcases side with rfl|e
    · exact Or.inl load
    · exact Or.inr (e.symm ▸ load)
  exact cannot_meet M G j (by omega) col loaded (collapse_inside M hb S G col)

theorem original_cases (hb : M.diagram.B=16) : ∃ w,ReactionSum.Gaps M w ∧ RunBudget M w ∧
    (10≤(tightPins M).card ∨ originalRuns M w=∅ ∧
      ∃ j∈LimitPins.collapsed M,j∈tightPins M ∧ (original M).val.boundary.next j∈tightPins M) := by
  obtain ⟨w,S,P⟩:=original_saturation M hb
  refine ⟨w,S,P.budget,?_⟩
  rcases P.alternatives with ten|⟨j,col,l,r,i,load,eq⟩
  · exact Or.inl ten
  · exact Or.inr ⟨no_runs_at_loaded_collapse M hb S load col eq,j,col,l,r⟩

end
end DiskCovering.N30.Lower.B16.LongCells
