module

public import DiskCovering.N30.Lower.B15.PositiveCells.EndAngles

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance DiskCovering.N30.Lower.B15.Endpoint
open scoped BigOperators Classical
noncomputable section

/-- The price and its complementary full-circle budget concern one fixed set
of original owner arcs. The right-going responsibility at the first positive
switch and the left-going one at the last are the two retained end charges. -/
theorem paid_ends_of_unique {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i j : Fin (original M).val.B) (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w j)
    (A : Finset (Fin (original M).val.B)) (hl : i∈A) (hr : previous M j∈A)
    (hne : i≠previous M j) (two : 2≤(original M).val.B)
    (fi : ∀ v,(scaled M).q v=(scaled M).q i → v=i) (fj : ∀ v,(scaled M).q v=(scaled M).q j → v=j) :
    let s:=scaled M
    let θ:=∑ k∈A,assignedArc M k
    let α:=Real.arcsin (optimalRadius M.count)
    ∃ u v, 0<u ∧ u<Real.pi/2 ∧ 0<v ∧ v<Real.pi/2 ∧
      endFrame s.Q 1 (s.q i) (s.c (site (.inr (i,true))))=(s.Q-Real.cos u,Real.sin u) ∧
      endFrame s.Q (-1) (s.q j) (s.c (site (.inr (j,false))))=(s.Q-Real.cos v,Real.sin v) ∧
      θ≤2*beta s.Q ((u+v)/2) + (A.card-2:ℕ)*α ∧
      Real.pi≤θ+((original M).val.B-A.card:ℕ)*α := by
  let s:=scaled M
  let α:=Real.arcsin (optimalRadius M.count)
  let P : Finset (Fin (original M).val.B) := {i,previous M j}
  have Psub : P⊆A := by
    intro k hk
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption
  have hup (B : Finset (Fin (original M).val.B)) : (∑ k∈B,assignedArc M k)≤B.card*α := by
    have h:=Finset.sum_le_sum (s:=B) (fun k _ => ((assigned_budget M).2 k).2)
    simpa only [Finset.sum_const,nsmul_eq_mul] using h
  obtain ⟨_,u,_,_,hu,hu',_,eu,_,pu⟩:=end_angles_of_unique M H i hi two fi
  obtain ⟨v,_,hv,hv',_,_,ev,_,pv,_⟩:=end_angles_of_unique M H j hj two fj
  have hQ : 2<s.Q := by
    have hMin : optimalRadius M.count≤(original M).val.rho :=
      csInf_le (feasible_bddBelow _) ⟨_,Classification.LimitDiagram.sites_cover (original M)⟩
    have hp : 0<optimalRadius M.count := by linarith [M.above_fifth]
    change 2<(optimalRadius M.count)⁻¹
    have hhalf := (original M).val.rho_half
    apply (lt_inv_comm₀ (by norm_num) hp).mpr
    norm_num
    linarith
  have hm:=endpoints_share_mean hQ ⟨hu.le,hu'.le⟩ ⟨hv.le,hv'.le⟩
  have hcard : P.card=2 := by simp [P,hne]
  have hcut:=Finset.sum_sdiff (s₁:=P) (s₂:=A) (f:=assignedArc M) Psub
  have hP : (∑ k∈P,assignedArc M k)=assignedArc M i+assignedArc M (previous M j) := by simp [P,hne]
  have hothers:=hup (A\P)
  rw [Finset.card_sdiff_of_subset Psub,hcard] at hothers
  have hcomp:=hup (Finset.univ\A)
  have hfull:=Finset.sum_sdiff (s₁:=A) (s₂:=Finset.univ) (f:=assignedArc M) (Finset.subset_univ A)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin] at hcomp
  rw [(assigned_budget M).1] at hfull
  exact ⟨u,v,hu,hu',hv,hv',eu,ev,by linarith only [hcut,hP,hothers,pu,pv,hm],
    by linarith only [hcomp,hfull]⟩

theorem paid_actual_ends {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i j : Fin (original M).val.B) (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w j)
    (A : Finset (Fin (original M).val.B)) (hl : i∈A) (hr : previous M j∈A)
    (hne : i≠previous M j) :
    let s:=scaled M
    let θ:=∑ k∈A,assignedArc M k
    let α:=Real.arcsin (optimalRadius M.count)
    ∃ u v, 0<u ∧ u<Real.pi/2 ∧ 0<v ∧ v<Real.pi/2 ∧
      endFrame s.Q 1 (s.q i) (s.c (site (.inr (i,true))))=(s.Q-Real.cos u,Real.sin u) ∧
      endFrame s.Q (-1) (s.q j) (s.c (site (.inr (j,false))))=(s.Q-Real.cos v,Real.sin v) ∧
      θ≤2*beta s.Q ((u+v)/2) + (A.card-2:ℕ)*α ∧
      Real.pi≤θ+(15-A.card:ℕ)*α := by
  have card : (original M).val.B=15:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  simpa only [card] using paid_ends_of_unique M H i j hi hj A hl hr hne (by omega)
    (fun _ eq=>positive_switch_injective M hB eq) (fun _ eq=>positive_switch_injective M hB eq)

end
end DiskCovering.N30.Lower.B15.PositiveCells
