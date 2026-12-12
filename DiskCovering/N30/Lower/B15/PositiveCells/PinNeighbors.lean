module

public import DiskCovering.N30.Lower.B15.PositiveCells.GapWindow

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (sqNorm sqNorm_scale vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

include H in
theorem loaded_tip_not_site (l : Leg (original M).val) (hl : 0<w l) (v : Fin (original M).val.m) :
    tip (scaled M) l≠(scaled M).c v := by
  intro h
  have near:=tip_nearest M l v
  dsimp only at near
  rw [unit_of_positive H l hl,h] at near
  norm_num [sqDist] at near

theorem pin_not_site (i : Fin (original M).val.B) (v : Fin (original M).val.m) :
    (scaled M).q i≠(scaled M).c v := by
  have hQ : 0<(scaled M).Q:=zero_lt_one.trans (admissible M).1
  have hw : sqNorm ((scaled M).c v)<(scaled M).Q^2 := by
    have hQ' : 0<Q M := hQ
    change sqNorm (vsmul (Q M) _) < (Q M)^2
    rw [sqNorm_scale]
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      (Classification.LimitDiagram.minimum_wall M (Fin.cast (original M).property v)).2 (sq_pos_of_pos hQ')
  intro h
  rw [←h,(admissible M).2.1 i] at hw
  exact lt_irrefl _ hw

theorem loaded_symm {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {s : State D} {v : Leg D → ℝ} {x y : Point} (h : LoadedStep s v x y) :
    LoadedStep s v y x := by
  obtain ⟨l,hl,hxy|hyx⟩:=h
  · exact ⟨l,hl,Or.inr hxy⟩
  · exact ⟨l,hl,Or.inl hyx⟩

include H in
/-- All positive geometric neighbours of a switch are its original two
responsible sites. An independently tagged face at that very position would
have zero weight at every vertex. -/
theorem pin_neighbours (i : Fin (original M).val.B)
    (unique : ∀ j,(scaled M).q j=(scaled M).q i → j=i) (x : Point)
    (h : LoadedStep (scaled M) w ((scaled M).q i) x) :
    let s:=scaled M
    x=s.c (site (.inr (i,false))) ∨ x=s.c (site (.inr (i,true))) := by
  obtain ⟨l,hl,a|a⟩:=h
  · exact False.elim (pin_not_site M i (site l) a.1)
  · rcases l with ⟨f,u⟩|⟨j,k⟩
    · have hz:=no_load_at_switch M H f i a.2.symm u
      exact False.elim (hl.ne' hz)
    · have hij:=(unique j a.2.symm).symm
      subst j
      cases k with
      | false => exact Or.inl a.1
      | true => exact Or.inr a.1

include hB H in
theorem gap_count (i : Fin (original M).val.B) (t : ℕ) (ht : t≤15)
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) : t≤7 := by
  let A:=sweptArcs M i t
  have hb : (original M).val.B=15 := by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  have hi:=sweep_inj M i t (by rw [hb]; exact ht)
  have card : A.card=t := (Finset.card_image_of_injOn hi).trans (Finset.card_range _)
  have hs : (∑ k∈A,assignedArc M k)=sweep M i t := Finset.sum_image hi
  have hMin : optimalRadius M.count≤(original M).val.rho :=
    csInf_le (feasible_bddBelow _) ⟨_,Classification.LimitDiagram.sites_cover (original M)⟩
  have hα:=alpha_bound (by linarith [M.above_fifth] : 0<optimalRadius M.count)
    (hMin.trans_lt ((original M).val.rho_lt.trans radius_lt_upperRadius))
  have cap:=Finset.sum_le_sum (s:=Finset.univ\A)
    (fun k _ => (((assigned_budget M).2 k).2.trans hα))
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ,Fintype.card_fin,hb,card,Nat.cast_sub ht,Nat.cast_ofNat] at cap
  have mass:=Finset.sum_sdiff (s₁:=A) (s₂:=Finset.univ) (f:=assignedArc M) (Finset.subset_univ A)
  rw [hs,(assigned_budget M).1] at mass
  by_contra! hn
  have tc : (8:ℝ)≤t := by exact_mod_cast hn
  linarith only [mass,cap,short_positive_gap M hB H i t ht empty,tc,Real.pi_gt_d2]

theorem distinct_gap_neighbours (i : Fin (original M).val.B) (t : ℕ) (hlo : 2≤t) (hi : t+1<(original M).val.B) :
    let s:=scaled M
    let j:=afterPin M i t
    ∀ a b : Bool, s.c (site (.inr (i,a)))≠s.c (site (.inr (j,b))) := by
  let D:=(original M).val
  have inj:=sweep_inj M i (original M).val.B le_rfl
  have ne (a b : ℕ) (ha : a≤1) (hb' : b≤1) : afterPin M i a≠afterPin M i (t+b) := by
    intro h
    have he:=inj (x₁:=a) (Finset.mem_range.mpr (by omega))
      (x₂:=t+b) (Finset.mem_range.mpr (by omega)) h
    omega
  dsimp only
  intro a b he
  have h0 : afterPin M i 0=i := rfl
  have h1 : afterPin M i 1=D.boundary.next i := after_step M i 0
  have hn : afterPin M i (t+1)=D.boundary.next (afterPin M i t) := after_step M i t
  cases a <;> cases b
  · apply ne 0 0 (by decide) (by decide)
    rw [h0,Nat.add_zero]
    exact D.boundary.owner_injective ((distinct_sites M) he)
  · apply ne 0 1 (by decide) (by decide)
    rw [h0,hn]
    exact D.boundary.owner_injective ((distinct_sites M) he)
  · apply ne 1 0 (by decide) (by decide)
    rw [h1,Nat.add_zero]
    exact D.boundary.owner_injective ((distinct_sites M) he)
  · apply ne 1 1 (by decide) (by decide)
    rw [h1,hn]
    exact D.boundary.owner_injective ((distinct_sites M) he)

include H in
theorem no_two_step_of_unique (i : Fin (original M).val.B) (t : ℕ) (hlo : 2≤t) (hi : t+1<(original M).val.B)
    (uq : ∀ j,(scaled M).q j=(scaled M).q i → j=i)
    (vr : ∀ j,(scaled M).q j=(scaled M).q (afterPin M i t) → j=afterPin M i t)
    (x : Point) (h1 : LoadedStep (scaled M) w ((scaled M).q i) x)
    (h2 : LoadedStep (scaled M) w x ((scaled M).q (afterPin M i t))) : False := by
  have ne:=distinct_gap_neighbours M i t hlo hi
  rcases pin_neighbours M H i uq x h1 with a|a <;>
    rcases pin_neighbours M H _ vr x (loaded_symm h2) with b|b
  · exact ne false false (a.symm.trans b)
  · exact ne false true (a.symm.trans b)
  · exact ne true false (a.symm.trans b)
  · exact ne true true (a.symm.trans b)

include hB H in
theorem no_two_step_gap (i : Fin (original M).val.B) (t : ℕ) (hlo : 2≤t) (hi : t≤7)
    (x : Point) (h1 : LoadedStep (scaled M) w ((scaled M).q i) x)
    (h2 : LoadedStep (scaled M) w x ((scaled M).q (afterPin M i t))) : False := by
  have card : (original M).val.B=15:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  exact no_two_step_of_unique M H i t hlo (by omega) (fun _ eq=>positive_switch_injective M hB eq)
    (fun _ eq=>positive_switch_injective M hB eq) x h1 h2

end
end DiskCovering.N30.Lower.B15.PositiveCells
