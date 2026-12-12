module

public import DiskCovering.N23.Lower.Classification.B15UnselectedCapFiveArcs
public import DiskCovering.N23.Lower.Classification.B15UnselectedCapBudget
public import DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceInput

@[expose] public section

/-! Exclude the complete zero-repeat single-cap star with three normal
faces and two patch faces when both extreme owners of its actual
five-arc cap window support normal faces. Both original ports of every
patch remain in the face demand. The new five-arc inequality is priced
jointly with the two normal capacities, never subtracted as omitted
selected owners. No claim is made that every root neighbor has two
normal incident charges.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace OriginEarStar
variable (S : OriginStar D)

/-- Replace exactly two actual normal-face terms in the coarse demand.
The patch inequality is still summed with both of its physical ports. -/
theorem two_normal_replacement_demand (hz : ShellNeighbors D S)
    (l r : NormalFace D S) (hne : l≠r) {b₀ b₁ : ℝ}
    (h₀ : edgeView D S l.val≤b₀) (h₁ : edgeView D S r.val≤b₁) :
    1≤b₀+b₁+(∑ c : Charge D S,coarseCost D S hz c)-
      coarseCost D S hz (.inl l)-coarseCost D S hz (.inl r) := by
  have hn (f : NormalFace D S) :
      edgeView D S f.val≤coarseCost D S hz (.inl f)+
        (if f=l then b₀-coarseCost D S hz (.inl l) else 0)+
        (if f=r then b₁-coarseCost D S hz (.inl r) else 0) := by
    by_cases hl : f=l
    · subst f
      simp only [ite_true,ite_eq_right hne]
      linarith only [h₀]
    · by_cases hr : f=r
      · subst f
        simp only [ite_eq_right hne.symm,ite_true]
        linarith only [h₁]
      · simp only [ite_eq_right hl,ite_eq_right hr,add_zero]
        exact (normal_capacity D S f).trans
          (DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal3_bound (D.physical_arc _) (edgePhase_mem D S f.val))
  have hp (f : PatchFace D S) : edgeView D S f.val≤
      ∑ j : Fin 2,coarseCost D S hz (.inr (f,j)) := by
    have h := patch_capacity D S hz f
    have h₀ := DiskCovering.N23.Lower.Geometry.EarSevenPrice.patch3_bound
      (D.physical_arc (D.supportOwner (portEdge D S hz f.val 0))) (edgePhase_mem D S f.val)
    have h₁ := DiskCovering.N23.Lower.Geometry.EarSevenPrice.patch3_bound
      (D.physical_arc (D.supportOwner (portEdge D S hz f.val 1))) (edgePhase_mem D S f.val)
    simp only [Fin.sum_univ_two,coarseCost,chargeOwner,chargeEdge]
    linarith only [h,h₀,h₁]
  have hN := Finset.sum_le_sum (fun f (_ : f∈(Finset.univ : Finset (NormalFace D S)))=>hn f)
  have hP := Finset.sum_le_sum (fun f (_ : f∈(Finset.univ : Finset (PatchFace D S)))=>hp f)
  simp only [Finset.sum_add_distrib] at hN
  have he₀ : (∑ f : NormalFace D S,if f=l then b₀-coarseCost D S hz (.inl l) else 0)=
      b₀-coarseCost D S hz (.inl l) := by simp
  have he₁ : (∑ f : NormalFace D S,if f=r then b₁-coarseCost D S hz (.inl r) else 0)=
      b₁-coarseCost D S hz (.inl r) := by simp
  rw [he₀,he₁] at hN
  have hd := edgeView_demand D S hz
  rw [sum_faces] at hd
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  linarith only [hd,hN,hP]

private theorem coarseCost_sum_exact (hz : ShellNeighbors D S) :
    (∑ c : Charge D S,coarseCost D S hz c)=
      (Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c)) := by
  simp only [coarseCost,Finset.sum_add_distrib,←Finset.mul_sum]
  have hconst : (∑ c : Charge D S,(match c with
      | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)))=
      (Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  change (∑ c : Charge D S,match c with
    | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
    | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))+
    (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
      (∑ c : Charge D S,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)))=_
  rw [hconst]
  rfl

end OriginEarStar

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- This is a genuine exclusion of the two-normal-end subfamily of the
degree-five residue. The two normal faces and their original supporting
owner identities are explicit physical hypotheses. -/
theorem unselected_cap_two_normal_ends_impossible (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (l r : NormalFace D S)
    (hl : chargeOwner D S hz (.inl l)=P.index 14)
    (hright : chargeOwner D S hz (.inl r)=P.index 3) : False := by
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hcard := charge_card D S
  rw [hn,hp] at hcard
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := by omega
  have hne : l≠r := by
    intro h
    have hi : P.index 14=P.index 3 := hl.symm.trans
      ((congrArg (fun f : NormalFace D S=>chargeOwner D S hz (.inl f)) h).trans hright)
    exact P.index_injective.ne (by decide : (14 : Fin 15)≠3) hi
  have h₀ := normal_capacity D S l
  change edgeView D S l.val≤E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl l)))
    (edgePhase D S l.val) at h₀
  rw [hl] at h₀
  have h₁ := normal_capacity D S r
  change edgeView D S r.val≤E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl r)))
    (edgePhase D S r.val) at h₁
  rw [hright] at h₁
  have hd := two_normal_replacement_demand D S hz l r hne h₀ h₁
  rw [coarseCost_sum_exact D S hz,hn,hp] at hd
  have hdef := selected_deficit_disjoint_zero_repeat D S hz hr P.capOwners hdis
  simp only [P.boundary,P.capOwners_card] at hdef
  have hq : (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3]
  have hdefq := mul_le_mul_of_nonneg_left hdef hq
  have hγ0 : 0≤∑ j∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j :=
    Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le)
  have hfive := P.unselected_full_charge_five_arc_bound S hz hfull hdis
  have hj := DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceInput.joint_bound
    (D.physical_arc (P.index 14)) (D.physical_arc (P.index 3))
    (edgePhase_mem D S l.val) (edgePhase_mem D S r.val)
    hγ0 P.capOwners_arc.le (by linarith only [hfive])
  simp only [coarseCost,hl,hright] at hd
  norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap] at hd hdefq
  norm_num at hj
  linarith only [hd,hdefq,hj]

/-- Consequently at least one of the two original extreme owners must
be a port of an actual patch face. This necessary condition does not
classify that shallow site solely by its root-neighbor status. -/
theorem unselected_cap_at_least_one_patch_end (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    ∃ f : PatchFace D S,∃ j : Fin 2,
      chargeOwner D S hz (.inr (f,j))=P.index 14 ∨
      chargeOwner D S hz (.inr (f,j))=P.index 3 := by
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hcard := charge_card D S
  rw [hn,hp] at hcard
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := by omega
  obtain ⟨hW,hZ⟩ := P.unselected_full_charge_outer_ends_selected S hz hfull hdis
  obtain ⟨cW,_,hcW⟩ := Finset.mem_image.mp hW
  obtain ⟨cZ,_,hcZ⟩ := Finset.mem_image.mp hZ
  cases cW with
  | inr p => exact ⟨p.1,p.2,Or.inl hcW⟩
  | inl l =>
    cases cZ with
    | inr p => exact ⟨p.1,p.2,Or.inr hcZ⟩
    | inl r =>
      exact (P.unselected_cap_two_normal_ends_impossible S hz hn hp hr hdis l r hcW hcZ).elim

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
