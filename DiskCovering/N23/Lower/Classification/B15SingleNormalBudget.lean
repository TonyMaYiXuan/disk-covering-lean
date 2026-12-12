module

public import DiskCovering.N23.Lower.Classification.B15UnselectedCapBudget
public import DiskCovering.N23.Lower.Geometry.ZeroPhaseNPPPriceInput

@[expose] public section

/-! Exclude the degree-four, zero-repeat B15 origin star with an
entirely unselected original short cap. The unique normal face has two
actual patch mates. Their paired-arc envelopes are priced together,
while all remaining patch ports retain the old coarse bound. The cap
enters only through the deficit of its unselected physical owners.
No cap count, cap-patch location, no-patch-pair hypothesis, or new face
is assumed. The surviving low-degree counts are exactly (5,3,2).
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem zero_patch_envelope_line {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .J U 0 a/2≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*((gapCap : ℝ)-a) := by
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patch3_checked DiskCovering.N23.Lower.Classification.CapacityBounds.maxArc_le_gapCap ha
  have he' : pricedEnvelope .J U 0 a≤
      2*((DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
        (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*((gapCap : ℝ)-a)) := by
    convert he using 1 <;>
      norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patch3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,
        DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap]; ring
  linarith only [he']

private theorem normal_equal_of_card_one
    (hn : Fintype.card (NormalFace D S)=1) (f g : NormalFace D S) : f=g := by
  have hc : (Finset.univ : Finset (NormalFace D S)).card≤1 := by
    rw [Finset.card_univ,hn]
  exact Finset.card_le_one.mp hc f (Finset.mem_univ f) g (Finset.mem_univ g)

/-- A discount on the complete actual demand. Both N-mate ports are
original patch ports, they are distinct by the mate involution, and
every other patch port remains in the finite sum. The proof starts
with eta=0 envelope_demand, not with the weaker coarse_priced_demand.
-/
theorem unique_normal_npp_demand (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=1) :
    1≤(∑ c : Charge D S,coarseCost D S hz c)-1/200 := by
  have hN : (Finset.univ : Finset (NormalFace D S)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ,hn]
    norm_num
  obtain ⟨fN,_⟩ := hN
  have hm (t : Fin 2) : ¬normal D S (mate D S (fN.val,t)).1 := by
    intro h
    exact mate_face_ne D S (fN.val,t)
      (congrArg Subtype.val (normal_equal_of_card_one D S hn
        ⟨(mate D S (fN.val,t)).1,h⟩ fN))
  let pm (t : Fin 2) : PatchFace D S×Fin 2 :=
    (⟨(mate D S (fN.val,t)).1,hm t⟩,(mate D S (fN.val,t)).2)
  let v (p : PatchFace D S×Fin 2) : ℝ :=
    pricedEnvelope .J U 0 (pairedArc D S hz (p.1.val,p.2))/2
  let c (p : PatchFace D S×Fin 2) : ℝ := coarseCost D S hz (.inr p)
  let nv : ℝ := pricedEnvelope .E U 0 (portArc D S hz (fN.val,0))
  have hpm (t : Fin 2) : ((pm t).1.val,(pm t).2)=mate D S (fN.val,t) := rfl
  have h01 : pm 0≠pm 1 := by
    intro h
    have he := congrArg (fun p : PatchFace D S×Fin 2=>(p.1.val,p.2)) h
    change mate D S (fN.val,0)=mate D S (fN.val,1) at he
    have hi := congrArg Prod.snd ((mate D S).injective he)
    exact (by decide : (0 : Fin 2)≠1) hi
  have hc (p : PatchFace D S×Fin 2) : c p=
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ((gapCap : ℝ)-portArc D S hz (p.1.val,p.2)) := rfl
  have hnc : coarseCost D S hz (.inl fN)=
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ((gapCap : ℝ)-portArc D S hz (fN.val,0)) := by
    rw [normal_portArc D S hz fN.val fN.property 0]
    rfl
  have hv (p : PatchFace D S×Fin 2) : v p≤c p := by
    have he := zero_patch_envelope_line (pairedArc_mem D S hz (p.1.val,p.2))
    have hq : (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ) := by
      norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3]
    have hm' := mul_le_mul_of_nonneg_left
      (show portArc D S hz (p.1.val,p.2)≤pairedArc D S hz (p.1.val,p.2) from
        le_max_left _ _) hq
    dsimp only [v]
    rw [hc]
    linarith only [he,hm']
  have hpair (t : Fin 2) : pairedArc D S hz ((pm t).1.val,(pm t).2)=
      max (portArc D S hz (fN.val,0)) (portArc D S hz ((pm t).1.val,(pm t).2)) := by
    rw [hpm]
    unfold pairedArc
    rw [mate_involutive D S (fN.val,t),normal_portArc_shared D S hz fN.val fN.property t,
      max_comm]
  have hpack : nv+v (pm 0)+v (pm 1)≤
      coarseCost D S hz (.inl fN)+c (pm 0)+c (pm 1)-1/200 := by
    have h := DiskCovering.N23.Lower.Geometry.ZeroPhaseNPPPriceInput.envelope_bound
      (portArc_mem D S hz (fN.val,0))
      (portArc_mem D S hz ((pm 0).1.val,(pm 0).2))
      (portArc_mem D S hz ((pm 1).1.val,(pm 1).2))
    dsimp only [nv,v]
    rw [hpair 0,hpair 1,hnc,hc,hc]
    linarith only [h]
  let Q : Finset (PatchFace D S×Fin 2) := {pm 0,pm 1}
  have hQ : (∑ p∈Q,(v p-c p))=
      (v (pm 0)-c (pm 0))+(v (pm 1)-c (pm 1)) := by
    simp only [Q,Finset.sum_pair h01]
  have hrem := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q)
    (fun p _ _=>show 0≤-(v p-c p) by linarith only [hv p])
  simp only [Finset.sum_neg_distrib] at hrem
  have hrest : (∑ p : PatchFace D S×Fin 2,(v p-c p))≤∑ p∈Q,(v p-c p) := by
    linarith only [hrem]
  rw [hQ] at hrest
  simp only [Finset.sum_sub_distrib] at hrest
  have hNu : (Finset.univ : Finset (NormalFace D S))={fN} := by
    ext f
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact normal_equal_of_card_one D S hn f fN
  have hNsum : (∑ f : NormalFace D S,envelopeValue D S hz 0 f.val)=nv := by
    rw [hNu]
    simp only [Finset.sum_singleton,envelopeValue,ite_eq_left fN.property] ; rfl
  have hPsum : (∑ f : PatchFace D S,envelopeValue D S hz 0 f.val)=
      ∑ p : PatchFace D S×Fin 2,v p := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro f _
    simp only [envelopeValue,ite_eq_right f.property] ; rfl
  have hd := envelope_demand D S hz
    (by norm_num : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
  rw [sum_faces,hNsum,hPsum] at hd
  norm_num only [zero_mul,add_zero] at hd
  have hcost : (∑ q : Charge D S,coarseCost D S hz q)=
      coarseCost D S hz (.inl fN)+(∑ p : PatchFace D S×Fin 2,c p) := by
    rw [Fintype.sum_sum_type,hNu]
    simp only [Finset.sum_singleton] ; rfl
  linarith only [hd,hrest,hpack,hcost]

/-- The local NPP saving is applied before bounding the actual owner
deficit. It is independent of where an omitted cap lies in the star.
-/
theorem unique_normal_npp_budget_of_deficit (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=1) {b : ℝ}
    (hb : (∑ c : Charge D S,ownerDeficit D (chargeOwner D S hz c))≤b) :
    1≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*b-1/200 := by
  have hd := unique_normal_npp_demand D S hz hn
  have hq := mul_le_mul_of_nonneg_left hb
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3] :
      (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ))
  simp only [coarseCost,Finset.sum_add_distrib,←Finset.mul_sum] at hd
  have hconst : (∑ c : Charge D S,(match c with
      | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)))=
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hn,
      Nat.cast_one,one_mul]
    ring
  change 1≤(∑ c : Charge D S,match c with
    | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
    | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))+
    (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
      (∑ c : Charge D S,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)))-1/200 at hd
  rw [hconst] at hd
  dsimp only [ownerDeficit] at hq
  linarith only [hd,hq]

/-- Entire (n,p)=(1,3) zero-repeat B15 subdomain with a wholly
unselected original short cap. Any number of other outer caps is allowed.
-/
theorem b15_one_normal_three_patch_unselected_short_cap_impossible
    (hB : D.B=15) (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=1)
    (hp : Fintype.card (PatchFace D S)=3)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hdis : Disjoint (selectedUsedOwners D S hz) (window a)) : False := by
  have h := unique_normal_npp_budget_of_deficit D S hz hn
    (b15_unselected_short_cap_deficit D S hB hz hr ha hdis)
  rw [hp] at h
  norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap] at h

theorem b15_degree_four_unselected_short_cap_zero_repeat_impossible
    (hB : D.B=15) (hz : ShellNeighbors D S) (hd : D.rootDegree=4)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hdis : Disjoint (selectedUsedOwners D S hz) (window a)) : False := by
  rcases b15_unselected_short_cap_low_degree_residual D S hB hz (by omega) hr ha hdis
    with ⟨_,hn,hp⟩|⟨hfive,_,_⟩
  · exact b15_one_normal_three_patch_unselected_short_cap_impossible D S hB hz hn hp hr ha hdis
  · omega

/-- Only (m,n,p)=(5,3,2) survives among origin degrees at most six
under these precise zero-repeat and wholly unselected short-cap hypotheses.
-/
theorem b15_unselected_short_cap_low_degree_five_residual
    (hB : D.B=15) (hz : ShellNeighbors D S) (hd : D.rootDegree≤6)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts)
    (hdis : Disjoint (selectedUsedOwners D S hz) (window a)) :
    D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=3 ∧ Fintype.card (PatchFace D S)=2 := by
  rcases b15_unselected_short_cap_low_degree_residual D S hB hz hd hr ha hdis
    with ⟨_,hn,hp⟩|h
  · exact (b15_one_normal_three_patch_unselected_short_cap_impossible D S hB hz hn hp hr ha hdis).elim
  · exact h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
