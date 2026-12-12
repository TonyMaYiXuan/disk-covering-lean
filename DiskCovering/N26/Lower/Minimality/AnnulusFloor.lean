module

public import DiskCovering.N26.Lower.Minimality.AnnulusFaces

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.AnnulusFloor
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N26.Lower.Minimality.OriginalAreaLedger
open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.N26.Lower.Minimality.EarRows DiskCovering.N26.Lower.Minimality.AnnulusPrice DiskCovering.N26.Lower.Minimality.AnnulusFaces DiskCovering.N26.Lower.Minimality.BoundaryCaps26 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

def base : ℝ := 2*Real.pi*(49/5)-15*(2578/1000)

theorem selected_size (hm : D.m=26) (hb : D.B=15) :
    (selected D A true true).card+2*(11-(originalBlock A.root).card)=20 := by
  have sub := Finset.card_le_card (originalBlock_subset A.root)
  have inside := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at inside
  have e := core_euler D A
  rw [selected_card]
  simp
  omega

private theorem no_cap (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15)
    (none : ∀ f : D.Face, ¬f.val ⊆ unitBoundaryCells D.center) :
    base≤(∑ f∈selected D A true true,scale D f)+((20-(selected D A true true).card:ℕ):ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
  let G := Finset.univ.image (row D)
  have inj : Function.Injective (row D) := fun i j e => local_index D e (none _)
  have ct : G.card=15 := by
    dsimp only [G]
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,hb]
  have book := price_ledger D A hR hm hb G (by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨i,paired D i⟩)
  rw [ct,show 35-15=20 by decide] at book
  dsimp only [G] at book
  rw [Finset.sum_image inj.injOn] at book
  have pr := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => price_row D hR i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    ←Finset.mul_sum,DiskCovering.N26.Lower.Minimality.RawRows.angle_total D.boundary D.normalizedCover (D.rho_lt.trans_le hR).le,
    Finset.sum_sub_distrib] at pr
  have coeff : (D.B:ℝ)*(ordinaryFloor:ℝ)=15*(ordinaryFloor:ℝ) :=
    congrArg (fun n : Nat => (n:ℝ)*(ordinaryFloor:ℝ)) hb
  rw [coeff] at pr
  norm_num only [base,ordinaryFloor,price,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Nat.cast_ofNat] at pr ⊢
  linarith only [pr,book]

private theorem cap (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15) (e : D.Face)
    (all : e.val ⊆ unitBoundaryCells D.center) :
    base+83/100≤(∑ f∈selected D A true true,scale D f)+
      ((20-(selected D A true true).card:ℕ):ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
  let B := D.boundary
  have rho := (D.rho_lt.trans_le hR).le
  obtain ⟨a,shape⟩ := DiskCovering.N26.Lower.Minimality.BoundaryCaps26.shape B D.normalizedCover rho D.within_budget (Or.inr hb) e all
  let b := B.next a
  let P : Finset (Fin D.B) := {a,b}
  let T := Finset.univ \ P
  let G := insert e (T.image (row D))
  have ab : a≠b := fun he => B.neighbor_labels_ne (by change 2≤D.B; omega) a (congrArg B.owner he)
  have pc : P.card=2 := Finset.card_pair ab
  have tc : T.card=13 := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have unique (f : D.Face) (hf : f.val ⊆ unitBoundaryCells D.center) : f=e := by
    have n := fifteen_at_most_one_owner_face B D.normalizedCover rho D.within_budget hb
    exact Finset.card_le_one.mp n f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩) e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,all⟩)
  have skip (i : Fin D.B) (hi : i∈T) : row D i≠e := by
    intro eq
    have out := (Finset.mem_sdiff.mp hi).2
    apply out
    rcases cap_slots D hb shape eq with h|h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
  have inj : Set.InjOn (row D) T := fun i hi j _ eq =>
    local_index D eq (fun hf => skip i hi (unique _ hf))
  have dis : e∉T.image (row D) := by
    intro he
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp he
    exact skip i hi eq
  have gc : G.card=14 := by
    dsimp only [G]
    rw [Finset.card_insert_of_notMem dis,Finset.card_image_of_injOn inj,tc]
  have book := price_ledger D A hR hm hb G (by
    intro f hf
    rcases Finset.mem_insert.mp hf with h|h
    · subst f
      refine ⟨a,?_⟩
      rw [shape]
      exact Finset.insert_subset (Finset.mem_insert_self _ _)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨i,paired D i⟩)
  have qSize := selected_size D A hm hb
  have ct : 35-14-(selected D A true true).card=20-(selected D A true true).card+1 := by omega
  rw [gc,ct,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at book
  dsimp only [G] at book
  rw [Finset.sum_insert dis,Finset.sum_image inj] at book
  have pr := Finset.sum_le_sum (s:=T) (fun i _ => price_row D hR i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,tc,←Finset.mul_sum,Finset.sum_sub_distrib] at pr
  have ea := ear_row B D.normalizedCover rho (Or.inr hb) e a shape (t:=49/5) (by norm_num)
  have angles := Finset.sum_sdiff (f:=θ B) (Finset.subset_univ P)
  have wedges := Finset.sum_sdiff (f:=W B) (Finset.subset_univ P)
  change (∑ i∈T,θ B i)+(∑ i∈P,θ B i)=_ at angles
  change (∑ i∈T,W B i)+(∑ i∈P,W B i)=_ at wedges
  have notMem : a∉({b}:Finset _) := fun h => ab (Finset.mem_singleton.mp h)
  dsimp only [P] at angles wedges
  rw [Finset.sum_insert notMem,Finset.sum_singleton,DiskCovering.N26.Lower.Minimality.RawRows.angle_total B D.normalizedCover rho] at angles
  rw [Finset.sum_insert notMem,Finset.sum_singleton] at wedges
  change 49/5*(θ B a+θ B b)-(49/5-495/100)*(624/1000)≤W B a+W B b-scale D e at ea
  norm_num only [base,ordinaryFloor,price,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Nat.cast_ofNat] at pr ⊢
  dsimp only [B] at angles wedges ea
  linarith only [book,pr,ea,angles,wedges,area_bounds.2]

/-- A price on the original core and its distinct outside SSO triangles.
Each original interior site outside the block costs exactly two triangle
bounds. An all-owner cap is charged once across its two boundary steps. -/
theorem lower (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15) :
    (base-(2*(11-(originalBlock A.root).card):ℕ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A)*workingUpper^2 ≤
      rimArea D A+exteriorArea D A := by
  have bound : base≤(∑ f∈selected D A true true,scale D f)+
      ((20-(selected D A true true).card:ℕ):ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
    by_cases all : ∃ f : D.Face,f.val ⊆ unitBoundaryCells D.center
    · obtain ⟨f,hf⟩ := all
      linarith only [cap D A hR hm hb f hf]
    · exact no_cap D A hR hm hb (by simpa only [not_exists] using all)
  have eq := selected_size D A hm hb
  rw [show 20-(selected D A true true).card=2*(11-(originalBlock A.root).card) by omega] at bound
  simp only [scale,←Finset.sum_div,selected_area,ite_true] at bound
  exact (le_div_iff₀ (sq_pos_of_pos workingUpper_pos)).mp (by linarith only [bound])

theorem lower_with_cap (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15)
    (e : D.Face) (all : e.val⊆unitBoundaryCells D.center) :
    (base+83/100-(2*(11-(originalBlock A.root).card):ℕ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A)*workingUpper^2 ≤
      rimArea D A+exteriorArea D A := by
  have bound := cap D A hR hm hb e all
  have eq := selected_size D A hm hb
  rw [show 20-(selected D A true true).card=2*(11-(originalBlock A.root).card) by omega] at bound
  simp only [scale,←Finset.sum_div,selected_area,ite_true] at bound
  exact (le_div_iff₀ (sq_pos_of_pos workingUpper_pos)).mp (by linarith only [bound])

end
end DiskCovering.N26.Lower.Minimality.AnnulusFloor
