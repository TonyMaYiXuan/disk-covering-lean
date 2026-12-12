module

public import DiskCovering.N26.Lower.Minimality.CapBack
meta import DiskCovering.N26.Lower.Minimality.CapBack

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.CapLedger
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N26.Lower.Minimality.OriginalAreaLedger
open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.N26.Lower.Minimality.EarRows DiskCovering.N26.Lower.Minimality.AnnulusFaces DiskCovering.N26.Lower.Minimality.BoundaryCaps26 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

private theorem no_pair : ∀ i a : Fin 15, (a=i ∨ a=finRotate 15 i) →
    ¬(finRotate 15 (finRotate 15 a)=i ∨ finRotate 15 (finRotate 15 a)=finRotate 15 i) := by native_decide

private theorem back_not_row (hb : D.B=15) {g : D.Face} {a : Fin D.B}
    (first : D.boundary.owner a∈g.val) (last : D.boundary.owner (D.boundary.next (D.boundary.next a))∈g.val)
    (notAll : ¬g.val⊆unitBoundaryCells D.center) (i : Fin D.B) : row D i≠g := by
  intro eq
  let C := D.boundary
  have pair := row_owners D i (eq.symm ▸ notAll)
  rw [eq] at pair
  have contain (j : Fin D.B) (mem : C.owner j∈g.val) : j=i ∨ j=finRotate D.B i := by
    have hin := Finset.mem_inter.mpr ⟨mem,C.owner_boundary j⟩
    rw [←pair] at hin
    simpa only [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,C,Finset.mem_insert,Finset.mem_singleton,
      D.boundary.owner_injective.eq_iff,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] using hin
  have H {n : ℕ} (hn : n=15) (i a : Fin n) : (a=i ∨ a=finRotate n i) →
      ¬(finRotate n (finRotate n a)=i ∨ finRotate n (finRotate n a)=finRotate n i) := by
    subst n
    exact no_pair _ _
  apply H hb i a (contain _ first)
  simpa only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] using contain _ last

/-- Thirteen ordinary outside faces, one ear, and the original face on
the opposite side of its chord. The core and rim use none of these 15 faces. -/
theorem normalized (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15) (e : D.Face)
    (all : e.val ⊆ unitBoundaryCells D.center) :
    24*Real.pi-13*(3517/1000)-548/100≤(∑ f∈selected D A true true,scale D f)+
      ((20-(selected D A true true).card:ℕ):ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
  let B := D.boundary
  have rho := (D.rho_lt.trans_le hR).le
  obtain ⟨a,shape⟩ := DiskCovering.N26.Lower.Minimality.BoundaryCaps26.shape B D.normalizedCover rho D.within_budget (Or.inr hb) e all
  obtain ⟨g,eg,dart⟩ := DiskCovering.N26.Lower.Minimality.CapBack.companion D hb e a shape
  obtain ⟨_,_,af,cf,ac,_,_,_⟩ := directed_edge_owners D.normalizedCover g dart
  let b := B.next a
  let P : Finset (Fin D.B) := {a,b}
  let T := Finset.univ \ P
  let G := insert g (insert e (T.image (row D)))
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
    exact out (by rcases cap_slots D hb shape eq with h|h <;> simp [P,b,B,h])
  have inj : Set.InjOn (row D) T := fun i hi j _ eq => local_index D eq (fun hf => skip i hi (unique _ hf))
  have de : e∉T.image (row D) := by
    intro he
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp he
    exact skip i hi eq
  have dg : g∉insert e (T.image (row D)) := by
    intro he
    rcases Finset.mem_insert.mp he with eq|hin
    · exact eg eq.symm
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hin
      exact back_not_row D hb af cf (fun hg => eg (unique _ hg).symm) i eq
  have gc : G.card=15 := by
    dsimp only [G]
    rw [Finset.card_insert_of_notMem dg,Finset.card_insert_of_notMem de,Finset.card_image_of_injOn inj,tc]
  have sep : Disjoint (insert e (T.image (row D))) (selected D A true true) := separate D A (by
    intro f hf
    rcases Finset.mem_insert.mp hf with h|h
    · subst f
      exact ⟨a,by rw [shape]; simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,B]⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨i,paired D i⟩)
  have book := price_ledger_of_disjoint D A hR hm hb G (by
    apply Finset.disjoint_left.mpr
    intro f hf hx
    rcases Finset.mem_insert.mp hf with eq|reg
    · subst f
      exact two_outside D A ac af cf hx
    · exact (Finset.disjoint_left.mp sep reg) hx)
  rw [gc,show 35-15=20 by decide] at book
  dsimp only [G] at book
  rw [Finset.sum_insert dg,Finset.sum_insert de,Finset.sum_image inj] at book
  have pr := Finset.sum_le_sum (s:=T) (fun i _ => DiskCovering.N26.Lower.Minimality.AnnulusTwelve.price_row D hR i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,tc,←Finset.mul_sum,Finset.sum_sub_distrib] at pr
  have ea := DiskCovering.N26.Lower.Minimality.CapBack.paid D hb hR e g a shape dart
  have angles := Finset.sum_sdiff (f:=θ B) (Finset.subset_univ P)
  have wedges := Finset.sum_sdiff (f:=W B) (Finset.subset_univ P)
  change (∑ i∈T,θ B i)+(∑ i∈P,θ B i)=_ at angles
  change (∑ i∈T,W B i)+(∑ i∈P,W B i)=_ at wedges
  have splitPair (f : Fin D.B → ℝ) : (∑ i∈P,f i)=f a+f b := by
    change (∑ i∈insert a ({b} : Finset (Fin D.B)),f i)=_
    have fresh : a∉({b} : Finset (Fin D.B)) := by simpa only [Finset.mem_singleton] using ab
    rw [Finset.sum_insert fresh,Finset.sum_singleton]
  rw [splitPair,DiskCovering.N26.Lower.Minimality.RawRows.angle_total B D.normalizedCover rho] at angles
  rw [splitPair] at wedges
  change 12*(θ B a+θ B b)-548/100≤W B a+W B b-scale D e-scale D g at ea
  norm_num only [DiskCovering.N26.Lower.Minimality.AnnulusTwelve.intercept,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Nat.cast_ofNat] at pr
  dsimp only [B] at ea angles wedges
  linarith only [book,pr,ea,angles,wedges]

theorem lower_sharp (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15)
    (e : D.Face) (all : e.val⊆unitBoundaryCells D.center) :
    (2419722/100000-(2*(11-(originalBlock A.root).card):ℕ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A)*workingUpper^2 ≤
      rimArea D A+exteriorArea D A := by
  have bound := normalized D A hR hm hb e all
  have eq := DiskCovering.N26.Lower.Minimality.AnnulusFloor.selected_size D A hm hb
  rw [show 20-(selected D A true true).card=2*(11-(originalBlock A.root).card) by omega] at bound
  simp only [scale,←Finset.sum_div,selected_area,ite_true] at bound
  exact (le_div_iff₀ (sq_pos_of_pos workingUpper_pos)).mp (by linarith only [bound,Real.pi_gt_d20])

theorem lower (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15)
    (e : D.Face) (all : e.val⊆unitBoundaryCells D.center) :
    (24121595/1000000-(2*(11-(originalBlock A.root).card):ℕ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A)*workingUpper^2 ≤
      rimArea D A+exteriorArea D A := by
  apply le_trans _ (lower_sharp D A hR hm hb e all)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith

end
end DiskCovering.N26.Lower.Minimality.CapLedger
