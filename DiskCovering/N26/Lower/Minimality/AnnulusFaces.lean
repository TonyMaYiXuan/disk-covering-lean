module

public import DiskCovering.N26.Lower.Minimality.AnnulusPrice
meta import DiskCovering.N26.Lower.Minimality.AnnulusPrice

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.AnnulusFaces
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N26.Lower.Minimality.OriginalAreaLedger
open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.N26.Lower.Minimality.EarRows DiskCovering.N26.Lower.Minimality.AnnulusPrice DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

abbrev row (i : Fin D.B) : D.Face := outerFace D.boundary D.normalizedCover D.rho_half i
abbrev scale (f : D.Face) := area f/workingUpper^2

theorem paired (i : Fin D.B) : (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.boundary) i ⊆ (row D i).val := by
  obtain ⟨_,_,p,q,_,_,_,_⟩ := directed_edge_owners D.normalizedCover (row D i)
    (edge_in_outerFace D.boundary D.normalizedCover D.rho_half i)
  simpa only [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro p q

theorem price_row (hR : R≤workingUpper) (i : Fin D.B) :
    (ordinaryFloor:ℝ)+(price:ℝ)*θ D.boundary i ≤ W D.boundary i-scale D (row D i) := by
  obtain ⟨z,zf,af,bf,ab,bz,az,_⟩ := directed_edge_owners D.normalizedCover (row D i)
    (edge_in_outerFace D.boundary D.normalizedCover D.rho_half i)
  exact DiskCovering.N26.Lower.Minimality.AnnulusPrice.ordinary D.boundary D.normalizedCover (D.rho_lt.trans_le hR).le i (row D i) z zf
    az.symm bz.symm (face_vertices_of_three D.normalizedCover _ az.symm bz.symm ab zf af bf)

theorem two_outside {f : D.Face} {i j : Fin D.B} (ij : D.boundary.owner i≠D.boundary.owner j)
    (oi : D.boundary.owner i∈f.val) (op : D.boundary.owner j∈f.val) : f∉selected D A true true := by
  intro hq
  have left := D.boundary.owner_boundary i
  have right := D.boundary.owner_boundary j
  change f∈core D A ∪ exterior D A at hq
  rcases Finset.mem_union.mp hq with coreMem|outerMem
  · exact (mem_interiorSites.mp (originalBlock_subset A.root ((Finset.mem_filter.mp coreMem).2 oi))) left
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp outerMem
    have aa := Finset.mem_inter.mpr ⟨oi,left⟩
    have bb := Finset.mem_inter.mpr ⟨op,right⟩
    rw [rim_has_one_owner A j,Finset.mem_singleton] at aa bb
    exact ij (aa.trans bb.symm)

theorem separate {G : Finset D.Face}
    (pairs : ∀ f∈G,∃ i,(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.boundary) i ⊆ f.val) :
    Disjoint G (selected D A true true) := by
  apply Finset.disjoint_left.mpr
  intro f hf hq
  obtain ⟨i,edge⟩ := pairs f hf
  apply two_outside D A (D.boundary.neighbor_labels_ne
    (by have := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) i) _ _ hq
  · exact edge (by simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  · exact edge (by simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])

theorem price_ledger_of_disjoint (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15) (G : Finset D.Face)
    (clean : Disjoint G (selected D A true true)) :
    (∑ i,W D.boundary i)-(∑ f∈G,scale D f) ≤
      (∑ f∈selected D A true true,scale D f)+((35-G.card-(selected D A true true).card:ℕ):ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
  let Q := selected D A true true
  have rho := (D.rho_lt.trans_le hR).le
  have ct := DiskCovering.N26.Lower.Minimality.RawRows.count_faces D.boundary D.normalizedCover rho
  change Fintype.card D.Face+D.B+2=2*D.m at ct
  have card : Fintype.card D.Face=35 := by omega
  have sep : Disjoint G Q := clean
  have total := DiskCovering.N26.Lower.Minimality.RawRows.shoelace D.boundary D.normalizedCover rho
  have split := Finset.sum_sdiff (f:=scale D) (Finset.subset_univ (G∪Q))
  rw [Finset.sum_union sep] at split
  have rem := Finset.sum_le_sum (s:=Finset.univ \ (G∪Q)) (fun f _ => DiskCovering.N26.Lower.Minimality.RawRows.face_cost D.normalizedCover rho f)
  rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,card,
    Finset.card_union_of_disjoint sep,←Nat.sub_sub,nsmul_eq_mul] at rem
  change (∑ i,W D.boundary i)=∑ f,scale D f at total
  change (∑ f∈Finset.univ \ (G∪Q),scale D f)≤_ at rem
  change _≤(∑ f∈Q,scale D f)+_
  linarith only [total,split,rem]

theorem price_ledger (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15) (G : Finset D.Face)
    (pairs : ∀ f∈G,∃ i,(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.boundary) i ⊆ f.val) :
    (∑ i,W D.boundary i)-(∑ f∈G,scale D f) ≤
      (∑ f∈selected D A true true,scale D f)+((35-G.card-(selected D A true true).card:ℕ):ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A :=
  price_ledger_of_disjoint D A hR hm hb G (separate D A pairs)

theorem row_owners (i : Fin D.B) (notAll : ¬(row D i).val ⊆ unitBoundaryCells D.center) :
    (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.boundary) i=(row D i).val ∩ unitBoundaryCells D.center := by
  have small : ((row D i).val ∩ unitBoundaryCells D.center).card < 3 := by
    rw [←(row D i).card]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left,fun he => notAll (Finset.inter_eq_left.mp he)⟩)
  have c : ((DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.boundary) i).card=2 :=
    Finset.card_pair (D.boundary.neighbor_labels_ne (by have := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) i)
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro z hz
  refine Finset.mem_inter.mpr ⟨paired D i hz,?_⟩
  rcases Finset.mem_insert.mp hz with rfl|other
  · exact D.boundary.owner_boundary i
  · simpa only [Finset.mem_singleton.mp other] using D.boundary.owner_boundary (D.boundary.next i)

theorem local_index {i j : Fin D.B} (eq : row D i=row D j)
    (notAll : ¬(row D i).val ⊆ unitBoundaryCells D.center) : i=j := by
  apply (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_injective D.boundary) (by have := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega)
  rw [row_owners D i notAll,eq,←row_owners D j (eq ▸ notAll)]

private theorem adjacent_slots : ∀ a i : Fin 15,
    i∈({a,finRotate 15 a,finRotate 15 (finRotate 15 a)} : Finset _) →
    finRotate 15 i∈({a,finRotate 15 a,finRotate 15 (finRotate 15 a)} : Finset _) →
    i=a ∨ i=finRotate 15 a := by native_decide

theorem cap_slots (hb : D.B=15) {i a : Fin D.B} {e : D.Face}
    (shape : e.val={D.boundary.owner a,D.boundary.owner (D.boundary.next a),
      D.boundary.owner (D.boundary.next (D.boundary.next a))}) (eq : row D i=e) :
    i=a ∨ i=D.boundary.next a := by
  let C := D.boundary
  have p := paired D i
  rw [eq,shape] at p
  have h₁ := p (show C.owner i∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) i by simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  have h₂ := p (show C.owner (C.next i)∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) i by simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  have general {k : ℕ} (h : k=15) (a i : Fin k) :
      i∈({a,finRotate k a,finRotate k (finRotate k a)} : Finset _) →
      finRotate k i∈({a,finRotate k a,finRotate k (finRotate k a)} : Finset _) →
      i=a ∨ i=finRotate k a := by subst k; exact adjacent_slots _ _
  have step (j : Fin D.B) : D.boundary.next j=finRotate D.B j := (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary) j
  dsimp only [C] at h₁ h₂
  simp only [step] at h₁ h₂ ⊢
  apply general hb
  · simpa only [C,Finset.mem_insert,Finset.mem_singleton,D.boundary.owner_injective.eq_iff] using h₁
  · simpa only [C,Finset.mem_insert,Finset.mem_singleton,D.boundary.owner_injective.eq_iff] using h₂

end
end DiskCovering.N26.Lower.Minimality.AnnulusFaces
