module

public import DiskCovering.N26.Lower.B15.Core.Chord

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality Minimality.PhysicalFans Minimality.LocalStars Minimality.OwnerCuts DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Residual.FanTopology (Faces)
open scoped Classical

def touching (k : Nat) (front : Faces) (v : Label) : Finset Pin := Finset.univ.filter (fun a => touches k front a v)

def internal (code : Nat) (v : Label) : Finset Label := Finset.univ.filter fun u =>
  decide (v≠u) && (List.finRange 165).any (fun f => code.testBit f.val && decide (v∈triple f ∧ u∈triple f))

def degreeFilter (k : Nat) (front : Faces) (code : Nat) : Bool :=
  (List.finRange 11).all fun v => decide (k≤v.val ∨ 4≤(internal code v).card+(touching k front v).card)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)
  (full : originalBlock A.root=interiorSites D.center)

private theorem seen_row {a : Pin} {v : Label} (hi : v.val<A.rim.size) {f : D.Face} (t : DiskCovering.N26.Lower.Residual.FanTopology.Face)
    (row : t∈rows D A hb full) (bounded : ∀x∈Minimality.FoldChart.ids t,x<15+A.rim.size)
    (shape : (Minimality.FoldChart.ids t).image (place D A hb)=f.val)
    (ao : owner D hb a∈f.val) (vi : label D A hb v∈f.val) : touches A.rim.size (rows D A hb full) a v=true := by
  have pre (x : ℕ) (small : x<15+A.rim.size) (h : place D A hb x∈f.val) : x∈Minimality.FoldChart.ids t := by
    rw [←shape] at h
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp h
    exact place_injective D A hb (bounded y hy) small eq ▸ hy
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hi,List.any_eq_true.mpr ⟨t,row,decide_eq_true ⟨?_,?_⟩⟩⟩
  · exact pre a.val (by have := a.isLt; omega) (by rwa [place_owner])
  · have shallow : place D A hb (15+v.val)=label D A hb v := (Minimality.CoreCode.site_shallow D A hb (by omega)).symm
    exact pre _ (by omega) (shallow.symm ▸ vi)

private theorem has_touch {a : Pin} {v : Label} (hi : v.val<A.rim.size)
    (adj : VoronoiAdjacent D.center (owner D hb a) (label D A hb v)) :
    a∈touching A.rim.size (rows D A hb full) v := by
  let i : Fin A.rim.size := ⟨v.val,hi⟩
  have shell : label D A hb v=A.rim.vertex i := by
    rw [label,Minimality.CoreCode.site_shallow D A hb (by omega)]; exact place_shell D A hb i
  have ins := originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1
  obtain ⟨f,ao,sv⟩ := (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actualLink_edge_has_face D.boundary) D.normalizedCover D.rho_half _ _ adj
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_vertices] at ao sv
  have ext : ¬f.val⊆originalBlock A.root := fun inc =>
    (mem_interiorSites.mp (originalBlock_subset A.root (inc ao))) (D.boundary.owner_boundary _)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases A.exterior_cases full f ext with only|⟨j,rfl⟩|⟨j,l,rfl⟩
  · exact ((mem_interiorSites.mp ins) (only (shell ▸ sv))).elim
  · apply seen_row D A hb full hi (join D A hb j) _ _ _ ao sv
    · exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,.head _⟩
    · intro x hx
      simp only [Minimality.FoldChart.ids,join,Finset.mem_insert,Finset.mem_singleton] at hx
      have := (Minimality.EightOrder.mark D hb A j).isLt
      have := (finRotate A.rim.size j).isLt
      rcases hx with rfl|rfl|rfl <;> omega
    · simp only [Minimality.FoldChart.ids,join,Finset.image_insert,Finset.image_singleton,place_owner,place_shell,Minimality.EightOrder.mark_site]
      simpa only [A.supportOwner_eq] using (Minimality.FullRim.join_triangle A j).1.symm
  · apply seen_row D A hb full hi (Minimality.PhysicalFans.ordinary D A hb full j l) _ _ _ ao sv
    · exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,.tail _
        (List.mem_flatMap.mpr ⟨l,List.mem_finRange l,.head _⟩)⟩
    · intro x hx
      simp only [Minimality.FoldChart.ids,Minimality.PhysicalFans.ordinary,Finset.mem_insert,Finset.mem_singleton] at hx
      have := (Minimality.NineFans.ownerAt D A hb full j l.castSucc).isLt
      have := (Minimality.NineFans.ownerAt D A hb full j l.succ).isLt
      rcases hx with rfl|rfl|rfl <;> omega
    · rw [(Minimality.NineFans.row D A hb full j l).1]
      simp only [Minimality.FoldChart.ids,Minimality.PhysicalFans.ordinary,Finset.image_insert,Finset.image_singleton,
        place_owner,place_shell]
      ext x
      simp [or_comm,or_assoc]

set_option maxRecDepth 4096 in
theorem actual_degrees (hm : D.m=26) :
    degreeFilter A.rim.size (rows D A hb full) (faceCode (original D A hb))=true := by
  let l := label D A hb
  let n := faceCode (original D A hb)
  have q := original_card D A hb hm full
  have il := injective_labels D A hb q
  have hl := all_labels D A hb q
  apply List.all_eq_true.mpr
  intro v _
  apply decide_eq_true
  by_cases shallow : v.val<A.rim.size
  · right
    let inside := (internal n v).image l
    let outside := (touching A.rim.size (rows D A hb full) v).image (owner D hb)
    have lvQ := labeled_mem l hl v
    have lower := interior_degree_at_least_four D.normalizedCover D.prepared.private_points (l v)
      (mem_interiorSites.mp (originalBlock_subset A.root lvQ))
    have incl : neighbors D.center (l v)⊆inside∪outside := by
      intro z hz
      have adj := mem_neighbors.mp hz
      by_cases isQ : z∈originalBlock A.root
      · apply Finset.mem_union_left
        rw [←hl] at isQ
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp isQ
        have ne : v≠u := fun e => adj.1 (congrArg l e)
        obtain ⟨e,he⟩ := finiteShape.2.2.2.2.1 ({v,u}:Finset Label) (Finset.card_pair ne)
        have side := (adjacent l il hl ne e he).mpr adj
        obtain ⟨f,found⟩ := Finset.card_pos.mp side
        obtain ⟨mem,ef⟩ := Finset.mem_filter.mp found
        have both : v∈triple f ∧ u∈triple f := by
          have inner := (finiteShape.2.1 e f).1.mp ef
          rw [he] at inner
          exact ⟨inner (by simp),inner (by simp)⟩
        refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true ne,List.any_eq_true.mpr ⟨f,List.mem_finRange f,Bool.and_eq_true_iff.mpr
            ⟨(code_contains _ _).mpr mem,decide_eq_true both⟩⟩⟩⟩,rfl⟩
      · apply Finset.mem_union_right
        have zo : z∈unitBoundaryCells D.center := by
          by_contra no
          exact isQ (full.symm ▸ mem_interiorSites.mpr no)
        obtain ⟨a,ha⟩ := (D.owner_iff z).mp zo
        let i := finCongr hb a
        have origin : owner D hb i=z := by simpa [i,owner] using ha
        exact Finset.mem_image.mpr ⟨i,has_touch D A hb full shallow (origin.symm ▸ adj.symm),origin⟩
    calc
      4 ≤ (neighbors D.center (l v)).card := lower
      _ ≤ (inside∪outside).card := Finset.card_le_card incl
      _ ≤ inside.card+outside.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
  · exact Or.inl (by omega)

end
end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
