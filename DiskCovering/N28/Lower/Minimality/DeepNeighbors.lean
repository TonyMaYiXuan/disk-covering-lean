module

public import DiskCovering.N28.Lower.Minimality.ShellEar
meta import DiskCovering.N28.Lower.Minimality.ShellEar

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {d : Fin 27→Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def step {k : ℕ} (i j : Fin k) := j=finRotate k i ∨ i=finRotate k j
def hop {k : ℕ} (i j : Fin k) := step i j ∨ ∃ t,step i t ∧ step t j

instance {k : ℕ} (i j : Fin k) : Decidable (step i j) := by unfold step; infer_instance
instance {k : ℕ} (i j : Fin k) : Decidable (hop i j) := by unfold hop; infer_instance

private theorem common {k : ℕ} (hk : k=9 ∨ k=10) :
    ∀ i j : Fin k,i≠j → ¬step i j → hop i j →
    ∀ s t : Fin k,s≠i → s≠j → t≠i → t≠j → hop i s → hop j s → hop i t → hop j t → s=t := by
  rcases hk with rfl|rfl <;> native_decide

theorem step_of {i j : Fin A.rim.size} (h : Around A (A.rim.vertex i) (A.rim.vertex j)) : step i j := by
  obtain ⟨t,⟨a,b⟩|⟨a,b⟩⟩ := h
  · exact Or.inl (by rw [A.rim.vertex.injective a]; exact A.rim.vertex.injective b)
  · exact Or.inr (by rw [A.rim.vertex.injective a]; exact A.rim.vertex.injective b)

private theorem around_of {i j : Fin A.rim.size} (h : step i j) : Around A (A.rim.vertex i) (A.rim.vertex j) := by
  rcases h with h|h
  · exact ⟨i,Or.inl ⟨rfl,congrArg A.rim.vertex h⟩⟩
  · exact ⟨j,Or.inr ⟨rfl,congrArg A.rim.vertex h⟩⟩

theorem on_ring {x y : Fin 27} (h : Around A x y) : ∃ i,A.rim.vertex i=y := by
  obtain ⟨i,⟨_,h⟩|⟨h,_⟩⟩ := h
  · exact ⟨_,h.symm⟩
  · exact ⟨_,h.symm⟩

theorem hops (hears : OnlyEars A) {i j : Fin A.rim.size}
    (h : VoronoiAdjacent d (A.rim.vertex i) (A.rim.vertex j)) : hop i j := by
  rcases hears i j h with around|⟨t,pt,ts,_⟩
  · exact Or.inl (step_of A around)
  · obtain ⟨l,eq⟩ := on_ring A pt
    rw [←eq] at pt ts
    exact Or.inr ⟨l,step_of A pt,step_of A ts⟩

def HasDeep (i : Fin A.rim.size) := ∃ z∈deepSites d,VoronoiAdjacent d (A.rim.vertex i) z

theorem from_face {r : ℝ} (hn : NormalizedCover d r) {f : VoronoiFace d} {x y : Fin 27}
    (hx : x∈f.val) (hy : y∈f.val) (ne : x≠y) : VoronoiAdjacent d x y :=
  ⟨ne,f.witness,f.witness_mem hn.no_three_collinear _ hx,f.witness_mem hn.no_three_collinear _ hy⟩

theorem deep_of_chord (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d)
    (sizes : A.rim.size=9 ∨ A.rim.size=10) (ear : OnlyEars A) {i j : Fin A.rim.size}
    (edge : VoronoiAdjacent d (A.rim.vertex i) (A.rim.vertex j)) (chord : ¬step i j) : HasDeep A i := by
  let v := A.rim.vertex
  have interior (k : Fin A.rim.size) : v k∈interiorSites d :=
    originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem k)).1
  have no : ¬Around A (v i) (v j) := fun h => chord (step_of A h)
  obtain ⟨t,pt,ts,f,hf⟩ := (ear i j edge).resolve_left no
  obtain ⟨l,hl⟩ := on_ring A pt
  have ni : i≠j := fun h => edge.1 (congrArg v h)
  have first : step i l := step_of A (hl.symm ▸ pt)
  have last : step j l := step_of A (hl.symm ▸ Around.symm A ts)
  have neq (a b : Fin A.rim.size) (h : step a b) : a≠b := by
    intro eq; subst b
    rcases h with h|h <;> exact A.rim.consecutive_ne A.diagram.normalized a (congrArg v h)
  obtain ⟨g,hgf,gi,gj⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face hn
    (mem_interiorSites.mp (interior i)) f (by rw [hf]; exact Finset.mem_insert_self _ _)
    (by rw [hf]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) edge.1
  obtain ⟨z,hz,hzi,hzj⟩ := face_exists_third_label g (v i) (v j)
  have gz := face_vertices_of_three hn g edge.1 hzi.symm hzj.symm gi gj hz
  have deepInner : z∈interiorSites d := by
    by_contra outer
    exact no (mixed A Q edge.1 gi gj (interior i) (interior j) (fun sub => outer (sub hz)))
  have zi := from_face hn gi hz hzi.symm
  by_cases sh : z∈shellSites d
  · have shell : z∈Finset.univ.image v := by
      rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨Q.symm ▸ deepInner,sh⟩
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp shell
    have jk := from_face hn gj hz hzj.symm
    rw [←hk] at zi jk
    have same := common sizes i j ni chord (hops A ear edge) l k (neq _ _ first).symm (neq _ _ last).symm
      (fun eq => hzi (hk.symm.trans (congrArg v eq))) (fun eq => hzj (hk.symm.trans (congrArg v eq)))
      (Or.inl first) (Or.inl last) (hops A ear zi) (hops A ear jk)
    have zt : z=t := hk.symm.trans ((congrArg v same.symm).trans hl)
    exact (hgf (Subtype.ext (gz.trans ((congrArg (fun w => {v i,v j,w}) zt).trans hf.symm)))).elim
  · exact ⟨z,Finset.mem_sdiff.mpr ⟨deepInner,sh⟩,zi⟩

/-- Without a deep neighbor all internal neighbors are the two actual rim
neighbors. External neighbors are enumerated by the same slot path as its
advance. -/
theorem no_deep_degree (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d)
    (sizes : A.rim.size=9 ∨ A.rim.size=10) (ear : OnlyEars A) (i : Fin A.rim.size) (no : ¬HasDeep A i) :
    (neighbors d (A.rim.vertex i)).card≤A.advance i+3 := by
  let v := A.rim.vertex
  let r := finRotate A.rim.size
  let pair := ({v (r i),v (r.symm i)}:Finset (Fin 27))
  let owners := Finset.univ.image (fun j => C.owner (A.ownerAt Q i j))
  have sub : neighbors d (v i)⊆pair∪owners := by
    intro x hx
    have edge := mem_neighbors.mp hx
    by_cases h : x∈unitBoundaryCells d
    · obtain ⟨a,rfl⟩ := (C.owner_range x).mp h
      have hm : C.owner a ∈ neighbors d (A.rim.vertex i) ∩ unitBoundaryCells d :=
        Finset.mem_inter.mpr ⟨hx,C.owner_boundary _⟩
      rw [(B16.Classification.ActualCentral.Frame.owner_neighbors A) Q i] at hm
      exact Finset.mem_union_right _ hm
    · have hI := mem_interiorSites.mpr h
      have shell : x∈shellSites d := by
        by_contra absent
        exact no ⟨x,Finset.mem_sdiff.mpr ⟨hI,absent⟩,edge⟩
      have E : x∈Finset.univ.image v := by rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨Q.symm ▸ hI,shell⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp E
      have around : step i j := by
        by_contra fail
        exact no (deep_of_chord A hn Q sizes ear edge fail)
      apply Finset.mem_union_left
      rcases around with eq|eq
      · exact Finset.mem_insert.mpr (Or.inl (congrArg v eq))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg v ((r.eq_symm_apply).mpr eq.symm))))
  have size := (Finset.card_le_card sub).trans (Finset.card_union_le pair owners)
  have pairBound : pair.card≤2 := Finset.card_le_two
  have ownBound : owners.card≤A.advance i+1 := by
    exact (Finset.card_image_le.trans_eq (by simp))
  change (neighbors d (v i)).card≤A.advance i+3
  omega

theorem few_without_deep (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d)
    (sizes : A.rim.size=9 ∨ A.rim.size=10) (ear : OnlyEars A) (hi : ∀ i,A.advance i≤3)
    (few : (Finset.univ.filter (fun i => A.advance i=3)).card≤1)
    (lo : ∀ x ∉ unitBoundaryCells d,4<(neighbors d x).card)
    (pos : ∀ i,0<A.advance i → 6≤(neighbors d (A.rim.vertex i)).card) :
    (Finset.univ.filter (fun i => ¬HasDeep A i)).card≤1 := by
  apply le_trans (Finset.card_le_card _) few
  intro i mem
  have bound := no_deep_degree A hn Q sizes ear i (Finset.mem_filter.mp mem).2
  have inner := mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  have high := lo _ inner
  have positive : 0<A.advance i := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := pos i positive; have := hi i; omega⟩

/-- The ten-shell branch would give at least nine distinct neighbors of
the unique deep point. -/
theorem nine_shells (_hn : NormalizedCover d upperRadius) (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d)
    (B : DiskCovering.N28.Lower.Minimality.Central27.Routes16 A) (few : (Finset.univ.filter (fun i => ¬HasDeep A i)).card≤1)
    (maxdeg : ∀ z∈deepSites d,(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card≤7) :
    A.rim.size=9 ∧ (deepSites d).card=2 := by
  have layers := (DiskCovering.N28.Lower.Minimality.Central27.counts A).layers
  have inside := (DiskCovering.N28.Lower.Minimality.Central27.counts A).interior
  have layerCount := layers.trans (congrArg Finset.card Q)
  rcases B.supports with ⟨nine,_⟩|⟨ten,_⟩
  · exact ⟨nine,by omega⟩
  have one : (deepSites d).card=1 := by omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
  let S := Finset.univ.filter (HasDeep A)
  have cover : Sᶜ=Finset.univ.filter (fun i => ¬HasDeep A i) := by
    ext i; simp [S]
  have count := Finset.card_compl_add_card S
  rw [cover,Fintype.card_fin] at count
  have bound : S.image A.rim.vertex⊆Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,edge⟩ := (Finset.mem_filter.mp hi).2
    rw [hz,Finset.mem_singleton] at hw
    exact Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (hw ▸ edge.symm)
  have budget := Finset.card_le_card bound
  rw [Finset.card_image_of_injective _ A.rim.vertex.injective] at budget
  have lim := maxdeg z (by simp [hz])
  omega

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
