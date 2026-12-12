module

public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Topology

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (layer)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem owner_pairs {f : D.Face} (hf : f∈layer D (Q D) 1)
    {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val) (ao : a∉Q D) (bo : b∉Q D) :
    f.val\Q D={a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_sdiff.mpr ⟨ha,ao⟩,Finset.mem_sdiff.mpr ⟨hb,bo⟩⟩
  · have h:=(Finset.mem_filter.mp hf).2
    have sum:=Finset.card_sdiff_add_card_inter f.val (Q D)
    have card:=f.card
    rw [Finset.card_pair ne]
    omega

private theorem pure_mem {e f : D.Face} (hep : IsOwnerFace D e) (lnk : FaceLink D e f)
    (hf : f∈layer D (Q D) 1) {a : Fin D.m} (ha : a∈f.val) (ao : a∉Q D) : a∈e.val := by
  obtain ⟨⟨x,y⟩,H,G⟩:=lnk
  obtain ⟨_,_,xe,ye,ne,_⟩:=directed_edge_owners D.normalizedCover e H
  obtain ⟨_,_,yf,xf,_⟩:=directed_edge_owners D.normalizedCover f G
  have pair:=owner_pairs D hf ne xf yf (fun h=>mem_interiorSites.mp h (hep xe))
    (fun h=>mem_interiorSites.mp h (hep ye))
  have hh:=Finset.mem_sdiff.mpr (show a∈f.val ∧ a∉Q D from ⟨ha,ao⟩)
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl <;> assumption

theorem layer_of_link {e f : D.Face} (hep : IsOwnerFace D e) (lnk : FaceLink D e f)
    (hf : ¬IsOwnerFace D f) : f∈layer D (Q D) 1 := by
  obtain ⟨⟨x,y⟩,H,G⟩:=lnk
  obtain ⟨_,_,xe,ye,ne,_⟩:=directed_edge_owners D.normalizedCover e H
  obtain ⟨_,_,yf,xf,_⟩:=directed_edge_owners D.normalizedCover f G
  obtain ⟨z,hz,hn⟩:=Finset.not_subset.mp hf
  have pos:=Finset.card_pos.mpr (show (f.val∩Q D).Nonempty from ⟨z,Finset.mem_inter.mpr ⟨hz,mem_interiorSites.mpr hn⟩⟩)
  have sub : ({x,y}:Finset _)⊆f.val\Q D := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_sdiff.mpr ⟨xf,fun h=>mem_interiorSites.mp h (hep xe)⟩,
      Finset.mem_sdiff.mpr ⟨yf,fun h=>mem_interiorSites.mp h (hep ye)⟩⟩
  have cnt:=Finset.card_le_card sub
  rw [Finset.card_pair ne] at cnt
  have sum:=Finset.card_sdiff_add_card_inter f.val (Q D)
  have card:=f.card
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem unique_boundary {f : D.Face} (hf : f∈layer D (Q D) 1) {i j : Fin D.B}
    (hi : face D i=f) (hj : face D j=f) : i=j := by
  obtain ⟨a,b,c⟩:=boundary_labels D i
  obtain ⟨u,v,w⟩:=boundary_labels D j
  rw [hi] at a b
  rw [hj] at u v
  have eq:=(owner_pairs D hf c a b (out D _) (out D _)).symm.trans
    (owner_pairs D hf w u v (out D _) (out D _))
  exact outerRod_injective D (Subtype.ext eq)

theorem single_no_ear {f : D.Face} (hf : f∈layer D (Q D) 1) {i : Fin D.B}
    (hi : face D i=f) {e : D.Face} (hep : IsOwnerFace D e) (lnk : FaceLink D e f) : False := by
  obtain ⟨a,b,_⟩:=boundary_labels D i
  rw [hi] at a b
  have eEq:=common_outer_impossible D i (pure_mem D hep lnk hf a (out D _))
    (pure_mem D hep lnk hf b (out D _)) a b
  exact mixed D f hf (eEq ▸ hep)

theorem double_ear_unique {f : D.Face} (hf : f∈layer D (Q D) 1) {i : Fin D.B}
    (ear : Ear D f i) {e : D.Face} (hep : IsOwnerFace D e) (lnk : FaceLink D e f) : e=face D i := by
  let j:=N D i
  have ha:=pure_mem D hep lnk hf ear.endpoints.1 (out D _)
  have hb:=pure_mem D hep lnk hf ear.endpoints.2 (out D _)
  have step₁ : path D i 1=N D i:=path_step D i 0
  have step₂ : path D i 2=N D (N D i):=by rw [path_step D i 1,step₁]
  have eq:=ear_opposite_mixed D (fun (h : e = f) => mixed D f hf (h ▸ hep)) (mixed D f hf)
    (by rw [step₂]; exact ear.distinct) ha (by rw [step₂]; exact hb) ear.endpoints.1 (by rw [step₂]; exact ear.endpoints.2)
  have hu : O D (N D i)∈e.val:=by rw [eq,step₁]; simp
  exact common_outer_impossible D i ha hu (boundary_labels D i).1 (boundary_labels D i).2.1

/-- Each entry lists actual outer edges and any original pure ear for one
actual SOO face. The two kinds of subscriptions have disjoint original indices. -/
structure Lists (f : D.Face) where
  edges : Finset (Fin D.B)
  ears : Finset D.Face
  shape : (∃ i,face D i=f ∧ edges={i} ∧ ears=∅) ∨
    ∃ i,Ear D f i ∧ edges={i,N D i} ∧ ears={face D i}

def lists (span : MixedSpan D) (f : ↑(layer D (Q D) 1)) : Lists D f.val := by
  classical
  let i:=(bundle D span f.property).choose
  have h:= (bundle D span f.property).choose_spec
  by_cases eq : face D i=f.val
  · exact ⟨{i},∅,Or.inl ⟨i,eq,rfl,rfl⟩⟩
  · exact ⟨{i,N D i},{face D i},Or.inr ⟨i,h.resolve_left eq,rfl,rfl⟩⟩

theorem linked_iff (span : MixedSpan D) (f : ↑(layer D (Q D) 1)) (e : D.Face) :
    e∈(lists D span f).ears ↔ IsOwnerFace D e ∧ FaceLink D e f.val := by
  rcases (lists D span f).shape with ⟨i,hi,_,q⟩|⟨i,h,_,q⟩
  · rw [q]; simp only [Finset.notMem_empty,false_iff]
    exact fun u=>single_no_ear D f.property hi u.1 u.2
  · rw [q,Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨h.pure,h.linked⟩
    · exact fun u=>double_ear_unique D f.property h u.1 u.2

theorem recipient (span : MixedSpan D) (f : ↑(layer D (Q D) 1)) {i : Fin D.B}
    (h : i∈(lists D span f).edges) : face D i=f.val ∨ face D i∈(lists D span f).ears := by
  rcases (lists D span f).shape with ⟨j,hj,s,_⟩|⟨j,hj,s,t⟩
  · rw [s,Finset.mem_singleton] at h
    exact Or.inl (h.symm ▸ hj)
  · rw [s,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> rw [t] <;> simp [hj.same]

theorem disjoint_ears (span : MixedSpan D) {f g : ↑(layer D (Q D) 1)} (hne : f≠g) :
    Disjoint (lists D span f).ears (lists D span g).ears := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have a:=(linked_iff D span f e).mp he
  have b:=(linked_iff D span g e).mp hf
  exact hne (Subtype.ext (owner_face_one_neighbor D span (mixed D f.val f.property) a.1 a.2 b.2))

theorem disjoint_edges (span : MixedSpan D) {f g : ↑(layer D (Q D) 1)} (hne : f≠g) :
    Disjoint (lists D span f).edges (lists D span g).edges := by
  apply Finset.disjoint_left.mpr
  intro i hf hg
  rcases recipient D span f hf with a|a <;> rcases recipient D span g hg with b|b
  · exact hne (Subtype.ext (a.symm.trans b))
  · exact mixed D f.val f.property (a ▸ ((linked_iff D span g _).mp b).1)
  · exact mixed D g.val g.property (b ▸ ((linked_iff D span f _).mp a).1)
  · exact Finset.disjoint_left.mp (disjoint_ears D span hne) a b

theorem all_ears (span : MixedSpan D) (x : InteriorVertex D.center) :
    Finset.univ.biUnion (fun f : ↑(layer D (Q D) 1) => (lists D span f).ears)=layer D (Q D) 0 := by
  ext e
  constructor
  · intro h; obtain ⟨f,_,hf⟩:=Finset.mem_biUnion.mp h
    exact (pure_iff D e).mp ((linked_iff D span f e).mp hf).1
  · intro h
    have pure:=(pure_iff D e).mpr h
    obtain ⟨g,link,mix⟩:=owner_touch_mixed D span x e pure
    let f : ↑(layer D (Q D) 1):=⟨g,layer_of_link D pure link mix⟩
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,(linked_iff D span f e).mpr ⟨pure,link⟩⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
