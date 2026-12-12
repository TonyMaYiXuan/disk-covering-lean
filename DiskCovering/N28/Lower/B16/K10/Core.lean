module

public import DiskCovering.N28.Lower.B16.OuterBand
public import DiskCovering.N28.Lower.B16.K9.Shell
public import DiskCovering.Geometry.FiniteComplex.FiniteCircleSubset

@[expose] public section

namespace DiskCovering.N28.Lower.B16.K10.TenCore
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

noncomputable section
variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (F : Frame d σ C)

private theorem reverse {a b : Fin n} (h : VoronoiAdjacent d a b) : VoronoiAdjacent d b a := by
  obtain ⟨hne,p,ha,hb⟩ := h
  exact ⟨hne.symm,p,hb,ha⟩

private theorem deep_pair {a b : Fin n} (h2 : (deepSites d).card=2)
    (ha : a∈deepSites d) (hb : b∈deepSites d) (hne : a≠b) : deepSites d={a,b} :=
  (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨ha,Finset.singleton_subset_iff.mpr hb⟩) (by rw [h2,Finset.card_pair hne])).symm

/-- In the true central patch, every common neighbor of a real edge gives
one incident face. Irredundancy rules out a separating three-cycle. -/
theorem common_count (hp : PrivateWitnesses d σ) {a b : Fin n}
    (ha : a∈originalBlock F.root) (hb : b∈originalBlock F.root) (had : VoronoiAdjacent d a b) :
    ((originalBlock F.root).filter (fun x => VoronoiAdjacent d a x ∧ VoronoiAdjacent d b x)).card =
      if ({a,b}:Finset _)∈boundaryPairs d (originalBlock F.root) then 1 else 2 := by
  let Q := originalBlock F.root
  let T := Q.filter (fun x => VoronoiAdjacent d a x ∧ VoronoiAdjacent d b x)
  let tri (x : Fin n) : Finset (Fin n) := {a,b,x}
  let e : Finset (Fin n) := {a,b}
  have edge : e∈edges d Q := Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff ..).mpr had,
    Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩⟩
  have inj : Set.InjOn tri (↑T) := by
    intro x hx y _ he
    obtain ⟨_,hx₁,hx₂⟩ := Finset.mem_filter.mp hx
    have h : x∈tri y := he ▸ (by simp [tri])
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at h
    exact (h.resolve_left hx₁.1.symm).resolve_left hx₂.1.symm
  have eq : T.image tri=(faceSets d Q).filter (fun f => e⊆f) := by
    ext f
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hQ,hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      have f := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces F.diagram.normalized hp had hx₂ (reverse hx₁)
      have sub : tri x⊆Q := Finset.insert_subset_iff.mpr ⟨ha,
        Finset.insert_subset_iff.mpr ⟨hb,Finset.singleton_subset_iff.mpr hQ⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨f,sub⟩,by simp [tri,e]⟩
    · intro h
      obtain ⟨hf,hes⟩ := Finset.mem_filter.mp h
      let g : VoronoiFace d := ⟨f,(Finset.mem_filter.mp hf).1⟩
      have hc := g.card
      have hsize : e.card=2 := Finset.card_pair had.1
      have hpart := Finset.card_sdiff_add_card_eq_card hes
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(f \ e).card by change f.card=3 at hc; omega)
      obtain ⟨hx,hne⟩ := Finset.mem_sdiff.mp hx
      have hxa : x≠a := fun he => hne (by rw [he]; exact Finset.mem_insert_self _ _)
      have hxb : x≠b := fun he => hne (by rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have haF : a∈g.val := hes (by simp [e])
      have hbF : b∈g.val := hes (by simp [e])
      have leg (i : Fin n) (hi : i∈g.val) := g.witness_mem F.diagram.normalized.no_three_collinear _ hi
      refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).2 hx,
        ⟨hxa.symm,g.witness,leg _ haF,leg _ hx⟩,⟨hxb.symm,g.witness,leg _ hbF,leg _ hx⟩⟩,?_⟩
      exact (Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three F.diagram.normalized g had.1 hxa.symm hxb.symm haF hbF hx).symm
  have hi := Geometry.CentralPatch.CentralPatchEuler.original_edge_incidence F.diagram.normalized F.root F.rootDeep F.deep
    (by have := F.ten; omega) e edge
  rw [←eq,Finset.card_image_of_injOn inj] at hi
  exact hi

/-- For the adjacent pair in a saturated two-deep patch, each deep site has
five shell neighbors. Their two common shell neighbors are exactly the third
sites of the two actual faces on the deep edge. -/
theorem adjacent_deep (hp : PrivateWitnesses d σ)
    (hQ : originalBlock F.root=interiorSites d) (h2 : (deepSites d).card=2)
    {a b : Fin n} (ha : a∈deepSites d) (hb : b∈deepSites d) (hab : VoronoiAdjacent d a b)
    (h6a : (neighbors d a).card=6) (h6b : (neighbors d b).card=6) :
    ((neighbors d a)∩shellSites d).card=5 ∧ ((neighbors d b)∩shellSites d).card=5 ∧
    ((shellSites d).filter (fun x => VoronoiAdjacent d a x ∧ VoronoiAdjacent d b x)).card=2 := by
  have hD := deep_pair h2 ha hb hab.1
  have Qof {x : Fin n} (hx : x∈shellSites d) : x∈originalBlock F.root := by
    rw [hQ]; exact (Finset.mem_filter.mp hx).1
  have neighbors_in {x y : Fin n} (hx : x∈deepSites d) (hy : VoronoiAdjacent d x y) : y∈originalBlock F.root :=
    block_deep_neighbors F.root (deep_bypass F.diagram.normalized) (F.deep hx) (Finset.mem_sdiff.mp hx).2 hy
  have decompose {x y : Fin n} (hx : x∈deepSites d) (hxy : VoronoiAdjacent d x y)
      (hde : deepSites d={x,y}) :
      neighbors d x=insert y (neighbors d x∩shellSites d) := by
    ext v
    simp only [Finset.mem_insert,Finset.mem_inter]
    constructor
    · intro hv
      by_cases hs : v∈shellSites d
      · exact Or.inr ⟨hv,hs⟩
      · have hV : v∈deepSites d := Finset.mem_sdiff.mpr
          ⟨originalBlock_subset F.root (neighbors_in hx (mem_neighbors.mp hv)),hs⟩
        rw [hde] at hV
        exact Or.inl (Finset.mem_singleton.mp ((Finset.mem_insert.mp hV).resolve_left (mem_neighbors.mp hv).1.symm))
    · rintro (rfl|h)
      · exact mem_neighbors.mpr hxy
      · exact h.1
  have count {x y : Fin n} (hx : x∈deepSites d) (hy : y∈deepSites d)
      (hxy : VoronoiAdjacent d x y) (hde : deepSites d={x,y}) (h6 : (neighbors d x).card=6) :
      ((neighbors d x)∩shellSites d).card=5 := by
    have hyS := (Finset.mem_sdiff.mp hy).2
    rw [decompose hx hxy hde,Finset.card_insert_of_notMem (fun h => hyS (Finset.mem_inter.mp h).2)] at h6
    omega
  refine ⟨count ha hb hab hD h6a,count hb ha (reverse hab) (hD.trans (Finset.pair_comm a b)) h6b,?_⟩
  have hs : ({a,b}:Finset _) ∉ boundaryPairs d (originalBlock F.root) := fun h =>
    (Finset.mem_sdiff.mp ha).2 (DiskCovering.N28.Lower.B16.DeepCount.boundary_shell F h (by simp))
  have h := common_count F hp (F.deep ha) (F.deep hb) hab
  rw [ite_eq_right hs] at h
  have hS : (shellSites d).filter (fun x => VoronoiAdjacent d a x ∧ VoronoiAdjacent d b x) =
      (originalBlock F.root).filter (fun x => VoronoiAdjacent d a x ∧ VoronoiAdjacent d b x) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx,hm⟩; exact ⟨Qof hx,hm⟩
    · rintro ⟨hx,hm⟩
      refine ⟨?_,hm⟩
      by_contra hn
      have hd : x∈deepSites d := Finset.mem_sdiff.mpr ⟨originalBlock_subset F.root hx,hn⟩
      rw [hD] at hd
      rcases Finset.mem_insert.mp hd with e|e
      · exact hm.1.1 e.symm
      · exact hm.2.1 (Finset.mem_singleton.mp e).symm
  rw [hS]
  exact h

/-- With two deep sites there are at most two non-rim shell edges. The
second shell chord is possible only when the deep pair is an actual edge. -/
theorem shell_chord_bound (h10 : F.rim.size=10) (h2 : (deepSites d).card=2)
    (h6 : ∀ x∈deepSites d,6≤(neighbors d x).card) :
    (DiskCovering.N28.Lower.B16.DeepCount.nonrim F \ DiskCovering.N28.Lower.B16.DeepCount.touching F).card≤1+(DiskCovering.N28.Lower.B16.DeepCount.double F).card ∧
    (DiskCovering.N28.Lower.B16.DeepCount.double F).card≤1 := by
  have hin := DiskCovering.N28.Lower.B16.DeepCount.incidence_bound F h6
  have hedge := DiskCovering.N28.Lower.B16.DeepCount.count_nonrim F
  have hblock := DiskCovering.N28.Lower.B16.DeepCount.count_patch F
  have hpart := Finset.card_sdiff_add_card_eq_card
    (show DiskCovering.N28.Lower.B16.DeepCount.touching F⊆DiskCovering.N28.Lower.B16.DeepCount.nonrim F from Finset.filter_subset _ _)
  have hdouble := Finset.card_le_card (DiskCovering.N28.Lower.B16.DeepCount.double_sub F)
  rw [Finset.card_powersetCard,h2] at hdouble
  norm_num [Nat.choose] at hdouble
  exact ⟨by omega,hdouble⟩

/-- A proper shell-only deep link uses a chord of the original shell cycle.
Its two endpoints are actual neighbors of the same deep site. -/
theorem link_uses_shell_chord {z : Fin n} (hz : z∈deepSites d)
    (hShell : neighbors d z⊆shellSites d) (hsize : (neighbors d z).card<F.rim.size) :
    ∃ x∈neighbors d z,∃ y∈neighbors d z,
      ({x,y}:Finset _) ∈ DiskCovering.N28.Lower.B16.DeepCount.nonrim F \ DiskCovering.N28.Lower.B16.DeepCount.touching F := by
  have hinterior := mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  obtain ⟨xs,hn,hl,hc,he,_⟩ := Geometry.UnitDiskVoronoi.VoronoiInteriorLink.exists_ordered_internal_link F.diagram.normalized hinterior
  obtain ⟨L⟩ := Geometry.FiniteComplex.FiniteCyclicList.enumeration_of_list (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink d z) xs hn hl hc he
  let atIndex := fun i : Fin L.length => (L.vertex i).val
  have hinj : Function.Injective atIndex := fun _ _ h => L.vertex_injective (Subtype.ext h)
  have ne_mem (i : Fin L.length) : atIndex i∈neighbors d z := mem_neighbors.mpr (L.vertex i).prop
  have shell (i : Fin L.length) : atIndex i∈shellSites d := hShell (ne_mem i)
  have block (i : Fin L.length) : atIndex i∈originalBlock F.root :=
    block_deep_neighbors F.root (deep_bypass F.diagram.normalized) (F.deep hz) (Finset.mem_sdiff.mp hz).2 (L.vertex i).prop
  have himage : Finset.univ.image atIndex=neighbors d z := by
    ext x
    constructor
    · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact ne_mem i
    · intro hx
      obtain ⟨i,hi⟩ := L.vertex_surjective ⟨x,mem_neighbors.mp hx⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  have rim_label (i : Fin L.length) : ∃ j, F.rim.vertex j=atIndex i := by
    have hx : atIndex i∈Finset.univ.image F.rim.vertex := by
      rw [F.rim.vertex_image]
      exact Finset.mem_inter.mpr ⟨block i,shell i⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hx
    exact ⟨j,hj⟩
  choose rim hrim using rim_label
  have hi : Function.Injective rim := fun i j h => hinj ((hrim i).symm.trans ((congrArg F.rim.vertex h).trans (hrim j)))
  by_contra! hnone
  have step (i : Fin L.length) : rim (finRotate L.length i)=finRotate F.rim.size (rim i) ∨
      rim i=finRotate F.rim.size (rim (finRotate L.length i)) := by
    let j := finRotate L.length i
    have had := (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_edge_sites F.diagram.normalized (L.adjacent i)).2.2
    have hpair : ({atIndex i,atIndex j}:Finset _) ∈ edges d (originalBlock F.root) :=
      Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff ..).mpr had,
        Finset.insert_subset_iff.mpr ⟨block i,Finset.singleton_subset_iff.mpr (block j)⟩⟩
    have he : ({atIndex i,atIndex j}:Finset _) ∈ boundaryPairs d (originalBlock F.root) := by
      by_contra hn
      apply hnone _ (ne_mem i) _ (ne_mem j)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hpair,hn⟩,?_⟩
      intro hf
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hf).2
      obtain ⟨hx',hxd⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_insert.mp hx' with rfl|hx'
      · exact (Finset.mem_sdiff.mp hxd).2 (shell i)
      · exact (Finset.mem_sdiff.mp hxd).2 ((Finset.mem_singleton.mp hx').symm ▸ shell j)
    rw [←hrim i,←hrim j] at he
    exact K9.NineShell.rim_step F.rim (hi.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := L.length_ge_three; omega) i).symm) he
  have hsurj := Geometry.FiniteComplex.FiniteDirectedCycles.cyclic_embedding_surjective L.length_ge_three rim hi
    (fun i => ((step i).imp Eq.symm Eq.symm))
  have card := Fintype.card_congr (Equiv.ofBijective rim ⟨hi,hsurj⟩)
  simp only [Fintype.card_fin] at card
  rw [←himage,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,card] at hsize
  exact (Nat.lt_irrefl _ hsize)

/-- When the two deep sites are nonadjacent, the two genuine six-neighbor
links both use the same unique shell chord. -/
theorem nonadjacent_shared_chord (h10 : F.rim.size=10) (h2 : (deepSites d).card=2)
    {a b : Fin n} (ha : a∈deepSites d) (hb : b∈deepSites d) (hne : a≠b) (hab : ¬ VoronoiAdjacent d a b)
    (h6 : ∀ x∈deepSites d,(neighbors d x).card=6) :
    ∃ e : Finset (Fin n), e.card=2 ∧
      DiskCovering.N28.Lower.B16.DeepCount.nonrim F \ DiskCovering.N28.Lower.B16.DeepCount.touching F={e} ∧ e⊆neighbors d a∩neighbors d b := by
  have hD := deep_pair h2 ha hb hne
  have shell {x y : Fin n} (hx : x∈deepSites d) (hde : deepSites d={x,y})
      (hxy : ¬ VoronoiAdjacent d x y) : neighbors d x⊆shellSites d := by
    intro z hz
    have had := mem_neighbors.mp hz
    by_contra hn
    have q := block_deep_neighbors F.root (deep_bypass F.diagram.normalized) (F.deep hx) (Finset.mem_sdiff.mp hx).2 had
    have hd : z∈deepSites d := Finset.mem_sdiff.mpr ⟨originalBlock_subset F.root q,hn⟩
    rw [hde] at hd
    rcases Finset.mem_insert.mp hd with eq|eq
    · exact had.1 eq.symm
    · exact hxy ((Finset.mem_singleton.mp eq) ▸ had)
  have hda : (neighbors d a).card<F.rim.size := by rw [h6 a ha,h10]; decide +kernel
  have hdb : (neighbors d b).card<F.rim.size := by rw [h6 b hb,h10]; decide +kernel
  obtain ⟨x,hx,y,hy,he⟩ := link_uses_shell_chord F ha (shell ha hD hab) hda
  obtain ⟨u,hu,v,hv,hf⟩ := link_uses_shell_chord F hb
    (shell hb (hD.trans (Finset.pair_comm a b)) (fun h => hab (reverse h))) hdb
  have empty : DiskCovering.N28.Lower.B16.DeepCount.double F=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp (DiskCovering.N28.Lower.B16.DeepCount.double_sub F h)
    have e_eq : e={a,b} := (Finset.eq_of_subset_of_card_le hsub (by rw [h2,hcard])).trans hD
    have hedge := (Finset.mem_sdiff.mp ((Finset.mem_filter.mp ((Finset.mem_filter.mp h).1)).1)).1
    rw [e_eq] at hedge
    exact hab ((pair_mem_voronoiEdges_iff ..).mp (Finset.mem_filter.mp hedge).1)
  let Chords := DiskCovering.N28.Lower.B16.DeepCount.nonrim F \ DiskCovering.N28.Lower.B16.DeepCount.touching F
  have small : Chords.card≤1 := by
    have hs := (shell_chord_bound F h10 h2 (fun i hi => (h6 i hi).ge)).1
    simpa only [empty,Finset.card_empty,add_zero] using hs
  have one : Chords=({{x,y}}:Finset (Finset (Fin n))) := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr he) (by rw [Finset.card_singleton]; exact small)).symm
  have same : ({x,y}:Finset (Fin n))={u,v} := Finset.card_le_one.mp small _ he _ hf
  refine ⟨{x,y},edge_card_two (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1,one,?_⟩
  have left : ({x,y}:Finset _)⊆neighbors d a :=
    Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
  have right : ({x,y}:Finset _)⊆neighbors d b := by
    rw [same]
    exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩
  exact fun _ h => Finset.mem_inter.mpr ⟨left h,right h⟩

end
end DiskCovering.N28.Lower.B16.K10.TenCore
