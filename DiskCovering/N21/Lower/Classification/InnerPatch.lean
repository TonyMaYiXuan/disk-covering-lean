module

public import DiskCovering.N21.Lower.Classification.InnerSkeleton
public import DiskCovering.Geometry.CentralPatch.CentralPatchRimCycle

@[expose] public section

/-!
Completeness of the actual all-interior face boundary.  Connected original
links propagate the nonzero F₂ filling coefficient of the selected cycle
to every actual III face.  Thus no second boundary component, detached
inner face family, or unrecorded inner label is supplied as an assumption.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length)
open Geometry.Rod (orient)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.CentralPatch.CentralPatchLink Geometry.CentralPatch.CentralBarrier
open Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

theorem mem_IIIfaces_iff_subset (f : D.Face) :
    f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ↔ f.val⊆D.interiorSites := by
  constructor
  · intro hf i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mp hf i hi⟩
  · intro hf
    apply ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mpr
    intro i hi
    exact (Finset.mem_sdiff.mp (hf hi)).2

theorem III_faces_eq_patch : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)=Geometry.CentralPatch.CentralPatchBoundary.faces D.center D.interiorSites := by
  ext f
  simp only [Geometry.CentralPatch.CentralPatchBoundary.faces,Finset.mem_filter,Finset.mem_univ,true_and]
  exact D.mem_IIIfaces_iff_subset f

theorem positive_edges_eq (f : D.Face) :
    f.positiveEdges=directedEdges (positiveTriangle f) := by
  unfold Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges Geometry.UnitDiskVoronoi.VoronoiFace.positiveSecond
    Geometry.UnitDiskVoronoi.VoronoiFace.positiveThird positiveTriangle
  change ({(f.labels 0,if 0<orient (D.center (f.labels 0))
        (D.center (f.labels 1)) (D.center (f.labels 2)) then f.labels 1 else f.labels 2),
      (if 0<orient (D.center (f.labels 0)) (D.center (f.labels 1))
        (D.center (f.labels 2)) then f.labels 1 else f.labels 2,
       if 0<orient (D.center (f.labels 0)) (D.center (f.labels 1))
        (D.center (f.labels 2)) then f.labels 2 else f.labels 1),
      (if 0<orient (D.center (f.labels 0)) (D.center (f.labels 1))
        (D.center (f.labels 2)) then f.labels 2 else f.labels 1,f.labels 0)} :
      Finset (Fin D.m×Fin D.m)) = _
  split_ifs <;> rfl

theorem III_boundary_eq_rim : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D)=rim D.center D.interiorSites := by
  unfold Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary actualDirectedBoundary actualDirectedEdges
    rim Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges
  rw [D.III_faces_eq_patch]
  have hedges : (Geometry.CentralPatch.CentralPatchBoundary.faces D.center D.interiorSites).biUnion
      (fun f : D.Face => f.positiveEdges) =
      (Geometry.CentralPatch.CentralPatchBoundary.faces D.center D.interiorSites).biUnion
        (fun f : D.Face => directedEdges (positiveTriangle f)) := by
    apply Finset.biUnion_congr rfl
    intro f _
    exact D.positive_edges_eq f
  rw [hedges]

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

def patchCycle : SimpleCycle (rim D.center D.interiorSites) where
  length:=C.cycle.length
  length_pos:=C.cycle.length_pos
  vertex:=C.cycle.vertex
  vertex_injective:=C.cycle.vertex_injective
  edge_mem:=by intro i; rw [← D.III_boundary_eq_rim]; exact C.cycle.edge_mem i

namespace InnerSkeleton

variable {C} (S : C.InnerSkeleton)
variable (hsize : C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8)

include S hsize in
theorem incident_face_property (P : D.Face→Prop)
    (hpair : ∀ f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D), ∀ g∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D),
      ∀ v a : Fin D.m, v≠a → v∈f.val → a∈f.val → v∈g.val → a∈g.val → P f → P g)
    {v : Fin D.m} (hv : v∈D.interiorSites)
    (f g : D.Face) (hf : f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) (hg : g∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D))
    (hvf : v∈f.val) (hvg : v∈g.val) (hPf : P f) : P g := by
  obtain ⟨a,haf,hav,_⟩ := face_exists_third_label f v v
  obtain ⟨b,hbg,hbv,_⟩ := face_exists_third_label g v v
  have hva : VoronoiAdjacent D.center v a :=
    ⟨hav.symm,D.witness f,D.witness_nearest f hvf,D.witness_nearest f haf⟩
  have hvb : VoronoiAdjacent D.center v b :=
    ⟨hbv.symm,D.witness g,D.witness_nearest g hvg,D.witness_nearest g hbg⟩
  obtain ⟨p⟩ := S.inner_link_reachable hsize hv
    ((D.mem_IIIfaces_iff_subset f).mp hf haf)
    ((D.mem_IIIfaces_iff_subset g).mp hg hbg) hva hvb
  have along : ∀ {a b : Fin D.m}, (link D.center D.interiorSites v).Walk a b →
      v≠a → ∀ f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D), v∈f.val → a∈f.val →
        ∀ g∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D), v∈g.val → b∈g.val → P f → P g := by
    intro a b q
    induction q with
    | @nil u =>
      intro hva f hf hvf haf g hg hvg hag hPf
      exact hpair f hf g hg v u hva hvf haf hvg hag hPf
    | @cons a t b hat q ih =>
      intro hva f hf hvf haf g hg hvg hbg hPf
      obtain ⟨_,_,htv,k,hvk,hak,htk,hkI⟩ := hat
      have hk : k∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := (D.mem_IIIfaces_iff_subset k).mpr hkI
      have hPk : P k := hpair f hf k hk v a hva hvf haf hvk hak hPf
      exact ih htv.symm k hk hvk htk g hg hvg hbg hPk
  exact along p hav.symm f hf hvf haf g hg hvg hbg hPf

include S hsize in
theorem all_face_property (P : D.Face→Prop)
    (hpair : ∀ f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D), ∀ g∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D),
      ∀ v a : Fin D.m, v≠a → v∈f.val → a∈f.val → v∈g.val → a∈g.val → P f → P g)
    (f g : D.Face) (hf : f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) (hg : g∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) (hPf : P f) : P g := by
  obtain ⟨p,hp⟩ := S.connected_walk hsize
    ((D.mem_IIIfaces_iff_subset f).mp hf (f.labels_mem 0))
    ((D.mem_IIIfaces_iff_subset g).mp hg (g.labels_mem 0))
  have along : ∀ {x y : Fin D.m}, (q : (siteGraph D.center).Walk x y) →
      (∀ z∈q.support,z∈D.interiorSites) →
      ∀ f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D), x∈f.val → ∀ g∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D), y∈g.val → P f → P g := by
    intro x y q
    induction q with
    | @nil u =>
      intro hq f hf huf g hg hug hPf
      exact S.incident_face_property hsize P hpair (hq u (by simp))
        f g hf hg huf hug hPf
    | @cons x t y hxt q ih =>
      intro hq f hf hxf g hg hyg hPf
      have hxI := hq x (by simp)
      have htI := hq t (by simp)
      obtain ⟨k,hxk,htk,hk⟩ := S.inner_edge_has_face hsize hxI htI hxt
      have hPk : P k := S.incident_face_property hsize P hpair hxI
        f k hf hk hxf hxk hPf
      apply ih (fun z hz=>hq z (by simp [hz])) k hk htk g hg hyg hPk
  exact along p hp f hf (f.labels_mem 0) g hg (g.labels_mem 0) hPf

include S hsize in
/-- The full actual III family has precisely the selected supported cycle
as its reduced boundary.  The F₂ coefficients are constructed from the
original cover and then propagated through the actual inner links. -/
theorem patch_complete : rim D.center D.interiorSites=C.patchCycle.edges := by
  let Q := D.interiorSites
  let h := D.normalizedCover
  let CC := C.patchCycle
  have hQI : Q⊆Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by intro i hi; exact hi
  have hdeep : deepSites D.center⊆Q := by intro i hi; exact (Finset.mem_sdiff.mp hi).1
  obtain ⟨a,hfill,ha⟩ := exists_patch_filling h Q hQI hdeep
    (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h CC) (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_closed h CC) (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_support h CC)
  have hpair : ∀ f : D.Face, f.val⊆Q → ∀ g : D.Face, g.val⊆Q →
      ∀ x y : Fin D.m, x≠y → x∈f.val → y∈f.val → x∈g.val → y∈g.val →
        a f≠0 → a g≠0 := by
    intro f hfQ g hgQ x y hxy hxf hyf hxg hyg hfn
    by_cases hfg : f=g
    · simpa [hfg] using hfn
    have hadj : VoronoiAdjacent D.center x y :=
      ⟨hxy,D.witness f,D.witness_nearest f hxf,D.witness_nearest f hyf⟩
    let e : Edge D.center := edgeOfAdjacent hadj
    have hcycle0 : Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h CC e=0 := by
      by_contra hn
      obtain ⟨i,hi⟩ := Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_nonzero h CC e hn
      have he := edge_eq_or_swap (rim_endpoints h (CC.edge_mem i)).2.2 hadj hi
      have hrim : (x,y)∈rim D.center Q ∨ (y,x)∈rim D.center Q := by
        rcases he with ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact Or.inl (by simpa only [hx,hy] using CC.edge_mem i)
        · exact Or.inr (by simpa only [hx,hy] using CC.edge_mem i)
      have hone := (pair_card_one_iff_rim h hxy).mpr hrim
      have hsub : ({f,g} : Finset D.Face)⊆pairFaces D.center Q x y := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_pairFaces.mpr ⟨hfQ,hxf,hyf⟩
        · have heq := Finset.mem_singleton.mp hk
          subst k
          exact mem_pairFaces.mpr ⟨hgQ,hxg,hyg⟩
      have htwo := Finset.card_le_card hsub
      have hcard : ({f,g} : Finset D.Face).card=2 := by simp [hfg]
      rw [hcard,hone] at htwo
      omega
    have he0 : edgeCoefficient a e=0 := by
      rw [edgeCoefficient_of_filling a (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h CC) hfill,hcycle0]
    exact nonzero_across_edge h a e he0
      (by simp [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff,hxf,hyf])
      (by simp [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff,hxg,hyg]) hfn
  let i0 : Fin CC.length := ⟨0,CC.length_pos⟩
  obtain ⟨f0,hf0Q,hf0edge⟩ := rim_inside_face (CC.edge_mem i0)
  obtain ⟨_,_,hx0,hy0,_,_⟩ := directed_edge_owners h f0 hf0edge
  have hf0pair : f0∈pairFaces D.center Q (CC.vertex i0)
      (CC.vertex (finRotate CC.length i0)) := mem_pairFaces.mpr ⟨hf0Q,hx0,hy0⟩
  have hf0coeff := rim_edge_coefficient h Q a ha
    (rim_endpoints h (CC.edge_mem i0)).2.2 (CC.edge_mem i0) f0 hf0pair
  have hf0nonzero : a f0≠0 := by
    have he := edgeCoefficient_of_filling a (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h CC) hfill (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge h CC i0)
    rw [Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_at_edge] at he
    change edgeCoefficient a (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge h CC i0)=a f0 at hf0coeff
    rw [hf0coeff] at he
    rw [he]
    norm_num
  have hall (f : D.Face) (hfQ : f.val⊆Q) : a f≠0 :=
    S.all_face_property hsize (fun f=>a f≠0)
      (fun f hf g hg x y hxy hxf hyf hxg hyg hfn =>
        hpair f ((D.mem_IIIfaces_iff_subset f).mp hf)
          g ((D.mem_IIIfaces_iff_subset g).mp hg) x y hxy hxf hyf hxg hyg hfn)
      f0 f ((D.mem_IIIfaces_iff_subset f0).mpr hf0Q)
      ((D.mem_IIIfaces_iff_subset f).mpr hfQ) hf0nonzero
  apply Finset.Subset.antisymm ?_ CC.edges_subset
  rintro ⟨x,y⟩ hxy
  obtain ⟨f,hfQ,hfe⟩ := rim_inside_face hxy
  obtain ⟨_,_,hxf,hyf,_,_⟩ := directed_edge_owners h f hfe
  let e : Edge D.center := edgeOfAdjacent (rim_endpoints h hxy).2.2
  have hecoeff := rim_edge_coefficient h Q a ha (rim_endpoints h hxy).2.2 hxy f
    (mem_pairFaces.mpr ⟨hfQ,hxf,hyf⟩)
  have hchain : Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h CC e≠0 := by
    rw [← edgeCoefficient_of_filling a (Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h CC) hfill,hecoeff]
    exact hall f hfQ
  obtain ⟨i,hi⟩ := Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_nonzero h CC e hchain
  have horder := rim_order_of_edge_eq h (CC.edge_mem i) hxy hi
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext horder.1 horder.2⟩

end InnerSkeleton

theorem inner_patch_complete (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D)=C.cycle.edges := by
  obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
  calc
    (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) = rim D.center D.interiorSites := D.III_boundary_eq_rim
    _ = C.patchCycle.edges := S.patch_complete hsize
    _ = C.cycle.edges := by
      dsimp only [Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle.edges, patchCycle]

include C in
/-- Useful independently of a chosen combinatorial description: every
physical adjacency between inner labels is supported by a real III face. -/
theorem actual_inner_edge_has_face (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    {v a : Fin D.m} (hv : v∈D.interiorSites) (ha : a∈D.interiorSites)
    (hva : VoronoiAdjacent D.center v a) :
    ∃ f : D.Face, v∈f.val ∧ a∈f.val ∧ f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
  obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
  exact S.inner_edge_has_face hsize hv ha hva

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
