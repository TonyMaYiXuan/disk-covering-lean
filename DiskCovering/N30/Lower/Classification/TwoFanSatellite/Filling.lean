module

public import DiskCovering.N30.Lower.Classification.StrictCases
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSatellite
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CutBranchReplacement
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open scoped BigOperators Classical
noncomputable section

def Fills {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) : Prop :=
  ∀ cycle : Edge c → ZMod 2,
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle=0 →
    (∀ e : Edge c, ¬e.val⊆Q → cycle e=0) →
    ∃ a : VoronoiFace c → ZMod 2, (∑ f,a f • faceBoundary f)=cycle ∧
        ∀ f : VoronoiFace c, ¬f.val⊆Q → a f=0

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Deleting a single interior site preserves connectivity of the full
Voronoi graph. Paths here may pass through a boundary cell. -/
theorem punctured {s : Fin M.diagram.m} (hs : s∈interiorSites M.diagram.center) :
    Combinatorics.RootBlock.NonCut (VoronoiAdjacent M.diagram.center) s := by
  let R:=VoronoiAdjacent M.diagram.center
  apply Combinatorics.RootBlock.noncut_of_neighbor_paths R (fun i h => h.1 rfl)
    (fun _ _ h => SimpleGraph.Adj.symm (G:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph M.diagram.center) h)
  intro a b ha hb
  refine ⟨ha.1.symm,hb.1.symm,?_⟩
  exact actual_neighbor_link_reachable_map M.diagram.normalizedCover (mem_interiorSites.mp hs)
    (Combinatorics.RootBlock.edgeWithout R s) Subtype.val
    (fun x y h => ⟨x.property.1.symm,y.property.1.symm,(activeLink_edge_sites M.diagram.normalizedCover h).2.2⟩)
    ⟨a,ha⟩ ⟨b,hb⟩

/-- The original component of an outside vertex after deleting its separator
avoids the entire root block, and contains a real shell site. -/
theorem branch_exit {v : Fin M.diagram.m} (hv : v∈interiorSites M.diagram.center)
    (hout : v∉originalBlock M.root) :
    ∃ s, v∈branch M.diagram.center s v ∧
      (∀ j∈branch M.diagram.center s v,j∉originalBlock M.root) ∧
      ∃ x∈branch M.diagram.center s v,x∈shellSites M.diagram.center := by
  let D:=M.diagram
  let : NeZero D.m:=⟨D.positive.ne'⟩
  obtain ⟨s,hs,hS,sep⟩:=block_separator M.root M.at_origin (deep_bypass D.normalizedCover) hv hout
  let T:=branch D.center s v
  have hvne : v≠s:=fun e => hout (e.symm ▸ hs)
  have hsr : s≠M.root.val:=fun e => M.deep (e ▸ hS)
  have hvin : v∈T:=Finset.mem_filter.mpr ⟨hv,hvne,.refl⟩
  have avoids (x : Fin D.m) (hx : x∈T) : x∉originalBlock M.root := by
    intro hQ
    obtain ⟨hI,hxs,path⟩:=Finset.mem_filter.mp hx
    let a : InteriorVertex D.center:=⟨x,hI⟩
    let t : InteriorVertex D.center:=⟨s,originalBlock_subset M.root hs⟩
    have hav:=(Combinatorics.RootBlock.mem_block (adj D.center)).mp ((mem_originalBlock M.root a).mp hQ)
    have rev:=(hav.2 t (fun e => hsr (congrArg Subtype.val e))
      (fun e => hxs (congrArg Subtype.val e).symm)).symm _ (adj_symm D.center)
    have trace:=Combinatorics.RootBlock.reachable_map (Combinatorics.RootBlock.edgeWithout (adj D.center) t)
      (DiskCovering.Geometry.CentralPatch.CutBranchReplacement.edgeWithout D.center s) Subtype.val
      (fun u w h => show DiskCovering.Geometry.CentralPatch.CutBranchReplacement.edgeWithout D.center s u.val w.val from
        ⟨u.property,w.property,fun e => h.1 (Subtype.ext e),fun e => h.2.1 (Subtype.ext e),h.2.2⟩)
      rev.2.2
    exact sep (path.trans trace)
  refine ⟨s,hvin,avoids,?_⟩
  by_contra! hn
  have walk:=voronoiDualGraph_reachable D.center D.prepared.normalized v M.root.val
  have route:=(punctured M (originalBlock_subset M.root hs)) v M.root.val hvne hsr.symm walk
  have stays {w : Fin D.m} (p : Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout
      (VoronoiAdjacent D.center) s) v w) : w∈T := by
    induction p with
    | refl => exact hvin
    | @tail u w p h ih =>
      have hw:=deep_neighbor_interior (branch_subset D.center s v ih) (hn u ih) h.2.2
      by_contra out
      exact h.2.1 (branch_cut ih hw out h.2.2)
  exact avoids _ (stays route.2.2) (origin_mem M.root)

theorem fills : Fills M.diagram.center (originalBlock M.root) := by
  let D:=M.diagram
  let c:=D.center
  let Q:=originalBlock M.root
  intro cycle closed support
  obtain ⟨a,ha,_⟩:=existsUnique_actual_filling D.normalizedCover cycle closed
  have zero (v : Fin D.m) (hv : v∉Q) (e : Edge c) (hve : v∈e.val) : edgeCoefficient a e=0 := by
    rw [edgeCoefficient_of_filling a cycle ha]
    exact support e (fun he=>hv (he hve))
  let Z (v : Fin D.m):=∀ f : VoronoiFace c,v∈f.val → a f=0
  have boundary (v : Fin D.m) (h : v∈unitBoundaryCells c) : Z v :=
    boundary_site_faces_zero D.normalizedCover a v h (zero v
      (fun hQ => (mem_interiorSites.mp (originalBlock_subset M.root hQ)) h))
  have step {v w : Fin D.m} (hI : v∈interiorSites c) (hv : v∉Q)
      (hvw : VoronoiAdjacent c v w) (hw : Z w) : Z v := by
    obtain ⟨f,hvf,hwf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover
      (mem_interiorSites.mp hI) (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hvw)
    exact incident_faces_zero_of_one_zero D.normalizedCover a v (zero v hv) f hvf (hw f hwf)
  refine ⟨a,ha,?_⟩
  intro f hf
  obtain ⟨v,hvf,hv⟩ : ∃ v∈f.val,v∉Q := by by_contra! h; exact hf h
  by_cases hO : v∈unitBoundaryCells c
  · exact boundary v hO f hvf
  have hI:=mem_interiorSites.mpr hO
  obtain ⟨s,hin,hout,x,hx,hS⟩:=branch_exit M hI hv
  let T:=branch c s v
  have along {w : Fin D.m} (p : Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CutBranchReplacement.edgeWithout c s) v w) :
      w∈T ∧ (Z w → Z v) := by
    induction p with
    | refl => exact ⟨hin,id⟩
    | @tail u w p h ih =>
      refine ⟨Finset.mem_filter.mpr ⟨h.2.1,h.2.2.2.1,p.tail h⟩,?_⟩
      intro hw
      exact ih.2 (step h.1 (hout _ ih.1) h.2.2.2.2 hw)
  obtain ⟨o,ho,hxo⟩:=(Finset.mem_filter.mp hS).2
  have zx:=step (branch_subset c s v hx) (hout _ hx) hxo (boundary o ho)
  exact (along (Finset.mem_filter.mp hx).2.2).2 zx f hvf

end
end DiskCovering.N30.Lower.Classification.TwoFanSatellite
