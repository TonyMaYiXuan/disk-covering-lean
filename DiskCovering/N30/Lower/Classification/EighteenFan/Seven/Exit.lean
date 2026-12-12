module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Seven.Physical
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Seven.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Seven
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem positions : ∀ a : I→Bool,7≤(Finset.univ.filter fun i=>a i=true).card →
    ∃ k : I,∃ d : Kind,∀ j : I,live d j → a (k+j)=true := by native_decide

/-- The original inward DSS face on every occupied adjacent shell pair,
together with its two boundary rods, forbids seven distinct shell neighbors. -/
theorem shell_count (hk : P.size=9) (hb : M.diagram.B≤18)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (v : Fin M.diagram.m) (deep : v∈deepSites M.diagram.center) :
    (neighbors M.diagram.center v∩shellSites M.diagram.center).card≤6 := by
  classical
  let D:=M.diagram
  let s:=fun i : I=>P.vertex (i.cast hk.symm)
  let a:=fun i=>decide (VoronoiAdjacent D.center v (s i))
  let A:=Finset.univ.filter (fun i=>a i=true)
  have e : A.image s=neighbors D.center v∩shellSites D.center:=by
    ext j
    constructor
    · intro hj;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
      exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (of_decide_eq_true (Finset.mem_filter.mp hi).2),
        (Finset.mem_inter.mp (P.vertex_mem _)).2⟩
    · intro h
      obtain ⟨neigh,sh⟩:=Finset.mem_inter.mp h
      have pair : j∈originalBlock M.root∩shellSites D.center:=Finset.mem_inter.mpr ⟨whole.symm ▸ (Finset.mem_filter.mp sh).1,sh⟩
      rw [←P.vertex_image] at pair
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp pair
      let k:=i.cast hk
      have eq : s k=P.vertex i:=congrArg P.vertex (Fin.ext rfl)
      refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,eq⟩
      change decide (VoronoiAdjacent D.center v (s k))=true
      rw [eq];exact decide_eq_true (mem_neighbors.mp neigh)
  by_contra! large
  have plenty : 7≤A.card:=by
    have card : (A.image s).card≤A.card:=Finset.card_image_le
    dsimp only [D] at e
    rw [e] at card;omega
  obtain ⟨k,d,packed⟩:=positions a plenty
  apply excluded M P hk (k.cast hk.symm) d v hb whole deep
  intro i hi
  have h:=of_decide_eq_true (packed i hi)
  simpa [s,vertex,index] using h

/-- In the twelve-site B18 core the deep graph has exactly three sites.
Every original deep star therefore has at most eight neighbors. -/
theorem deep_degree (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (v : Fin M.diagram.m) (deep : v∈deepSites M.diagram.center) : (neighbors M.diagram.center v).card≤8 := by
  let D:=M.diagram
  have ring:=shell_count M P hk hb.le whole v deep
  classical
  have sub : shellSites D.center⊆interiorSites D.center:=fun _ h=>(Finset.mem_filter.mp h).1
  have size:=P.size_eq_shell_card
  rw [congrArg (fun S=>(S∩shellSites M.diagram.center).card) whole] at size
  dsimp only [D] at sub
  rw [Finset.inter_eq_right.mpr sub] at size
  have total:=owner_partition D
  have nD : (deepSites D.center).card=3:=by
    dsimp only [D] at total size ⊢
    rw [deepSites,Finset.card_sdiff_of_subset sub]
    omega
  have cut : neighbors D.center v\shellSites D.center⊆(deepSites D.center).erase v:=by
    intro u hu;obtain ⟨adj,off⟩:=Finset.mem_sdiff.mp hu
    have side:=mem_neighbors.mp adj
    refine Finset.mem_erase.mpr ⟨side.1.symm,Finset.mem_sdiff.mpr ⟨?_,off⟩⟩
    exact deep_neighbor_interior (Finset.mem_sdiff.mp deep).1 (Finset.mem_sdiff.mp deep).2 side
  have c:=Finset.card_le_card cut
  rw [Finset.card_erase_of_mem deep,nD] at c
  have account:=Finset.card_sdiff_add_card_inter (neighbors D.center v) (shellSites D.center)
  dsimp only [D] at *
  omega

/-- This removes all three possible splits of the DSS distribution (2,5,2),
for either number of outer ears and every receiving word. -/
theorem no_two_fours (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites M.diagram.center={x,y,z})
    (left : (neighbors M.diagram.center x).card≤4) (right : (neighbors M.diagram.center z).card≤4) : False := by
  have mid:=deep_degree M P hk hb hn whole y (by rw [deep];simp)
  rcases DiskCovering.N30.Lower.Classification.EighteenEar.graph M P hn hb hk whole xy xz yz deep with ⟨_,sum⟩|⟨_,sum,_⟩ <;> omega

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Seven
