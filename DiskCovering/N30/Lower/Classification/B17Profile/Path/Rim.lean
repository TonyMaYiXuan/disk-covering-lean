module

public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Price

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity chord_of_pair layer one_face sector shellTriangles two_iff_rim)
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem third (hall : originalBlock M.root=interiorSites M.diagram.center)
    (free : shellTriangles M.diagram=∅) (i : Fin P.size) :
    ∃ z∈deepSites M.diagram.center,(P.insideFace i).val={P.vertex i,P.vertex (finRotate P.size i),z} := by
  let D:=M.diagram
  let f:=P.insideFace i
  obtain ⟨z,zf,af,bf,ab,bz,az,_⟩:=directed_edge_owners D.normalizedCover f (P.inside_edge i)
  have labels:=face_vertices_of_three D.normalizedCover f ab az bz af bf zf
  refine ⟨z,Finset.mem_sdiff.mpr ⟨hall ▸ P.inside_subset i zf,?_⟩,labels⟩
  intro hs
  have incl : f.val⊆shellSites D.center:=by
    rw [labels]
    exact Finset.insert_subset (Finset.mem_inter.mp (P.vertex_mem i)).2 (Finset.insert_subset
      (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).2 (Finset.singleton_subset_iff.mpr hs))
  exact Finset.notMem_empty f (free ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,incl⟩ : f∈shellTriangles D))

theorem inside_injective_of_thirds
    (apices : ∀i,∃z∈deepSites M.diagram.center,(P.insideFace i).val={P.vertex i,P.vertex (finRotate P.size i),z}) :
    Function.Injective P.insideFace := by
  have inner (i : Fin P.size) : (P.insideFace i).val∩shellSites M.diagram.center=
      {P.vertex i,P.vertex (finRotate P.size i)}:=by
    obtain ⟨z,deep,e⟩:=apices i
    have dn:=(Finset.mem_sdiff.mp deep).2
    have sh:=(Finset.mem_inter.mp (P.vertex_mem i)).2
    have sh':=(Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).2
    rw [e]; ext u
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨a,s⟩
      rcases a with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (dn s)
    · rintro (rfl|rfl) <;> simp_all
  intro i j h
  have pair:=(inner i).symm.trans ((congrArg (fun f : M.diagram.Face=>f.val∩shellSites M.diagram.center) h).trans (inner j))
  have a : P.vertex i∈({P.vertex j,P.vertex (finRotate P.size j)} : Finset _):=by rw [←pair]; simp
  have b : P.vertex (finRotate P.size i)∈({P.vertex j,P.vertex (finRotate P.size j)} : Finset _):=by rw [←pair]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at a b
  rcases a with l|l
  · exact P.vertex.injective l
  rcases b with r|r
  · have side:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P i
    rw [l,r] at side
    exact False.elim (rim_no_reverse (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P j) side)
  · exact (finRotate P.size).injective (P.vertex.injective r)

theorem inside_injective (hall : originalBlock M.root=interiorSites M.diagram.center)
    (free : shellTriangles M.diagram=∅) : Function.Injective P.insideFace := by
  exact inside_injective_of_thirds M P (third M P hall free)

theorem outer_image (hall : originalBlock M.root=interiorSites M.diagram.center) :
    Finset.univ.image P.outsideFace=layer M.diagram (originalBlock M.root) 2 := by
  ext f
  simp only [Finset.mem_image,Finset.mem_univ,true_and,layer,Finset.mem_filter]
  simpa only [true_and,eq_comm] using (two_iff_rim M P hall f).symm

theorem rim_price_at_angles (p q C : ℝ) (mixed : ∀ d : ℝ,0≤d → d≤1 →
      chordCapacity q d+chordCapacity (-p) d≤C) (hall : originalBlock M.root=interiorSites M.diagram.center)
    (free : shellTriangles M.diagram=∅) (i : Fin P.size) :
    let D:=M.diagram
    let deep:=deepSites D.center
    let outer:=Finset.univ\originalBlock M.root
    let f:=P.insideFace i
    let g:=P.outsideFace i
    DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius+q*sector D deep f+
      (DiskCovering.N30.Lower.B16.StarFaceGeometry.area g upperRadius-p*sector D outer g)≤C := by
  let D:=M.diagram
  let a:=P.vertex i
  let b:=P.vertex (finRotate P.size i)
  let f:=P.insideFace i
  let g:=P.outsideFace i
  let O:=Finset.univ\originalBlock M.root
  obtain ⟨z,hz,inner⟩:=third M P hall free i
  have aq:=(Finset.mem_inter.mp (P.vertex_mem i)).1
  have bq:=(Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).1
  have ashell:=(Finset.mem_inter.mp (P.vertex_mem i)).2
  have bshell:=(Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).2
  have ad : a∉deepSites D.center:=fun h=>(Finset.mem_sdiff.mp h).2 ashell
  have bd : b∉deepSites D.center:=fun h=>(Finset.mem_sdiff.mp h).2 bshell
  have ao : a∉O:=fun h=>(Finset.mem_sdiff.mp h).2 aq
  have bo : b∉O:=fun h=>(Finset.mem_sdiff.mp h).2 bq
  have oo : P.support i∈O:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>
    (mem_interiorSites.mp (originalBlock_subset M.root h)) (P.support_outer i)⟩
  have ic : f.val∩deepSites D.center={z}:=by
    rw [inner]; ext p
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,d⟩; exact (h.resolve_left (fun e=>by dsimp only [a] at ad; exact ad (e ▸ d))).resolve_left (fun e=>by dsimp only [b] at bd; exact bd (e ▸ d))
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl),hz⟩
  have oc : g.val∩O={P.support i}:=by
    rw [P.outside_vertices i]; ext p
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,d⟩; exact (h.resolve_left (fun e=>by dsimp only [a] at ao; exact ao (e ▸ d))).resolve_left (fun e=>by dsimp only [b] at bo; exact bo (e ▸ d))
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl),oo⟩
  have fc : (f.val∩deepSites D.center).card=1:=by rw [ic,Finset.card_singleton]
  have gc : (g.val∩O).card=1:=by rw [oc,Finset.card_singleton]
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have s:=one_face D q ur hU.le (f:=f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fc⟩)
  have t:=one_face D (-p) ur hU.le (f:=g) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gc⟩)
  have ab:=P.consecutive_ne D.normalizedCover i
  have af : a∈f.val:=by rw [inner]; simp [a]
  have bf : b∈f.val:=by rw [inner]; simp [b]
  have ag : a∈g.val:=by rw [P.outside_vertices]; simp [a]
  have bg : b∈g.val:=by rw [P.outside_vertices]; simp [b]
  rw [chord_of_pair D fc ab af bf ad bd] at s
  rw [chord_of_pair D gc ab ag bg ao bo] at t
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f bf) (D.witness_rods f af)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at rod
  have cap:=mixed (length (vsub (D.center b) (D.center a))/(2*upperRadius)) (div_nonneg (length_nonneg _) (by linarith only [ur]))
    ((div_le_one (by linarith only [ur])).mpr (by linarith only [hU,rod]))
  dsimp only
  linarith only [cap,s,t]

theorem rim_price_at (q C : ℝ) (mixed : ∀ d : ℝ,0≤d → d≤1 →
      chordCapacity q d+chordCapacity (-(1/2)) d≤C) (hall : originalBlock M.root=interiorSites M.diagram.center)
    (free : shellTriangles M.diagram=∅) (i : Fin P.size) :
    let D:=M.diagram
    let deep:=deepSites D.center
    let outer:=Finset.univ\originalBlock M.root
    let f:=P.insideFace i
    let g:=P.outsideFace i
    DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius+q*sector D deep f+
      (DiskCovering.N30.Lower.B16.StarFaceGeometry.area g upperRadius-(1/2)*sector D outer g)≤C :=
  rim_price_at_angles M P (1/2) q C mixed hall free i

theorem pair_price (hall : originalBlock M.root=interiorSites M.diagram.center)
    (free : shellTriangles M.diagram=∅) (i : Fin P.size) :
    let D:=M.diagram
    let deep:=deepSites D.center
    let outer:=Finset.univ\originalBlock M.root
    let f:=P.insideFace i
    let g:=P.outsideFace i
    DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius+(3/5)*sector D deep f+
      (DiskCovering.N30.Lower.B16.StarFaceGeometry.area g upperRadius-(1/2)*sector D outer g)≤2.706 :=
  rim_price_at M P (3/5) 2.706 (fun _ a b=>paired a b) hall free i

end
end DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile
