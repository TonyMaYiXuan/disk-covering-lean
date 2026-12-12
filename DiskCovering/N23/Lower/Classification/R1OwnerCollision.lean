module

public import DiskCovering.N23.Lower.Classification.R1EarTriangles
public import DiskCovering.N23.Lower.Classification.FanZeros

@[expose] public section

/-! A selected owner is the same physical outer center at every
occurrence. It cannot touch both ends of a P chord: the resulting actual
outer triangle would be a third face at an edge already having two central
faces. This rules out collisions across an entire patch chord before any
continuous capacity relaxation. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical BigOperators
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem face_adjacent (f : D.Face) {a b : Fin D.m} (hab : a≠b)
    (ha : a∈f.val) (hb : b∈f.val) : VoronoiAdjacent D.center a b :=
  ⟨hab,D.witness f,D.witness_nearest f ha,D.witness_nearest f hb⟩

theorem patch_no_outer_common_neighbor (f : PatchFace D S) {o : Fin D.m}
    (ho : o∈unitBoundaryCells D.center)
    (ha : VoronoiAdjacent D.center (other f.val 0) o)
    (hb : VoronoiAdjacent D.center (other f.val 1) o) : False := by
  have hab := face_adjacent D f.val.val (other_distinct f.val)
    (other_mem f.val 0) (other_mem f.val 1)
  obtain ⟨g,hg⟩ := D.three_cycle_is_face hab hb (voronoiDualGraph_symmetric D.center ha)
  let P := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center D.centralBlock (other f.val 0) (other f.val 1)
  let G := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center Finset.univ (other f.val 0) (other f.val 1)
  have hsub : P⊆G := by
    intro k hk
    have h := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mp hk
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨Finset.subset_univ _,h.2⟩
  have hcP : P.card=2 := patch_opposite_pair_card D S f
  have hcG : G.card≤2 := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two D.normalizedCover
    Finset.univ (other_distinct f.val)
  have he : P=G := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hgm : g∈G := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
    ⟨Finset.subset_univ _,by rw [hg];simp,by rw [hg];simp⟩
  have hgP : g∈P := by rw [he];exact hgm
  have hoQ := (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mp hgP).1
    (show o∈g.val by rw [hg];simp)
  exact (mem_interiorSites.mp (D.centralBlock_interior hoQ)) ho

theorem port_owner_adjacent (hz : ShellNeighbors D S) (f : Face D S) (j : Fin 2) :
    VoronoiAdjacent D.center (other f j)
      (D.boundary.owner (D.supportOwner (portEdge D S hz f j))) := by
  let i := portEdge D S hz f j
  let o := D.boundary.owner (D.supportOwner i)
  have ho : o∈unitBoundaryCells D.center := D.boundary.owner_boundary (D.supportOwner i)
  have hi : other f j∈D.centralBlock := (Finset.mem_inter.mp (endpoint_shell D S hz f j)).1
  have hne : other f j≠o := by
    intro he
    exact (mem_interiorSites.mp (D.centralBlock_interior hi)) (he.symm ▸ ho)
  apply face_adjacent D (D.centralBoundary.outsideFace i) hne
  · rw [D.support_face_vertices]
    rcases port_incident D S hz f j with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h)))
  · rw [D.support_face_vertices]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))

/-- The two terminal owners of one actual patch are always distinct.
This uses no full-support injectivity assertion for eight shallow sites. -/
theorem patch_terminal_owners_ne (hz : ShellNeighbors D S) (f : PatchFace D S) :
    chargeOwner D S hz (.inr (f,0))≠chargeOwner D S hz (.inr (f,1)) := by
  intro he
  apply patch_no_outer_common_neighbor D S f
    (D.boundary.owner_boundary (chargeOwner D S hz (.inr (f,0))))
    (port_owner_adjacent D S hz f.val 0)
  rw [he]
  exact port_owner_adjacent D S hz f.val 1

theorem patch_terminal_owner_injective (hz : ShellNeighbors D S) (f : PatchFace D S) :
    Function.Injective (fun j : Fin 2 => chargeOwner D S hz (.inr (f,j))) := by
  intro j k he
  fin_cases j <;> fin_cases k
  · rfl
  · exact (patch_terminal_owners_ne D S hz f he).elim
  · exact (patch_terminal_owners_ne D S hz f he.symm).elim
  · rfl

def chargeVertices : Charge D S→Finset (Fin D.m)
  | .inl f => {other f.val 0,other f.val 1}
  | .inr p => {other p.1.val p.2}

theorem charge_vertex_owner_adjacent (hz : ShellNeighbors D S) (c : Charge D S)
    {v : Fin D.m} (hv : v∈chargeVertices D S c) :
    VoronoiAdjacent D.center v (D.boundary.owner (chargeOwner D S hz c)) := by
  rcases c with f | ⟨f,j⟩
  · rcases (show v=other f.val 0 ∨ v=other f.val 1 by simpa [chargeVertices] using hv) with rfl | rfl
    · simpa only [chargeOwner,chargeEdge,normal_portEdge D S hz f.val f.property 0] using
        port_owner_adjacent D S hz f.val 0
    · simpa only [chargeOwner,chargeEdge,normal_portEdge D S hz f.val f.property 1] using
        port_owner_adjacent D S hz f.val 1
  · have he : v=other f.val j := by simpa only [chargeVertices,Finset.mem_singleton] using hv
    subst v
    exact port_owner_adjacent D S hz f.val j

/-- In one physical owner group the touched root spokes cannot contain
both ends of any patch chord, even when the occurrences are in other
normal or patch faces. -/
theorem same_owner_cannot_cross_patch (hz : ShellNeighbors D S) (c d : Charge D S)
    (howner : chargeOwner D S hz c=chargeOwner D S hz d) (f : PatchFace D S)
    (hc : other f.val 0∈chargeVertices D S c)
    (hd : other f.val 1∈chargeVertices D S d) : False := by
  apply patch_no_outer_common_neighbor D S f
    (D.boundary.owner_boundary (chargeOwner D S hz c))
    (charge_vertex_owner_adjacent D S hz c hc)
  rw [howner]
  exact charge_vertex_owner_adjacent D S hz d hd

/-- With no outer cap, two positive following fans have different first
original outer edges. Thus equal supports force one following fan to be
zero; this is a local use of the complete fan-position bijection. -/
theorem support_equal_after_positive_fans (hq : D.outsideCentral.card=0)
    (hc : D.capCount=0) (i j : Fin D.centralBoundary.size)
    (hi : 0<D.fanLength (finRotate D.centralBoundary.size i))
    (hj : 0<D.fanLength (finRotate D.centralBoundary.size j))
    (he : D.supportOwner i=D.supportOwner j) : i=j := by
  let ni := finRotate D.centralBoundary.size i
  let nj := finRotate D.centralBoundary.size j
  let ki : Fin (D.fanLength ni) := ⟨0,hi⟩
  let kj : Fin (D.fanLength nj) := ⟨0,hj⟩
  have he' : D.fanPosition hq ⟨ni,ki⟩=D.fanPosition hq ⟨nj,kj⟩ := by
    change D.fanOwner hq ni ki.castSucc=D.fanOwner hq nj kj.castSucc
    have hki : ki.castSucc=0 := Fin.ext rfl
    have hkj : kj.castSucc=0 := Fin.ext rfl
    rw [hki,hkj,D.fanOwner_first,D.fanOwner_first]
    simpa only [ni,nj,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] using he
  have h := congrArg Sigma.fst (D.fanPosition_injective hq hc he')
  exact (finRotate D.centralBoundary.size).injective h

theorem repeated_support_next_of_zero (hq : D.outsideCentral.card=0)
    {i j : Fin D.centralBoundary.size} (hne : i≠j)
    (he : D.supportOwner i=D.supportOwner j)
    (hzero : D.fanLength (finRotate D.centralBoundary.size i)=0) :
    j=finRotate D.centralBoundary.size i := by
  let k := finRotate D.centralBoundary.size i
  have hp : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary k=i :=
    (finRotate D.centralBoundary.size).symm_apply_apply i
  have ho := (D.fan_zero_iff_support_repeat hq k).mp hzero
  rw [hp] at ho
  have hj : j∈D.centralAngularCycle.supportFiber (D.centralSupportSlot k) := by
    apply (D.centralAngularCycle.mem_supportFiber _ _).mpr
    rw [D.centralAngularCycle_support,D.centralSupportSlot_spec]
    exact he.symm.trans ho
  rw [D.zero_support_fiber hq k hzero,hp] at hj
  have hmem : ∀ (inst : DecidableEq (Fin D.centralBoundary.size)),
      j ∈ @insert (Fin D.centralBoundary.size) (Finset (Fin D.centralBoundary.size))
        (@Finset.instInsert _ inst) i {k} → j = i ∨ j = k := by
    intro inst h
    simpa only [@Finset.mem_insert _ inst, Finset.mem_singleton] using h
  have hh : j=i ∨ j=k := hmem _ hj
  exact hh.resolve_left hne.symm

/-- A repeated physical support in the cap-free branch consists exactly
of the two edges incident to one actual zero fan. Arbitrarily separated
duplicate slots are not retained as a free combinatorial possibility. -/
theorem support_collision_zero (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    {i j : Fin D.centralBoundary.size} (hne : i≠j)
    (he : D.supportOwner i=D.supportOwner j) :
    (D.fanLength (finRotate D.centralBoundary.size i)=0 ∧ j=finRotate D.centralBoundary.size i) ∨
    (D.fanLength (finRotate D.centralBoundary.size j)=0 ∧ i=finRotate D.centralBoundary.size j) := by
  by_cases hi : D.fanLength (finRotate D.centralBoundary.size i)=0
  · exact Or.inl ⟨hi,repeated_support_next_of_zero D hq hne he hi⟩
  · have hj : D.fanLength (finRotate D.centralBoundary.size j)=0 := by
      by_contra hj
      exact hne (support_equal_after_positive_fans D hq hc i j
        (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj) he)
    exact Or.inr ⟨hj,repeated_support_next_of_zero D hq hne.symm he.symm hj⟩

theorem selected_collision_zero (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) {c d : Charge D S}
    (hne : c≠d) (he : chargeOwner D S hz c=chargeOwner D S hz d) :
    (D.fanLength (finRotate D.centralBoundary.size (chargeEdge D S hz c))=0 ∧
      chargeEdge D S hz d=finRotate D.centralBoundary.size (chargeEdge D S hz c)) ∨
    (D.fanLength (finRotate D.centralBoundary.size (chargeEdge D S hz d))=0 ∧
      chargeEdge D S hz c=finRotate D.centralBoundary.size (chargeEdge D S hz d)) :=
  support_collision_zero D hq hc
    (fun h => hne (chargeEdge_injective D S hz h)) he

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
