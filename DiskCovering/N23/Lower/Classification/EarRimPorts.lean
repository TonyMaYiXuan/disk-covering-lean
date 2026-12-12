module

public import DiskCovering.N23.Lower.Classification.FullChargeEarTriangles

@[expose] public section

/-! Port orientation for the original ear of a patch face. It is determined
by the two inside-face identities at the ear; the full-charge and local
incidence branches supply those identities separately. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem ear_rim_outer_vertices_ne (i : Fin D.centralBoundary.size) :
    D.centralBoundary.vertex ((finRotate D.centralBoundary.size).symm i) ≠
      D.centralBoundary.vertex (finRotate D.centralBoundary.size i) := by
  intro he
  have h := D.centralBoundary.vertex.injective he
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne D.centralBoundary.size_ge_three i
  rw [←h,Equiv.apply_symm_apply]

private theorem local_ear_endpoints (hd : D.centralDeep.card=1)
    (f : PatchFace D S)
    (hinside : D.centralBoundary.insideFace
        ((finRotate D.centralBoundary.size).symm (earIndex D S hd f))=(partner D S f).val ∧
      D.centralBoundary.insideFace (earIndex D S hd f)=(partner D S f).val) :
    ({other f.val 0,other f.val 1} : Finset (Fin D.m))=
      {D.centralBoundary.vertex ((finRotate D.centralBoundary.size).symm (earIndex D S hd f)),
       D.centralBoundary.vertex (finRotate D.centralBoundary.size (earIndex D S hd f))} := by
  let i := earIndex D S hd f
  let p := (finRotate D.centralBoundary.size).symm i
  let n := finRotate D.centralBoundary.size i
  have hp : finRotate D.centralBoundary.size p=i := (finRotate D.centralBoundary.size).apply_symm_apply i
  have hpn : D.centralBoundary.vertex p≠D.centralBoundary.vertex n :=
    ear_rim_outer_vertices_ne D i
  obtain ⟨_,_,ha,_,_,_⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace p) (D.centralBoundary.inside_edge p)
  obtain ⟨_,_,_,hb,_,_⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  rw [hinside.1,partner_vertices D S f] at ha
  rw [hinside.2,partner_vertices D S f] at hb
  change D.centralBoundary.vertex n∈{other f.val 0,other f.val 1,earVertex D S f} at hb
  have hpa : D.centralBoundary.vertex p≠earVertex D S f := by
    intro he
    have hh := (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne D.normalizedCover D.centralBoundary p)
    rw [hp,earIndex_eq D S hd f] at hh
    exact hh he
  have hnb : D.centralBoundary.vertex n≠earVertex D S f := by
    intro he
    have hh := (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne D.normalizedCover D.centralBoundary i)
    rw [earIndex_eq D S hd f] at hh
    exact hh he.symm
  have hsub : ({D.centralBoundary.vertex p,D.centralBoundary.vertex n} : Finset (Fin D.m))⊆
      {other f.val 0,other f.val 1} := by
    intro x hx
    rcases (show x=D.centralBoundary.vertex p ∨ x=D.centralBoundary.vertex n by simpa using hx)
      with rfl | rfl
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using
        (show D.centralBoundary.vertex p=other f.val 0 ∨
          D.centralBoundary.vertex p=other f.val 1 from by
          simpa only [Finset.mem_insert,Finset.mem_singleton,or_false,hpa] using ha)
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using
        (show D.centralBoundary.vertex n=other f.val 0 ∨
          D.centralBoundary.vertex n=other f.val 1 from by
          simpa only [Finset.mem_insert,Finset.mem_singleton,or_false,hnb] using hb)
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_pair hpn,Finset.card_pair (other_distinct f.val)]

/-- The original triangle orientations identify the two ports when
both rim edges at the ear belong to its partner face. -/
theorem local_ear_ports (hz : ShellNeighbors D S) (hd : D.centralDeep.card=1)
    (f : PatchFace D S)
    (hinside : D.centralBoundary.insideFace
        ((finRotate D.centralBoundary.size).symm (earIndex D S hd f))=(partner D S f).val ∧
      D.centralBoundary.insideFace (earIndex D S hd f)=(partner D S f).val) :
    ∃ j k : Fin 2,j≠k ∧
      portEdge D S hz f.val j=(finRotate D.centralBoundary.size).symm (earIndex D S hd f) ∧
      portEdge D S hz f.val k=earIndex D S hd f := by
  let i := earIndex D S hd f
  let p := (finRotate D.centralBoundary.size).symm i
  let n := finRotate D.centralBoundary.size i
  have hp : finRotate D.centralBoundary.size p=i := (finRotate D.centralBoundary.size).apply_symm_apply i
  have hpn := ear_rim_outer_vertices_ne D i
  have hin : D.centralBoundary.vertex i≠D.centralBoundary.vertex n :=
    DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne D.normalizedCover D.centralBoundary i
  have hends := local_ear_endpoints D S hd f hinside
  have get_port (x : Fin D.m) (hx : x∈({other f.val 0,other f.val 1} : Finset (Fin D.m))) :
      ∃ j : Fin 2,other f.val j=x := by
    rcases (show x=other f.val 0 ∨ x=other f.val 1 by simpa using hx) with h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
  obtain ⟨j,hj⟩ := get_port (D.centralBoundary.vertex p)
    (by rw [hends]; exact Finset.mem_insert_self _ _)
  obtain ⟨k,hk⟩ := get_port (D.centralBoundary.vertex n)
    (by rw [hends]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hjk : j≠k := by
    intro h
    exact hpn (hj.symm.trans ((congrArg (other f.val) h).trans hk))
  have hpi : (D.centralBoundary.vertex p,D.centralBoundary.vertex i)∈
      directedEdges (positiveTriangle (partner D S f).val) := by
    rw [←hinside.1]
    simpa only [hp] using D.centralBoundary.inside_edge p
  have hnmem : D.centralBoundary.vertex n∈(partner D S f).val.val := by
    rw [partner_vertices,←hk]
    fin_cases k <;> simp
  have hnp : (D.centralBoundary.vertex n,D.centralBoundary.vertex p)∈
      directedEdges (positiveTriangle (partner D S f).val) :=
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover _) hpi
      (by simpa only [positiveTriangle_vertices] using hnmem) hpn.symm hin.symm).2
  have hpN : D.centralBoundary.vertex p∈f.val.val.val := hj ▸ other_mem f.val j
  have hnN : D.centralBoundary.vertex n∈f.val.val.val := hk ▸ other_mem f.val k
  have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
    (positiveTriangle f.val.val) (positiveTriangle_valid D.normalizedCover f.val.val)
    (D.centralBoundary.vertex p) (D.centralBoundary.vertex n)).mpr
    ⟨hpn,by simpa only [positiveTriangle_vertices] using hpN,
      by simpa only [positiveTriangle_vertices] using hnN⟩
  have hpnF : (D.centralBoundary.vertex p,D.centralBoundary.vertex n)∈
      directedEdges (positiveTriangle f.val.val) := by
    rcases hor with h | h
    · exact h
    · have he := directed_edge_unique D.normalizedCover f.val.val (partner D S f).val _ h hnp
      exact ((partner D S f).property.2 (he ▸ f.val.property)).elim
  have hspokes := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
    (positiveTriangle_valid D.normalizedCover f.val.val) hpnF
    (by simpa only [positiveTriangle_vertices] using f.val.property)
    (S.ne_rim p) (S.ne_rim n)
  have hjf : forward D S f.val j := by
    change (S.site,other f.val j)∈directedEdges (positiveTriangle f.val.val)
    rw [hj]
    exact hspokes.2
  have hkr : (other f.val k,S.site)∈directedEdges (positiveTriangle f.val.val) := by
    rw [hk]
    exact hspokes.1
  have hkn : ¬forward D S f.val k := by
    intro h
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val.val h hkr
  have hjidx : endpointIndex D S hz f.val j=p :=
    D.centralBoundary.vertex.injective ((endpointIndex_eq D S hz f.val j).trans hj)
  have hkidx : endpointIndex D S hz f.val k=n :=
    D.centralBoundary.vertex.injective ((endpointIndex_eq D S hz f.val k).trans hk)
  refine ⟨j,k,hjk,?_,?_⟩
  · change portEdge D S hz f.val j=p
    rw [portEdge,ite_eq_left hjf,hjidx]
  · change portEdge D S hz f.val k=i
    rw [portEdge,ite_eq_right hkn,hkidx]
    exact (finRotate D.centralBoundary.size).symm_apply_apply i

theorem full_charge_ear_inside_faces (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card) (f : PatchFace D S) :
    D.centralBoundary.insideFace ((finRotate D.centralBoundary.size).symm (earIndex D S hz f))=
      (partner D S f).val ∧
    D.centralBoundary.insideFace (earIndex D S hz f)=(partner D S f).val := by
  let i := earIndex D S hz f
  let p := (finRotate D.centralBoundary.size).symm i
  have hp : finRotate D.centralBoundary.size p=i := (finRotate D.centralBoundary.size).apply_symm_apply i
  constructor
  · apply full_charge_ear_face_unique D S hz hfull f
      (D.centralBoundary.insideFace p)
      ((D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset p))
    obtain ⟨_,_,_,hb,_,_⟩ := directed_edge_owners D.normalizedCover
      (D.centralBoundary.insideFace p) (D.centralBoundary.inside_edge p)
    rw [hp,earIndex_eq] at hb
    exact hb
  · apply full_charge_ear_face_unique D S hz hfull f
      (D.centralBoundary.insideFace i)
      ((D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset i))
    obtain ⟨_,_,ha,_,_,_⟩ := directed_edge_owners D.normalizedCover
      (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
    rw [earIndex_eq] at ha
    exact ha

/-- The actual directed triangles fix which adjacent rim edge belongs
to each patch port. The two indices are distinct elements of Fin 2. -/
theorem full_charge_ear_ports (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card)
    (hshell : ShellNeighbors D S) (f : PatchFace D S) :
    ∃ j k : Fin 2,j≠k ∧
      portEdge D S hshell f.val j=(finRotate D.centralBoundary.size).symm (earIndex D S hz f) ∧
      portEdge D S hshell f.val k=earIndex D S hz f :=
  local_ear_ports D S hshell hz f (full_charge_ear_inside_faces D S hz hfull f)

/-- A full-charge nonneighbor has one actual patch on its far side,
and both incident rim charges belong to that same original face. -/
theorem full_charge_nonneighbor_patch_ports (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card)
    (hshell : ShellNeighbors D S) (i : Fin D.centralBoundary.size)
    (hi : ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i)) :
    ∃ f : PatchFace D S,∃ j k : Fin 2,
      earVertex D S f=D.centralBoundary.vertex i ∧ j≠k ∧
      portEdge D S hshell f.val j=(finRotate D.centralBoundary.size).symm i ∧
      portEdge D S hshell f.val k=i := by
  have hmem : D.centralBoundary.vertex i∈D.centralShell := D.centralBoundary.vertex_mem i
  let x : NonNeighbor D S := ⟨D.centralBoundary.vertex i,hmem,hi⟩
  obtain ⟨f,hf⟩ := (full_charge_earVertex_bijective D S hz hfull).2 x
  have hv : earVertex D S f=D.centralBoundary.vertex i := congrArg Subtype.val hf
  have hidx : earIndex D S hz f=i :=
    D.centralBoundary.vertex.injective ((earIndex_eq D S hz f).trans hv)
  obtain ⟨j,k,hjk,hj,hk⟩ := full_charge_ear_ports D S hz hfull hshell f
  rw [hidx] at hj hk
  exact ⟨f,j,k,hv,hjk,hj,hk⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
