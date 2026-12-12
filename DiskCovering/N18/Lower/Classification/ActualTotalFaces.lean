module

public import DiskCovering.N18.Lower.Classification.CapFanLabeling
public import DiskCovering.N18.Lower.Classification.SupportLedgerEuler

@[expose] public section

/-!
The number of faces in the complete actual straight disk.  Both counts
below use its literal edge and face subtypes: the only boundary edges
are the consecutive original owners, each occurring once.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler

noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

theorem boundary_next_two_ne (i : Fin P.boundary.count) :
    next P (next P i)≠i := by
  intro h
  have hv : (i.val+2)%P.boundary.count=i.val := by
    have hh := congrArg Fin.val h
    simpa only [next,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Nat.mod_add_mod,
      Nat.add_assoc,show (1 : Nat)+1=2 by omega] using hh
  have hB := P.boundary_count_ge_eleven
  have hi := i.isLt
  by_cases hlt : i.val+2<P.boundary.count
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have he : i.val+2=P.boundary.count ∨ i.val+2=P.boundary.count+1 := by omega
    rcases he with he | he
    · rw [he,Nat.mod_self] at hv
      omega
    · rw [he,Nat.add_mod_left,
        Nat.mod_eq_of_lt (show 1<P.boundary.count by omega)] at hv
      omega

theorem boundary_edge_index_injective : Function.Injective
    (fun i : Fin P.boundary.count =>
      s(P.boundary.owner i,P.boundary.owner (next P i))) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨hij,_⟩ | ⟨hij,hji⟩
  · exact P.boundary.owner_injective hij
  · have hi : i=next P j := P.boundary.owner_injective hij
    have hj : next P i=j := P.boundary.owner_injective hji
    exact False.elim (boundary_next_two_ne P j (by simpa only [hi] using hj))

theorem boundaryEdges_card : (boundaryEdges P).card=P.boundary.count := by
  rw [boundaryEdges,Finset.card_image_of_injective _ (boundary_edge_index_injective P)]
  simp

def actualBoundaryEdges : Finset (Edge P) :=
  Finset.univ.filter (fun e => boundaryEdge P e.val)

theorem actualBoundaryEdges_card : (actualBoundaryEdges P).card=P.boundary.count := by
  have himage : (actualBoundaryEdges P).image Subtype.val=boundaryEdges P := by
    ext e
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp ha).2
    · intro he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      have hadj : e∈(graph P).edgeSet := by
        rw [← hi]
        simpa only [SimpleGraph.mem_edgeSet] using boundary_step_adj P i
      exact Finset.mem_image.mpr
        ⟨⟨e,hadj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  have hc := Finset.card_image_of_injective (actualBoundaryEdges P)
    (show Function.Injective (Subtype.val : Edge P → Sym2 (Vertex P)) from
      fun _ _ h => Subtype.ext h)
  rw [himage,boundaryEdges_card P] at hc
  exact hc.symm

theorem actual_face_edge_count (f : Face P) :
    (Finset.univ.filter (fun e : Edge P => incident P f e.val)).card=3 := by
  let T : Finset (Edge P) := Finset.univ.filter (fun e => incident P f e.val)
  have himage : T.image Subtype.val=(triangle P f).edges := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp ha).2
    · intro he
      let a : Edge P := ⟨e,incident_edge P f e he⟩
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  have hc := Finset.card_image_of_injective T
    (show Function.Injective (Subtype.val : Edge P → Sym2 (Vertex P)) from
      fun _ _ h => Subtype.ext h)
  rw [himage] at hc
  have hv := triangle_valid P f
  have hab := hv.1.ne
  have hbc := hv.2.1.ne
  have hca := hv.2.2.ne
  have hthree : (triangle P f).edges.card=3 := by
    simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,hab,hbc,hca,Ne.symm hab,Ne.symm hca]
  change T.card=3
  omega

theorem actual_edge_face_count (e : Edge P) :
    (Finset.univ.filter (fun f : Face P => incident P f e.val)).card=
      if e∈actualBoundaryEdges P then 1 else 2 := by
  have h := edge_incidence P (edge_adj P e)
  rw [edge_endpoints P] at h
  simpa only [actualBoundaryEdges,Finset.mem_filter,Finset.mem_univ,true_and] using h

/-- Euler and literal triangle incidence count the complete disk. -/
theorem actual_face_count_general :
    Fintype.card (Face P)+P.boundary.count+2=2*P.diagram.m ∧
      Fintype.card (Face P)=2*P.diagram.m-P.boundary.count-2 := by
  have hinc := DiskCovering.N18.Lower.Classification.InnerChainEuler.triangular_incidence_count
    (fun f : Face P => fun e : Edge P => incident P f e.val)
    (actualBoundaryEdges P) (actual_face_edge_count P) (actual_edge_face_count P)
  rw [actualBoundaryEdges_card P] at hinc
  have heuler := euler_count P
  simp only [Vertex,Fintype.card_fin,Nat.card_eq_fintype_card] at heuler
  change P.diagram.m+Fintype.card (Face P)=Fintype.card (Edge P)+1 at heuler
  omega

namespace RawInnerLabeling

theorem actual_total_face_count (L : RawInnerLabeling P) :
    Fintype.card (Face P)=34-P.boundary.count := by
  have h := (actual_face_count_general P).1
  have hcount := L.actual_count
  omega

end RawInnerLabeling
end
end DiskCovering.N18.Lower.Classification.ActualDisk
