module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Separation

@[expose] public section

/-! A short polygon in an original exterior sector. A remote boundary
supporter sets the central face coefficients to zero. At each other
untouched site its actual Voronoi cell link transports that zero. -/

namespace DiskCovering.N25.Lower.Classification.Annulus.LocalFilling
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open B15.K9.Exterior.SupportOrder.NineExterior
open scoped Classical BigOperators

noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) {n : Nat}
variable (V : Fin n ↪ Fin C.m)
variable (sides : ∀ i, VoronoiAdjacent C.center (V i) (V (finRotate n i)))

def side (i : Fin n) : Edge C.center := edgeOfAdjacent (sides i)

def boundary : Edge C.center → ZMod 2 := ∑ i,atom (side C V sides i)

theorem closed :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (boundary C V sides)=0 := by
  rw [boundary,map_sum]
  simp only [side,incidence_atom,Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate n) (fun j => endpoint (V j))]
  funext v
  exact zmodTwo_add_self _

theorem side_injective (period : ∀ i : Fin n,finRotate n (finRotate n i)≠i) :
    Function.Injective (side C V sides) := by
  intro i j he
  rcases edge_eq_or_swap (sides i) (sides j) he with ⟨h,_⟩ | ⟨h,k⟩
  · exact V.injective h
  · have a := V.injective h
    have b := V.injective k
    exact False.elim (period i ((congrArg (finRotate n) b).trans a.symm))

theorem side_value (period : ∀ i : Fin n,finRotate n (finRotate n i)≠i) (i : Fin n) :
    boundary C V sides (side C V sides i)=1 := by
  simp [boundary,Finset.sum_apply,atom,(side_injective C V sides period).eq_iff]

def vertices := Finset.univ.image V

theorem at_avoided (x : Fin C.m) (away : x∉vertices C V)
    (e : Edge C.center) (mem : x∈e.val) : boundary C V sides e=0 := by
  rw [boundary,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have ne : e≠side C V sides i := by
    intro he
    rw [he] at mem
    change x∈({V i,V (finRotate n i)} : Finset _) at mem
    rcases Finset.mem_insert.mp mem with h | h
    · exact away (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
    · exact away (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(Finset.mem_singleton.mp h).symm⟩)
  simp only [atom,ne,ite_false]

theorem on_block (outer : ∀ i, V i∈unitBoundaryCells C.center ∨ V (finRotate n i)∈unitBoundaryCells C.center)
    (e : Edge C.center) (inside : e.val⊆C.centralBlock) : boundary C V sides e=0 := by
  rw [boundary,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have ne : e≠side C V sides i := by
    intro he
    rw [he] at inside
    change ({V i,V (finRotate n i)} : Finset _)⊆C.centralBlock at inside
    rcases outer i with h | h
    · exact owner_not_block C h (inside (by simp))
    · exact owner_not_block C h (inside (by simp))
  simp only [atom,ne,ite_false]

/-- The faces contributing to the sector boundary contain only the sector's own sites. -/
theorem localized (full : C.centralBlock=interiorSites C.center)
    (outer : ∀ i, V i∈unitBoundaryCells C.center ∨ V (finRotate n i)∈unitBoundaryCells C.center)
    (D : Data C.center C.centralBlock) (t : Fin D.size) (remote : D.support t∉vertices C V)
    (F : FaceFilling C (boundary C V sides)) :
    ∀ f : VoronoiFace C.center,F.coeff f≠0 → f.val⊆vertices C V := by
  have central (f : VoronoiFace C.center) (hf : f.val⊆C.centralBlock) : F.coeff f=0 := by
    have eqn := coefficient_at_untouched_support C D F t (at_avoided C V sides _ remote)
    have zero := on_block C V sides outer (boundaryEdge C D t) (boundaryEdge_subset C D t)
    exact (central_coefficients_constant C D F C.deep_in_centralBlock
      (fun e he _ => on_block C V sides outer e he) f (D.insideFace t) hf (D.inside_subset t)).trans
      (eqn.symm.trans zero)
  intro f live v hv
  by_contra missing
  have avoided := at_avoided C V sides v missing
  by_cases owner : v∈unitBoundaryCells C.center
  · exact live (F.zero_at_untouched_owner (C := C) v owner avoided f hv)
  have block : v∈C.centralBlock := by rw [full]; exact mem_interiorSites.mpr owner
  have size : 3≤(originalBlock C.originSite).card := by
    have h := C.central_block_eight
    change 8≤(originalBlock C.originSite).card at h
    omega
  obtain ⟨a,ha,adj⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_neighbor_exists C.originSite (by omega) block
  obtain ⟨g,hvg,_,hg⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face C.normalizedCover C.originSite
    (Finset.mem_sdiff.mp C.originSite_deep).2 C.deep_in_centralBlock size block ha adj
  exact live (incident_faces_zero_of_one_zero C.normalizedCover F.coeff v
    (fun e hve => (F.edge_equation (C := C) e).trans (avoided e hve))
    g hvg (central g hg) f hv)

/- Every side of the actual sector has a third original incident vertex inside the sector. -/
include sides in
theorem third (full : C.centralBlock=interiorSites C.center)
    (outer : ∀ i, V i∈unitBoundaryCells C.center ∨ V (finRotate n i)∈unitBoundaryCells C.center)
    (D : Data C.center C.centralBlock) (t : Fin D.size) (remote : D.support t∉vertices C V)
    (period : ∀ i : Fin n,finRotate n (finRotate n i)≠i) (i : Fin n) :
    ∃ j : Fin n, VoronoiAdjacent C.center (V i) (V j) ∧
      VoronoiAdjacent C.center (V (finRotate n i)) (V j) := by
  let F := B15.K9.Exterior.SupportOrder.NineExterior.FaceFilling.of_cycle C (boundary C V sides) (closed C V sides)
  let e := side C V sides i
  have nz : edgeCoefficient F.coeff e≠0 := by
    rw [F.edge_equation (C := C),side_value C V sides period i]
    decide
  have occ : ∃ f : VoronoiFace C.center,touch f e ∧ F.coeff f≠0 := by
    by_contra! h
    apply nz
    rw [edgeCoefficient_eq_filter]
    exact Finset.sum_eq_zero (fun f hf => h f (Finset.mem_filter.mp hf).2)
  obtain ⟨f,hf,live⟩ := occ
  obtain ⟨x,hx,hxi,hxn⟩ := face_exists_third_label f (V i) (V (finRotate n i))
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (localized C V sides full outer D t remote F f live hx)
  change ({V i,V (finRotate n i)} : Finset _)⊆f.val at hf
  have tie (z) (hz : z∈f.val) := f.witness_mem C.normalizedCover.no_three_collinear z hz
  exact ⟨j,⟨hxi.symm,f.witness,tie _ (hf (by simp)),tie _ hx⟩,
    ⟨hxn.symm,f.witness,tie _ (hf (by simp)),tie _ hx⟩⟩

end
end DiskCovering.N25.Lower.Classification.Annulus.LocalFilling
