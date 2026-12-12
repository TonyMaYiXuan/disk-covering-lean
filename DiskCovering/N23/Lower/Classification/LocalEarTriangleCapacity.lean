module

public import DiskCovering.N23.Lower.Classification.OriginEarTriangleCapacity

@[expose] public section

/-! A local short patch is recognized using its two actual port edges:
both original inside faces are its original nonroot partner. This is a
predicate on the extracted Voronoi faces, not an additional completion
goal. It is equivalent to the two rim sides of one physical ear and
does not assert that every patch is short. In particular, no global
full-charge identity is used in its raw-rim capacities.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- The two chosen original rim edges have the same original partner
triangle on their inside. A patch with a longer triangulated rim region
must not be supplied to this predicate without proving these identities.
-/
def ShortPatch (hz : ShellNeighbors D S) (f : PatchFace D S) : Prop :=
  ∀ j : Fin 2,D.centralBoundary.insideFace (portEdge D S hz f.val j)=
    (partner D S f).val

private theorem ear_other_ne (f : PatchFace D S) (j : Fin 2) :
    other f.val j≠earVertex D S f := by
  fin_cases j
  · exact (earVertex_spec D S f).2.1
  · exact (earVertex_spec D S f).2.2

/-- A rim side of the partner cannot be the opposite root-neighbor
edge: that edge is nonrim by the definition of a patch. Consequently
every such side contains the same original ear vertex.
-/
theorem partner_rim_contains_ear (f : PatchFace D S)
    (i : Fin D.centralBoundary.size)
    (hi : D.centralBoundary.insideFace i=(partner D S f).val) :
    earVertex D S f=D.centralBoundary.vertex i ∨
      earVertex D S f=D.centralBoundary.vertex (finRotate D.centralBoundary.size i) := by
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  rw [hi,partner_vertices D S f] at ha hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  have hrim : (D.centralBoundary.vertex i,
      D.centralBoundary.vertex (finRotate D.centralBoundary.size i))∈
      DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim D.center D.centralBlock := by
    rw [D.centralBoundary.rim_complete]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  by_contra hn
  have hna : D.centralBoundary.vertex i≠earVertex D S f := by
    intro he
    exact hn (Or.inl he.symm)
  have hnb : D.centralBoundary.vertex (finRotate D.centralBoundary.size i)≠
      earVertex D S f := by
    intro he
    exact hn (Or.inr he.symm)
  rcases ha with ha | ha | ha
  · rcases hb with hb | hb | hb
    · exact hab (ha.trans hb.symm)
    · exact patch_opposite_not_rim D S f (Or.inl (by simpa only [ha,hb] using hrim))
    · exact hnb hb
  · rcases hb with hb | hb | hb
    · exact patch_opposite_not_rim D S f (Or.inr (by simpa only [ha,hb] using hrim))
    · exact hab (ha.trans hb.symm)
    · exact hnb hb
  · exact hna ha

/-- The raw port edge is exactly the original segment from its own
root-neighbor endpoint to this same ear, in one of the two true rim
orientations. No paired arc is substituted for this raw support.
-/
theorem short_patch_port_endpoints (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) (j : Fin 2) :
    (other f.val j=D.centralBoundary.vertex (portEdge D S hz f.val j) ∧
      earVertex D S f=D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (portEdge D S hz f.val j))) ∨
    (earVertex D S f=D.centralBoundary.vertex (portEdge D S hz f.val j) ∧
      other f.val j=D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (portEdge D S hz f.val j))) := by
  have hi := port_incident D S hz f.val j
  have he := partner_rim_contains_ear D S f _ (hf j)
  rcases hi with hi | hi
  · exact Or.inl ⟨hi,he.resolve_left (fun h=>ear_other_ne D S f j (hi.trans h.symm))⟩
  · exact Or.inr ⟨he.resolve_right (fun h=>ear_other_ne D S f j (hi.trans h.symm)),hi⟩

/-- The exact pair of rim edges is predecessor(ear), ear. This is the
local two-step rim identity, independent of how long other patches are.
-/
theorem short_patch_port_edges (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (f : PatchFace D S) (hf : ShortPatch D S hz f) :
    ({portEdge D S hz f.val 0,portEdge D S hz f.val 1} :
      Finset (Fin D.centralBoundary.size))=
      {(finRotate D.centralBoundary.size).symm (earIndex D S hd f),earIndex D S hd f} := by
  have hmem (j : Fin 2) : portEdge D S hz f.val j=
      (finRotate D.centralBoundary.size).symm (earIndex D S hd f) ∨
      portEdge D S hz f.val j=earIndex D S hd f := by
    rcases short_patch_port_endpoints D S hz f hf j with h | h
    · have he : finRotate D.centralBoundary.size (portEdge D S hz f.val j)=
          earIndex D S hd f :=
        D.centralBoundary.vertex.injective (h.2.symm.trans (earIndex_eq D S hd f).symm)
      exact Or.inl (by
        simpa only [Equiv.symm_apply_apply] using congrArg (finRotate D.centralBoundary.size).symm he)
    · exact Or.inr (D.centralBoundary.vertex.injective
        (h.1.symm.trans (earIndex_eq D S hd f).symm))
  have hne : portEdge D S hz f.val 0≠portEdge D S hz f.val 1 := by
    intro he
    have hh := (nonnormal_port_injective D S hz f.property f.property he).2
    exact (by decide : (0 : Fin 2)≠1) hh
  have hsub : ({portEdge D S hz f.val 0,portEdge D S hz f.val 1} :
      Finset (Fin D.centralBoundary.size))⊆
      {(finRotate D.centralBoundary.size).symm (earIndex D S hd f),earIndex D S hd f} := by
    intro i hi
    rcases (show i=portEdge D S hz f.val 0 ∨ i=portEdge D S hz f.val 1 by simpa using hi)
      with rfl | rfl
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem 0
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem 1
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_pair hne]
  simpa only [Finset.card_singleton] using
    Finset.card_insert_le ((finRotate D.centralBoundary.size).symm (earIndex D S hd f))
      ({earIndex D S hd f} : Finset (Fin D.centralBoundary.size))

/-- Local replacement for the old full-charge rim bridge. The face,
ear, port owner, original rim witness and phase are all the actual ones.
-/
theorem short_patch_rim_capacity (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) (j : Fin 2) :
    viewShare (D.center (other f.val j)) (D.center (earVertex D S f))≤
      E U (portArc D S hz (f.val,j)) (earRimPhase D S f j) := by
  have h := rim_E D S (portEdge D S hz f.val j)
  rcases short_patch_port_endpoints D S hz f hf j with he | he
  · rw [←he.1,←he.2] at h
    simpa only [portArc,earRimPhase] using h
  · rw [←he.1,←he.2,viewShare_swap (D.center (earVertex D S f)),
      phaseOf_swap (D.center (earVertex D S f))] at h
    simpa only [portArc,earRimPhase] using h

/-- Both rim capacities keep their raw owner arcs. The triangle
inequality passes through the original ear rather than a fabricated
root spoke or a flipped covering triangle.
-/
theorem short_patch_two_E (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f)
    (j k : Fin 2) (hjk : j≠k) :
    edgeView D S f.val≤
      E U (portArc D S hz (f.val,j)) (earRimPhase D S f j)+
      E U (portArc D S hz (f.val,k)) (earRimPhase D S f k) := by
  have h := viewShare_triangle (D.center (other f.val j))
    (D.center (other f.val k)) (D.center (earVertex D S f))
  rw [viewShare_swap (D.center (earVertex D S f))] at h
  rw [edgeView_reorder D S f.val j k hjk]
  exact h.trans (add_le_add (short_patch_rim_capacity D S hz f hf j)
    (short_patch_rim_capacity D S hz f hf k))

/-- A full-charge proof is one way to establish the local geometry;
the converse is not required and is not assumed.
-/
theorem full_charge_short_patch (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1)
    (hc : Fintype.card (Charge D S)=D.centralShell.card) (f : PatchFace D S) :
    ShortPatch D S hz f := by
  obtain ⟨j,k,hjk,hj,hk⟩ := full_charge_ear_ports D S hd hc hz f
  intro t
  have ht : t=j ∨ t=k := by omega
  rcases ht with rfl | rfl
  · rw [hj]
    exact (full_charge_ear_inside_faces D S hd hc f).1
  · rw [hk]
    exact (full_charge_ear_inside_faces D S hd hc f).2

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
