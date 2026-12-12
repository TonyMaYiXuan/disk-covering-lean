module

public import DiskCovering.N28.Lower.Minimality.DeepNeighbors

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {d : Fin 27→Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

/-- Both sides incident to an ear tip are single-occurrence rim edges in
the original block. Consequently its entire restricted link is just the
edge between the two opposite shell labels. -/
theorem tip_no_deep (_Q : originalBlock A.root=interiorSites d) {l i j : Fin A.rim.size}
    (pi : Around A (A.rim.vertex l) (A.rim.vertex i)) (pj : Around A (A.rim.vertex l) (A.rim.vertex j))
    (ij : i≠j) (f : VoronoiFace d) (hf : f.val={A.rim.vertex i,A.rim.vertex j,A.rim.vertex l}) : ¬HasDeep A l := by
  let v := A.rim.vertex
  let H := originalBlock A.root
  let L := Geometry.CentralPatch.CentralPatchLink.link d H (v l)
  have hi (k : Fin A.rim.size) : v k∈H := (Finset.mem_inter.mp (A.rim.vertex_mem k)).1
  have rim {k : Fin A.rim.size} (t : Around A (v l) (v k)) : (v l,v k)∈Geometry.CentralPatch.CentralPatchBoundary.rim d H ∨
      (v k,v l)∈Geometry.CentralPatch.CentralPatchBoundary.rim d H := (A.rim.rim_pair_iff_cycle _ _).mpr t
  have distinct {k : Fin A.rim.size} (t : Around A (v l) (v k)) : v l≠v k := by
    obtain ⟨a,⟨hl,hk⟩|⟨hk,hl⟩⟩ := t
    · rw [hl,hk]; exact A.rim.consecutive_ne A.diagram.normalized a
    · rw [hl,hk]; exact (A.rim.consecutive_ne A.diagram.normalized a).symm
  have internal : f.val⊆H := by
    rw [hf]
    exact Finset.insert_subset_iff.mpr ⟨hi i,Finset.insert_subset_iff.mpr ⟨hi j,Finset.singleton_subset_iff.mpr (hi l)⟩⟩
  have ins (k : Fin A.rim.size) (h : k=i ∨ k=j ∨ k=l) : v k∈f.val := by rcases h with rfl|rfl|rfl <;> rw [hf] <;> simp [v]
  have single {k : Fin A.rim.size} (hit : k=i ∨ k=j) (side : Around A (v l) (v k)) (g : VoronoiFace d)
      (hg : g.val⊆H) (gl : v l∈g.val) (gk : v k∈g.val) : g=f := by
    have one := (pair_card_one_iff_rim A.diagram.normalized (distinct side)).mpr (rim side)
    have hk : v k∈f.val := ins k (hit.elim Or.inl (fun x => Or.inr (Or.inl x)))
    exact Finset.card_le_one.mp one.le _ (mem_pairFaces.mpr ⟨hg,gl,gk⟩) _
      (mem_pairFaces.mpr ⟨internal,ins l (Or.inr (Or.inr rfl)),hk⟩)
  have closed {a b : Fin 27} (ha : a=v i ∨ a=v j) (edge : L.Adj a b) : b=v i ∨ b=v j := by
    obtain ⟨_,_,bl,g,gl,ga,gb,hg⟩ := edge
    have eq : g=f := by
      rcases ha with rfl|rfl
      · exact single (Or.inl rfl) pi g hg gl ga
      · exact single (Or.inr rfl) pj g hg gl ga
    rw [eq,hf] at gb
    simpa only [Finset.mem_insert,Finset.mem_singleton,show b≠A.rim.vertex l from bl,or_false] using gb
  rintro ⟨z,hz,edge⟩
  have fi := ins i (Or.inl rfl)
  have fl := ins l (Or.inr (Or.inr rfl))
  have li := from_face A.diagram.normalized fl fi (distinct pi)
  have reach := Geometry.CentralPatch.CentralPatchLink.original_link_reachable A.diagram.normalized A.root A.rootDeep A.deep
    (hi l) (hi i) (A.deep hz) li edge
  have run {a b : Fin 27} (p : L.Walk a b) : a=v i ∨ a=v j → b=v i ∨ b=v j := by
    induction p with
    | nil => exact id
    | cons e q ih => intro h; exact ih (closed h e)
  obtain ⟨walk⟩ := reach
  have shell (k : Fin A.rim.size) : v k∈shellSites d := (Finset.mem_inter.mp (A.rim.vertex_mem k)).2
  rcases run walk (Or.inl rfl) with a|a
  · exact (Finset.mem_sdiff.mp hz).2 (a.symm ▸ shell i)
  · exact (Finset.mem_sdiff.mp hz).2 (a.symm ▸ shell j)

/-- Every original shell chord shortcuts precisely two steps around the
same actual shell, and the skipped shell point has no deep neighbor. -/
theorem shortcut (Q : originalBlock A.root=interiorSites d) (ear : OnlyEars A)
    {i j : Fin A.rim.size} (edge : VoronoiAdjacent d (A.rim.vertex i) (A.rim.vertex j)) :
    step i j ∨ ∃ t,step i t ∧ step t j ∧ ¬HasDeep A t := by
  rcases ear i j edge with h|⟨t,pt,ts,f,hf⟩
  · exact Or.inl (step_of A h)
  obtain ⟨l,hl⟩ := on_ring A pt
  rw [←hl] at pt ts hf
  exact Or.inr ⟨l,step_of A pt,step_of A ts,tip_no_deep A Q (Around.symm A pt) ts
    (fun eq => edge.1 (congrArg A.rim.vertex eq)) f hf⟩

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
