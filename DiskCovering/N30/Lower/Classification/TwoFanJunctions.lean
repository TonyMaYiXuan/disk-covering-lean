module

public import DiskCovering.N30.Lower.Classification.TwoDeepEdge

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanJunctions
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {n : ℕ} {R : ℝ}

/-- Each genuine deep vertex and each of its neighbours lies in this block.
Shell vertices of other blocks may still be present in the diagram. -/
structure DeepClosed (D : RadialStrictVoronoiCover n R) (Q : Finset (Fin D.m)) : Prop where
  contains : deepSites D.center ⊆ Q
  neighbors : ∀ i∈deepSites D.center, ∀ j, VoronoiAdjacent D.center i j → j∈Q

theorem closed_of_interior {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}
    (hQ : Q=interiorSites D.center) : DeepClosed D Q := by
  subst Q
  exact ⟨Finset.sdiff_subset,fun i hi j h => deep_neighbor_interior
    (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2 h⟩

/-- The original deep edge, its two incident faces and their third vertices. -/
structure Spine (D : RadialStrictVoronoiCover n R) (Q : Finset (Fin D.m)) where
  x : Fin D.m
  y : Fin D.m
  z : Fin D.m
  w : Fin D.m
  xy : x ≠ y
  deep : deepSites D.center = {x,y}
  adjacent : VoronoiAdjacent D.center x y
  zw : z ≠ w
  left_shell : z ∈ Q ∩ shellSites D.center
  right_shell : w ∈ Q ∩ shellSites D.center
  leftFace : D.Face
  rightFace : D.Face
  distinct_faces : leftFace ≠ rightFace
  left_labels : leftFace.val = {x,y,z}
  right_labels : rightFace.val = {x,y,w}

variable {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)} (S : Spine D Q)

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) :
    Nonempty (Spine M.diagram (originalBlock M.root)) := by
  obtain ⟨x,y,z,w,hxy,hdeep,ha,hzw,hz,hw,f,g,hfg,hf,hg⟩ :=
    DiskCovering.N30.Lower.Classification.TwoDeepEdge.common_shell_vertices M hN
  exact ⟨⟨x,y,z,w,hxy,hdeep,ha,hzw,hz,hw,f,g,hfg,hf,hg⟩⟩

/-- The census is taken in the complete Voronoi face family. -/
theorem faces_of_edge :
    pairFaces D.center Finset.univ S.x S.y = {S.leftFace,S.rightFace} := by
  classical
  have hf : S.leftFace ∈ pairFaces D.center Finset.univ S.x S.y :=
    mem_pairFaces.mpr ⟨Finset.subset_univ _,by rw [S.left_labels]; simp,
      by rw [S.left_labels]; simp⟩
  have hg : S.rightFace ∈ pairFaces D.center Finset.univ S.x S.y :=
    mem_pairFaces.mpr ⟨Finset.subset_univ _,by rw [S.right_labels]; simp,
      by rw [S.right_labels]; simp⟩
  apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset hf
    (Finset.singleton_subset_iff.mpr hg)) ?_).symm
  rw [Finset.card_pair S.distinct_faces]
  exact pair_card_le_two D.normalizedCover Finset.univ S.xy

theorem deep_not_shell :
    S.x ∉ shellSites D.center ∧ S.y ∉ shellSites D.center := by
  have hx : S.x ∈ deepSites D.center := by rw [S.deep]; simp
  have hy : S.y ∈ deepSites D.center := by rw [S.deep]; simp
  exact ⟨(Finset.mem_sdiff.mp hx).2,(Finset.mem_sdiff.mp hy).2⟩

/-- Exactly two original labels meet both deep cells. This also applies to
outer labels, since the face census above uses the entire extracted diagram. -/
theorem common_iff (v : Fin D.m) :
    VoronoiAdjacent D.center S.x v ∧ VoronoiAdjacent D.center S.y v ↔ v=S.z ∨ v=S.w := by
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨f,hf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
      D.normalizedCover D.prepared.private_points S.adjacent hy (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry hx)
    have hm : f ∈ pairFaces D.center Finset.univ S.x S.y :=
      mem_pairFaces.mpr ⟨Finset.subset_univ _,by rw [hf]; simp,by rw [hf]; simp⟩
    have hv : v ∈ f.val := by rw [hf]; simp
    rw [faces_of_edge S,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with he | he
    · rw [he,S.left_labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hv
      exact Or.inl ((hv.resolve_left hx.1.symm).resolve_left hy.1.symm)
    · rw [he,S.right_labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hv
      exact Or.inr ((hv.resolve_left hx.1.symm).resolve_left hy.1.symm)
  · have both (t : Fin D.m) (ht : t ∈ shellSites D.center) (f : D.Face)
        (hf : f.val={S.x,S.y,t}) :
        VoronoiAdjacent D.center S.x t ∧ VoronoiAdjacent D.center S.y t := by
      have hx : S.x ≠ t := fun e => (deep_not_shell S).1 (e.symm ▸ ht)
      have hy : S.y ≠ t := fun e => (deep_not_shell S).2 (e.symm ▸ ht)
      have htf : t ∈ f.val := by rw [hf]; simp
      exact ⟨DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hx (by rw [hf]; simp) htf,
        DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hy (by rw [hf]; simp) htf⟩
    rintro (rfl | rfl)
    · exact both _ (Finset.mem_inter.mp S.left_shell).2 _ S.left_labels
    · exact both _ (Finset.mem_inter.mp S.right_shell).2 _ S.right_labels

/-- Minimum degree four supplies a further shell neighbour of each deep cell,
outside the two junctions. The other deep cell cannot meet that shell vertex. -/
theorem private_shell_vertices_of_closed (H : DeepClosed D Q) :
    (∃ a ∈ Q ∩ shellSites D.center, VoronoiAdjacent D.center S.x a ∧
        ¬ VoronoiAdjacent D.center S.y a) ∧
    (∃ b ∈ Q ∩ shellSites D.center, VoronoiAdjacent D.center S.y b ∧
        ¬ VoronoiAdjacent D.center S.x b) := by
  classical
  have pick (x y : Fin D.m) (hne : x≠y) (hdeep : deepSites D.center={x,y})
      (hcommon : ∀ i, VoronoiAdjacent D.center x i → VoronoiAdjacent D.center y i →
        i=S.z ∨ i=S.w) :
      ∃ a ∈ Q ∩ shellSites D.center, VoronoiAdjacent D.center x a ∧
        ¬ VoronoiAdjacent D.center y a := by
    have hx : x ∈ deepSites D.center := by rw [hdeep]; simp
    have hi := Finset.mem_sdiff.mp hx
    have hc := interior_degree_at_least_four D.normalizedCover D.prepared.private_points x
      (mem_interiorSites.mp hi.1)
    have hns : ¬neighbors D.center x ⊆ {y,S.z,S.w} := by
      intro hs
      have hle := (Finset.card_le_card hs).trans Finset.card_le_three
      omega
    obtain ⟨a,ha,he⟩ := Finset.not_subset.mp hns
    have hadj := mem_neighbors.mp ha
    have hai := deep_neighbor_interior hi.1 hi.2 hadj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
    have has : a ∈ shellSites D.center := by
      by_contra hnot
      have hm : a ∈ deepSites D.center := Finset.mem_sdiff.mpr ⟨hai,hnot⟩
      rw [hdeep,Finset.mem_insert,Finset.mem_singleton] at hm
      exact hm.elim hadj.1.symm he.1
    exact ⟨a,Finset.mem_inter.mpr ⟨H.neighbors x hx a hadj,has⟩,hadj,
      fun h => (hcommon a hadj h).elim he.2.1 he.2.2⟩
  exact ⟨pick S.x S.y S.xy S.deep (fun i hx hy => (common_iff S i).mp ⟨hx,hy⟩),
    pick S.y S.x S.xy.symm (S.deep.trans (Finset.pair_comm _ _))
      (fun i hy hx => (common_iff S i).mp ⟨hx,hy⟩)⟩

theorem private_shell_vertices (hQ : Q=interiorSites D.center) :
    (∃ a ∈ Q ∩ shellSites D.center, VoronoiAdjacent D.center S.x a ∧
        ¬ VoronoiAdjacent D.center S.y a) ∧
    (∃ b ∈ Q ∩ shellSites D.center, VoronoiAdjacent D.center S.y b ∧
        ¬ VoronoiAdjacent D.center S.x b) :=
  private_shell_vertices_of_closed S (closed_of_interior hQ)

end
end DiskCovering.N30.Lower.Classification.TwoFanJunctions
