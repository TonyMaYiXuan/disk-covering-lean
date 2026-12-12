module

public import DiskCovering.N30.Lower.Classification.B17Profile.Physical
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root))

theorem rim_pair (i : Fin P.size) :
    (P.outsideFace i).val∩originalBlock M.root={P.vertex i,P.vertex (finRotate P.size i)} := by
  have va:=(Finset.mem_inter.mp (P.vertex_mem i)).1
  have vb:=(Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).1
  have vo : P.support i∉originalBlock M.root :=
    fun h => (mem_interiorSites.mp (originalBlock_subset M.root h)) (P.support_outer i)
  rw [P.outside_vertices i]
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_inter]
  constructor
  · rintro ⟨hx,hm⟩
    rcases hx with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (vo (h ▸ hm)).elim
  · rintro (rfl | rfl) <;> simp_all

theorem rim_faces_injective : Function.Injective P.outsideFace := by
  intro i j he
  have hpair:=(rim_pair M P i).symm.trans ((congrArg (fun f : M.diagram.Face => f.val∩originalBlock M.root) he).trans
    (rim_pair M P j))
  have hi : P.vertex i∈({P.vertex j,P.vertex (finRotate P.size j)}:Finset _) := by rw [←hpair]; simp
  have hn : P.vertex (finRotate P.size i)∈({P.vertex j,P.vertex (finRotate P.size j)}:Finset _) := by rw [←hpair]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hn
  rcases hi with hi|hi
  · exact P.vertex.injective hi
  rcases hn with hn|hn
  · have h:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P i
    rw [hi,hn] at h
    exact False.elim (rim_no_reverse (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P j) h)
  · exact (finRotate P.size).injective (P.vertex.injective hn)

/-- A face has two nonowners precisely when it is the actual outside face
of a unique rim edge. This includes all interior chords and allows OOO faces. -/
theorem two_iff_rim (hall : originalBlock M.root=interiorSites M.diagram.center) (f : M.diagram.Face) :
    (f.val∩originalBlock M.root).card=2 ↔ ∃ i : Fin P.size,f=P.outsideFace i := by
  let D:=M.diagram
  let Q:=originalBlock M.root
  constructor
  · intro count
    obtain ⟨a,b,ne,pair⟩:=Finset.card_eq_two.mp count
    have ha : a∈f.val∩Q := by rw [pair]; simp
    have hb : b∈f.val∩Q := by rw [pair]; simp
    have hA:=Finset.mem_inter.mp ha
    have hB:=Finset.mem_inter.mp hb
    have notCore : ¬f.val⊆Q := by
      intro h
      rw [Finset.inter_eq_left.mpr h,f.card] at count
      omega
    obtain ⟨o,ho,out⟩:=Finset.not_subset.mp notCore
    have howner : o∈unitBoundaryCells D.center := by
      by_contra hn
      exact out (show o∈originalBlock M.root from hall.symm ▸ mem_interiorSites.mpr hn)
    have adj:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f ne hA.1 hB.1
    have hsize : 3≤Q.card := (by decide : 3≤11).trans M.block_size
    obtain ⟨g,ag,bg,inside⟩:=DiskCovering.N30.Lower.Classification.TwoFanSatellite.original_edge_has_face_via_filling D.normalizedCover M.root M.deep
      (DiskCovering.N30.Lower.Classification.TwoFanSatellite.fills M) hsize hA.2 hB.2 adj
    have ino:=Finset.card_pos.mpr (show (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center Q a b).Nonempty from
      ⟨g,DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨inside,ag,bg⟩⟩)
    have outo:=Finset.card_pos.mpr (show (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.pairFaces D.center Q a b).Nonempty from
      ⟨f,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.mem_pairFaces.mpr ⟨notCore,hA.1,hB.1⟩⟩)
    have sum:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.pair_card_add_inside D.normalizedCover Q
      (mem_interiorSites.mp (originalBlock_subset M.root hA.2)) adj
    have rim:=DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.rim_of_pair_card_one D.normalizedCover ne
      (show (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center Q a b).card=1 by omega)
    obtain ⟨i,⟨ra,rb⟩|⟨ra,rb⟩⟩:= (P.rim_pair_iff_cycle a b).mp rim
    · exact ⟨i,DiskCovering.N30.Lower.Geometry.CentralPatchSupportUnique.outside_eq_of_face D.normalizedCover (originalBlock_subset M.root) P i f howner
        (ra ▸ hA.1) (rb ▸ hB.1) ho⟩
    · exact ⟨i,DiskCovering.N30.Lower.Geometry.CentralPatchSupportUnique.outside_eq_of_face D.normalizedCover (originalBlock_subset M.root) P i f howner
        (ra ▸ hB.1) (rb ▸ hA.1) ho⟩
  · rintro ⟨i,rfl⟩
    rw [rim_pair,Finset.card_pair (P.consecutive_ne M.diagram.normalizedCover i)]

theorem two_count (hall : originalBlock M.root=interiorSites M.diagram.center) :
    (Finset.univ.filter (fun f : M.diagram.Face => (f.val∩originalBlock M.root).card=2)).card=P.size := by
  have map : Finset.univ.filter (fun f : M.diagram.Face => (f.val∩originalBlock M.root).card=2)=
      Finset.univ.image P.outsideFace := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact (two_iff_rim M P hall f).trans (by simp [eq_comm])
  rw [map,Finset.card_image_of_injective _ (rim_faces_injective M P),Finset.card_univ,Fintype.card_fin]

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
