module

public import DiskCovering.N27.Lower.Classification.CentralBlockLabels
public import DiskCovering.N27.Lower.Classification.CliqueFaces

@[expose] public section

/-! The numbered graph's common neighbors count exactly the original
central faces on each edge. In particular a rim edge has one third vertex
and every other central edge has two. -/
namespace DiskCovering.N27.Classification.CentralBlockLabels

open UnitDiskVoronoi VoronoiInteriorLink CentralPatchBoundary CentralPatchIncidence CentralBarrier
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

/-- Identify the third-label set with the actual faces on the same edge. -/
theorem common_neighbor_card_eq_pairFaces {i j : Fin (D.size + C.blockDeep.card)}
    (hij : j ∈ blockNeighbors C D i) :
    (blockNeighbors C D i ∩ blockNeighbors C D j).card =
      (pairFaces C.centers C.block (site C D i) (site C D j)).card := by
  classical
  let S := blockNeighbors C D i ∩ blockNeighbors C D j
  let a := site C D i
  let b := site C D j
  have hab : VoronoiAdjacent C.centers a b := (mem_blockNeighbors C D).mp hij
  have hleft (k : S) : VoronoiAdjacent C.centers a (site C D k.val) :=
    (mem_blockNeighbors C D).mp (Finset.mem_inter.mp k.property).1
  have hright (k : S) : VoronoiAdjacent C.centers b (site C D k.val) :=
    (mem_blockNeighbors C D).mp (Finset.mem_inter.mp k.property).2
  let face (k : S) : C.Face :=
    C.cliqueFace hab (hright k) (hleft k).symm
  have hface (k : S) : (face k).val = {a, b, site C D k.val} :=
    C.cliqueFace_labels hab (hright k) (hleft k).symm
  have hinj : Function.Injective face := by
    intro k l he
    have hm : site C D k.val ∈ (face k).val := by rw [hface]; simp
    rw [he, hface] at hm
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm :
        site C D k.val = a ∨ site C D k.val = b ∨ site C D k.val = site C D l.val) with
      ha | hb | he'
    · exact ((hleft k).1 ha.symm).elim
    · exact ((hright k).1 hb.symm).elim
    · exact Subtype.ext (site_injective C D he')
  have himage : S.attach.image face = pairFaces C.centers C.block a b := by
    ext f
    constructor
    · intro hf
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
      apply mem_pairFaces.mpr
      rw [hface]
      refine ⟨?_, by simp, by simp⟩
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> apply site_mem
    · intro hf
      obtain ⟨hfB, hfa, hfb⟩ := mem_pairFaces.mp hf
      obtain ⟨u, hfu, hua, hub⟩ := face_exists_third_label f a b
      obtain ⟨k, hk⟩ := exists_site C D (hfB hfu)
      have ha := VoronoiFourStar.face_edge C.prepared.normalizedCover f hua.symm hfa hfu
      have hb := VoronoiFourStar.face_edge C.prepared.normalizedCover f hub.symm hfb hfu
      have hkS : k ∈ S := Finset.mem_inter.mpr
        ⟨(mem_blockNeighbors C D).mpr (by rw [hk]; exact ha),
          (mem_blockNeighbors C D).mpr (by rw [hk]; exact hb)⟩
      apply Finset.mem_image.mpr
      refine ⟨⟨k, hkS⟩, by simp, Subtype.ext ?_⟩
      rw [hface]
      change ({a, b, site C D k} : Finset (Fin C.siteCount)) = f.val
      rw [hk]
      exact (f.eq_three_members hab.1 hua.symm hub.symm hfa hfb hfu).symm
  change S.card = _
  rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_attach]

theorem shell_next_mem_neighbors (s : Fin D.size) :
    (finRotate D.size s).castAdd C.blockDeep.card ∈
      blockNeighbors C D (s.castAdd C.blockDeep.card) := by
  rw [mem_blockNeighbors, site_shell, site_shell]
  obtain ⟨_, _, hs, ht, hne, _, _, _⟩ := VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (D.insideFace s) (D.inside_edge s)
  exact VoronoiFourStar.face_edge C.prepared.normalizedCover (D.insideFace s) hne hs ht

theorem rim_iff_shell_cycle (i j : Fin (D.size + C.blockDeep.card)) :
    ((site C D i, site C D j) ∈ rim C.centers C.block ∨
      (site C D j, site C D i) ∈ rim C.centers C.block) ↔
      ∃ s : Fin D.size,
        (i = s.castAdd C.blockDeep.card ∧
          j = (finRotate D.size s).castAdd C.blockDeep.card) ∨
        (j = s.castAdd C.blockDeep.card ∧
          i = (finRotate D.size s).castAdd C.blockDeep.card) := by
  rw [D.rim_pair_iff_cycle]
  simp only [← site_shell C D, (site_injective C D).eq_iff]

/-- All genuine central edges have exact incidence one on the shell
boundary and two in the interior of the patch. -/
theorem common_neighbor_card {i j : Fin (D.size + C.blockDeep.card)}
    (hdeep : deepSites C.centers ⊆ C.block) (hij : j ∈ blockNeighbors C D i) :
    (blockNeighbors C D i ∩ blockNeighbors C D j).card =
      if ∃ s : Fin D.size,
        (i = s.castAdd C.blockDeep.card ∧
          j = (finRotate D.size s).castAdd C.blockDeep.card) ∨
        (j = s.castAdd C.blockDeep.card ∧
          i = (finRotate D.size s).castAdd C.blockDeep.card)
      then 1 else 2 := by
  classical
  have hab := (mem_blockNeighbors C D).mp hij
  have hroot : C.root.val ∉ shellSites C.centers :=
    (Finset.mem_sdiff.mp C.originLabel_deep).2
  have hcard : 3 ≤ C.block.card := by
    have hs : D.size = C.interfaceShell.card := D.size_eq_shell_card
    have hsum := C.interfaceShell_add_deep
    have hsize := D.size_ge_three
    omega
  obtain ⟨f, hfi, hfj, hfB⟩ := CentralPatchLink.original_edge_has_face
    C.prepared.normalizedCover C.root hroot hdeep hcard (site_mem C D i) (site_mem C D j) hab
  rw [common_neighbor_card_eq_pairFaces C D hij]
  have hc := C.pair_card (Q := C.block) hab.1 ⟨f, mem_pairFaces.mpr ⟨hfB, hfi, hfj⟩⟩
  simpa only [rim_iff_shell_cycle C D i j] using hc

end
end DiskCovering.N27.Classification.CentralBlockLabels
