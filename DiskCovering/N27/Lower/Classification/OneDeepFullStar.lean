module

public import DiskCovering.N27.Lower.Classification.OneDeepGrammar
meta import DiskCovering.N27.Lower.Classification.OneDeepGrammar

@[expose] public section


/-! The exact full-neighbor branch of the actual one-deep grammar.
For B17 this is original coarse shape 381, not all nine-shell competitors.
Only the actual central star is proved here. The balanced support word and
the eight original outer-sector choices are distinct actual obligations.
-/
namespace DiskCovering.N27.Lower.Classification.OneDeepFullStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.Classification.OneDeepShellOrder DiskCovering.N27.Lower.Classification.OneDeepGrammar

theorem catalog_full {n : ℕ} (hn : n = 9 ∨ n = 10) :
    catalog (Finset.univ : Finset (Fin n)) = {∅} := by
  rcases hn with rfl | rfl <;> native_decide

open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

theorem actual_no_chords (hd : C.blockDeep.card = 1)
    (hdeep : deepSites C.centers ⊆ C.block) (hn : D.size = 9 ∨ D.size = 10)
    (hfull : Neighbors C D = Finset.univ) : actualChords C D = ∅ := by
  have hm := actual_mem_catalog C D hd hdeep hn
  rw [hfull, catalog_full hn, Finset.mem_singleton] at hm
  exact hm

/-- Every spoke and every central triangle belongs to the same original
competitor. The final shell-to-first-shell face is included by finRotate. -/
theorem original_star_faces (hfull : Neighbors C D = Finset.univ) :
    ∀ j : Fin D.size, ∃ f : C.Face,
      f.val = {C.originLabel, D.vertex j, D.vertex (finRotate D.size j)} ∧
      ∀ v ∈ f.val, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2 := by
  intro j
  have member (a : Fin D.size) : a ∈ Neighbors C D := by rw [hfull]; simp
  have left : VoronoiAdjacent C.centers C.originLabel (D.vertex j) :=
    (Finset.mem_filter.mp (member j)).2
  have right : VoronoiAdjacent C.centers C.originLabel
      (D.vertex (finRotate D.size j)) :=
    (Finset.mem_filter.mp (member _)).2
  have base := actual_rim C D j (finRotate D.size j) (Or.inl rfl)
  obtain ⟨f, hf⟩ := C.clique_has_actual_face left base
    ((DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).adj_comm _ _ |>.mp right)
  exact ⟨f, hf, fun v hv => C.faceWitness_rods f hv⟩



end
end DiskCovering.N27.Lower.Classification.OneDeepFullStar
