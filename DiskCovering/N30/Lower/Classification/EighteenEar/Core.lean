module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Physical
public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Rim

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.PhysicalRim B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem bare_rim (size : P.size=9) (hb : M.diagram.B≤18)
    (whole : originalBlock M.root=interiorSites M.diagram.center) (i j : Fin P.size)
    (side : VoronoiAdjacent M.diagram.center (P.vertex i) (P.vertex j)) :
    j=finRotate P.size i ∨ i=finRotate P.size j := by
  let D:=M.diagram
  let d:=finRotate P.size
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [whole]; exact Finset.sdiff_subset
  have wind:=signed_carrier_winding D M.root hU sub P
  have cut (t : Fin P.size) (edge : VoronoiAdjacent D.center (P.vertex t) (P.vertex (d (d t)))) : False:=by
    obtain ⟨f,ff⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
      D.prepared.private_points (DiskCovering.N30.Lower.Classification.TwoDeepEdge.ring_edge D P t) (DiskCovering.N30.Lower.Classification.TwoDeepEdge.ring_edge D P (d t)) edge.symm
    have pure : f∈shellTriangles D:=by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [ff,Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨(Finset.mem_inter.mp (P.vertex_mem t)).2,(Finset.mem_inter.mp (P.vertex_mem (d t))).2,
        (Finset.mem_inter.mp (P.vertex_mem (d (d t)))).2⟩
    rw [no_shell_face M P size hb whole] at pure
    exact Finset.notMem_empty f pure
  rcases DiskCovering.N30.Lower.Classification.TwoDeepEdge.short_order size P.vertex (VoronoiAdjacent D.center)
    (DiskCovering.N30.Lower.Classification.NineRimChords.short_chords D hU P size wind) i j side with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact (cut i (h ▸ side)).elim
  · exact (cut j (h ▸ side.symm)).elim

def residual : Finset M.diagram.Face :=
  layer M.diagram (interiorSites M.diagram.center) 3\DiskCovering.N30.Lower.Classification.TwoDeepEdge.used M.diagram P

theorem residual_four (size : P.size=9) (hb : M.diagram.B≤18)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (count : (originalBlock M.root).card=12) : (residual M P).card=4 := by
  let D:=M.diagram
  have free:=no_shell_face M P size hb whole
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [whole]; exact Finset.sdiff_subset
  have cnt:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep sub (by omega) P
  have inc : DiskCovering.N30.Lower.Classification.TwoDeepEdge.used D P⊆layer D (interiorSites D.center) 3:=by
    intro f h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact (core_iff D _).mpr (whole ▸ P.inside_subset i)
  rw [residual,Finset.card_sdiff_of_subset inc,DiskCovering.N30.Lower.Classification.TwoDeepEdge.used,Finset.card_image_of_injective _
    (B17Profile.Path.SeventeenProfile.inside_injective M P whole free),Finset.card_univ,Fintype.card_fin,core_card,←whole]
  omega

theorem two_deep_labels (size : P.size=9) (hb : M.diagram.B≤18)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {f : M.diagram.Face} (hf : f∈residual M P) :
    ∃ u∈f.val∩deepSites M.diagram.center,∃ v∈f.val∩deepSites M.diagram.center,u≠v := by
  let D:=M.diagram
  let Z:=deepSites D.center
  obtain ⟨core,unused⟩:=Finset.mem_sdiff.mp hf
  have inside:=(core_iff D f).mp core
  by_contra! none
  have small : (f.val∩Z).card≤1:=Finset.card_le_one.mpr (by intro u hu v hv;exact none u hu v hv)
  have split:=Finset.card_sdiff_add_card_inter f.val Z
  obtain ⟨u,hu,v,hv,uv⟩:=Finset.one_lt_card.mp
    (show 1<(f.val\Z).card by have h:=f.card; omega)
  have identify (v : Fin D.m) (hv : v∈f.val\Z) : ∃ i : Fin P.size,P.vertex i=v:=by
    obtain ⟨vf,out⟩:=Finset.mem_sdiff.mp hv
    have sh : v∈shellSites D.center:=by by_contra no;exact out (Finset.mem_sdiff.mpr ⟨inside vf,no⟩)
    have both : v∈originalBlock M.root∩shellSites D.center:=Finset.mem_inter.mpr ⟨whole.symm ▸ inside vf,sh⟩
    rw [←P.vertex_image] at both
    obtain ⟨i,_,e⟩:=Finset.mem_image.mp both
    exact ⟨i,e⟩
  obtain ⟨i,ie⟩:=identify u hu
  obtain ⟨j,je⟩:=identify v hv
  have af:=Finset.mem_sdiff.mp hu |>.1
  have bf:=Finset.mem_sdiff.mp hv |>.1
  have qq:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f uv af bf
  rw [←ie,←je] at qq
  have FF:=whole.symm ▸ inside
  rcases bare_rim M P size hb whole i j qq with e|e
  · exact unused (DiskCovering.N30.Lower.Classification.TwoDeepEdge.in_used D (originalBlock_subset M.root) P f FF i (ie.symm ▸ af)
      (e ▸ (je.symm ▸ bf)))
  · exact unused (DiskCovering.N30.Lower.Classification.TwoDeepEdge.in_used D (originalBlock_subset M.root) P f FF j (je.symm ▸ bf)
      (e ▸ (ie.symm ▸ af)))

end
end DiskCovering.N30.Lower.Classification.EighteenEar
