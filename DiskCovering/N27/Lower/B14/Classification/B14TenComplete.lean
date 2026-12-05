module

public import DiskCovering.N27.Lower.B14.Classification.B14TenChords

public import DiskCovering.N27.Lower.B14.Area14.ActualRing

@[expose] public section

/-! Complete fourteen-owner, ten-shell exclusion. Every actual reduced
boundary edge receives its original deep third site, all colors use one
enumeration of that physical deep set, and every source shares the same
owner and shell transports. The final full-domain source excludes the
only remaining coloring, with no restriction on outside attachments. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi
open B14TenLayerData BoundarySourceRealization
open scoped Classical
noncomputable section

namespace ChordedTenShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ChordedTenShellDiagram C)

theorem deep_le_three (E : ChordedTenShellDiagram C) : C.blockDeep.card≤3 := by
  have hb := E.base.owner_count
  have hk := E.base.shell_count
  have h := C.actual_four_part_budget
  omega

def palette (v : ↥C.blockDeep) : Fin 3 :=
  ⟨(C.blockDeep.equivFin v).val,lt_of_lt_of_le (C.blockDeep.equivFin v).isLt E.deep_le_three⟩

theorem palette_injective : Function.Injective E.palette := by
  intro a b hab
  apply C.blockDeep.equivFin.injective
  apply Fin.ext
  exact congrArg (fun i : Fin 3 => i.val) hab

def color (j : Fin 10) : Fin 3 := E.palette (E.deepAt j)

def deepForPalette (_E : ChordedTenShellDiagram C) (i : Fin 3) : Fin C.siteCount :=
  if h : i.val<C.blockDeep.card then (C.blockDeep.equivFin.symm ⟨i.val,h⟩).val
  else C.originLabel

theorem deepForPalette_palette (v : ↥C.blockDeep) :
    E.deepForPalette (E.palette v)=v.val := by
  simp [deepForPalette,palette,(C.blockDeep.equivFin v).isLt]

theorem inner_realized (deep : Fin 3 → Fin C.siteCount) (j : Fin 10)
    (hj : j.val < innerSize E.state) (d : Fin 3) (hd : deep d=(E.deepAt j).val) :
    FaceRealized C (E.base.vertex deep) (B14TenLayerData.innerFace E.state j d) := by
  apply face_of_actual C (E.base.vertex deep) _ (E.centralFace j hj)
  intro a ha
  simp only [B14TenLayerData.innerFace,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with ha | ha | ha
  · have he : a=ActualTenShellDiagram.shellLabel (innerA E.state j) := Fin.ext ha
    rw [he,E.base.vertex_shell,E.central_labels]; simp
  · have he : a=ActualTenShellDiagram.shellLabel (innerB E.state j) := Fin.ext ha
    rw [he,E.base.vertex_shell,E.central_labels]; simp
  · have he : a=ActualTenShellDiagram.deepLabel d := Fin.ext ha
    rw [he,E.base.vertex_deep,hd,E.central_labels]; simp

theorem pair_forbidden (e : Fin 307) (he : pairCase e=E.state) :
    E.color (pairEnds e).1≠E.color (pairEnds e).2 := by
  intro hc
  have hsame : E.deepAt (pairEnds e).1=E.deepAt (pairEnds e).2 := E.palette_injective hc
  have hb := pair_bounds e
  rw [he] at hb
  let deep : Fin 3 → Fin C.siteCount := fun _ => (E.deepAt (pairEnds e).1).val
  apply E.base.source_excluded (pairSource e) deep
  rw [pair_source_faces,he]
  intro f hf
  rcases Finset.mem_union.mp hf with hbase | hinner
  · exact E.base_realized deep f hbase
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hinner
    rcases hinner with rfl | rfl
    · exact E.inner_realized deep (pairEnds e).1 hb.1 0 rfl
    · exact E.inner_realized deep (pairEnds e).2 hb.2 0 (congrArg Subtype.val hsame)

theorem proper_colors : ProperColors E.state E.color := by
  intro p hp
  obtain ⟨e,he,hp⟩ := incompatible_complete E.state p hp
  simpa only [hp] using E.pair_forbidden e he

theorem excluded (E : ChordedTenShellDiagram C) : False := by
  obtain ⟨hstate,p,hcolors⟩ := colors_complete E.state E.color E.proper_colors
  let deep : Fin 3 → Fin C.siteCount := fun i => E.deepForPalette (colorPerm p i)
  apply E.base.source_excluded 555 deep
  rw [final_source_faces]
  intro f hf
  rcases Finset.mem_union.mp hf with hbase | hinner
  · rw [← hstate] at hbase
    exact E.base_realized deep f hbase
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hinner
    have hj : j.val < innerSize E.state := by rw [hstate,final_size]; exact j.isLt
    have hd : deep (finalColors j)=(E.deepAt j).val := by
      have hc := congrFun hcolors j
      change E.palette (E.deepAt j)=colorPerm p (finalColors j) at hc
      simp only [deep,← hc,E.deepForPalette_palette]
    simpa only [hstate] using E.inner_realized deep j hj (finalColors j) hd

end ChordedTenShellDiagram

namespace ActualCompetitor
variable {R : ℝ} (C : ActualCompetitor R)

theorem fourteen_ten_excluded (hB : C.owners.card=14)
    (hk : C.interfaceShell.card=10) : False := by
  by_cases ha : C.outsideBlock.card = 0
  · exact Area14.excluded C C.actualBoundary hB ha (Or.inl (C.actualBoundary_size.trans hk))
  obtain ⟨i,r,hr⟩ := B14TenSupportClassification.actual_survivor C hB hk
  let D : ActualTenShellDiagram C := ⟨hB,hk,i,r,hr⟩
  obtain ⟨E,_⟩ := D.exists_chorded
  exact E.excluded

end ActualCompetitor
end
end DiskCovering.N27.Classification
