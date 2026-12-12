module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CanonicalWord

@[expose] public section

/-! The whole-circle six/eight-rod rows hold after choosing a single
physical relabeling that minimizes the word. No circular enumeration of
physical positions is needed in any of the numerical certificates. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWindows

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowProgram DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord
open scoped BigOperators

private theorem carries_rim (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) {i j : Fin 9}
    (h : Core.NineCore.rimEdge (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j)) :
    Core.NineCore.rimEdge (Core.NineCore.shellVertex (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i)) (Core.NineCore.shellVertex (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m j)) := by
  have := i.isLt
  have := j.isLt
  have := m.shift.isLt
  have hi := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i).isLt
  have hj := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m j).isLt
  refine ⟨hi,hj,?_⟩
  obtain h|h := h.2.2
  all_goals
    cases hr : m.reversed <;>
      simp only [Core.NineCore.shellVertex,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,Fin.val_mk,
        hr,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> omega

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

def edge (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (j : Fin 9) := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m j)

theorem chart (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (rev : Bool)
    (short : ∀i,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev i≤4) :
    let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.supports C D P hB m
    let b := orientation m rev
    AttachedAt C D (edge C D P m) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.raw C D P hB rev short)
      (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word a b) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order a b) ∅ ∅) := by
  let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.supports C D P hB m
  let b := orientation m rev
  let w := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word a b
  let raw := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.raw C D P hB rev short
  have transport := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.chart C D P hB rev short
  have actualFeet (z : Fin 9 → Fin 15) (r : Bool) :
      DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.endpoint (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order z r) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word z r)=z := by
    funext i
    apply Fin.ext
    exact DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.original_end z r i
  constructor
  · intro j
    have left := transport.first (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m j)
    simp only [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout,actualFeet] at left
    simp only [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout,actualFeet]
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.first (fun i => s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.edgeLabel m i)) b j).val=_
    rw [first_shift]
    exact left
  · intro j
    have left := transport.width (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m j)
    have word := congrFun (physical_shift s m rev) j
    exact word.trans left
  · intro i j ok
    have h : Core.NineCore.Adj ∅ ∅ (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j) := of_decide_eq_true ok
    have hr : Core.NineCore.rimEdge (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j) :=
      (Core.NineCore.rimEdge_iff _ _).mp (by simpa [Core.NineCore.Adj,Core.NineCore.edges] using h)
    have ge := Core.NineCore.Actual.graph_rim C D P _ _ (carries_rim m hr)
    change DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent C.center (Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i)))
      (Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m j))) at ge
    simp only [Core.NineCore.Actual.label_shell] at ge
    exact ge

theorem feasible (two : TwoSteps C) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (rev : Bool)
    (short : ∀i,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev i≤4) :
    let w := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.word C D P hB m (orientation m rev)
    fails (program (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.NormalizedWindows.normalized w ∅ ∅))=false := by
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.supports C D P hB m
  let b := orientation m rev
  let w := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word a b
  have small (i : Fin 9) : w i≤4 := by
    rw [show w=atShell m (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev) from
      physical_shift (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) m rev]
    exact short _
  cases h : fails (program (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.NormalizedWindows.normalized w ∅ ∅))
  · exact h
  · exact (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.NormalizedWindows.excludes_at C D P hB two (chart C D P hB m rev short)
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.seam a b) small h).elim

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWindows
