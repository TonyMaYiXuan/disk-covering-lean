module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CanonicalWord

@[expose] public section

/-! The whole-circle six/eight-rod rows hold after choosing a single
physical relabeling that minimizes the word. No circular enumeration of
physical positions is needed in any of the numerical certificates. -/

namespace DiskCovering.N25.B15.NineExterior.CanonicalWindows

open Classification CentralPatchBoundary SwitchPaths WindowProgram WindowReplay CanonicalWord
open scoped BigOperators

private theorem carries_rim (m : BoundaryPhase.CyclicMap 9) {i j : Fin 9}
    (h : NineCore.rimEdge (NineCore.shellVertex i) (NineCore.shellVertex j)) :
    NineCore.rimEdge (NineCore.shellVertex (Relabel.rim m i)) (NineCore.shellVertex (Relabel.rim m j)) := by
  have := i.isLt
  have := j.isLt
  have := m.shift.isLt
  have hi := (Relabel.rim m i).isLt
  have hj := (Relabel.rim m j).isLt
  refine ⟨hi,hj,?_⟩
  obtain h|h := h.2.2
  all_goals
    cases hr : m.reversed <;>
      simp only [NineCore.shellVertex,Relabel.rim,BoundaryPhase.CyclicMap.index,Fin.val_mk,
        hr,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> omega

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

def edge (m : BoundaryPhase.CyclicMap 9) (j : Fin 9) := PhysicalWord.edge C D P (Relabel.rim m j)

theorem chart (m : BoundaryPhase.CyclicMap 9) (rev : Bool)
    (short : ∀i,PhysicalWord.word (PhysicalWord.supporter C D P hB) rev i≤4) :
    let a := Relabel.supports C D P hB m
    let b := orientation m rev
    AttachedAt C D (edge C D P m) (SectorWord.raw C D P hB rev short)
      (SectorWord.layout (PhysicalWord.word a b) (PhysicalWord.order a b) ∅ ∅) := by
  let s := PhysicalWord.supporter C D P hB
  let a := Relabel.supports C D P hB m
  let b := orientation m rev
  let w := PhysicalWord.word a b
  let raw := SectorWord.raw C D P hB rev short
  have transport := SectorWord.chart C D P hB rev short
  have actualFeet (z : Fin 9 → Fin 15) (r : Bool) :
      SectorWord.endpoint (PhysicalWord.order z r) (PhysicalWord.word z r)=z := by
    funext i
    apply Fin.ext
    exact PhysicalWord.original_end z r i
  constructor
  · intro j
    have left := transport.first (Relabel.rim m j)
    simp only [SectorWord.layout,actualFeet] at left
    simp only [SectorWord.layout,actualFeet]
    change (SectorWord.first (fun i => s (Relabel.edgeLabel m i)) b j).val=_
    rw [first_shift]
    exact left
  · intro j
    have left := transport.width (Relabel.rim m j)
    have word := congrFun (physical_shift s m rev) j
    exact word.trans left
  · intro i j ok
    have h : NineCore.Adj ∅ ∅ (NineCore.shellVertex i) (NineCore.shellVertex j) := of_decide_eq_true ok
    have hr : NineCore.rimEdge (NineCore.shellVertex i) (NineCore.shellVertex j) :=
      (NineCore.rimEdge_iff _ _).mp (by simpa [NineCore.Adj,NineCore.edges] using h)
    have ge := NineCore.Actual.graph_rim C D P _ _ (carries_rim m hr)
    change UnitDiskVoronoi.VoronoiAdjacent C.center (NineCore.Actual.label C D P (NineCore.shellVertex (Relabel.rim m i)))
      (NineCore.Actual.label C D P (NineCore.shellVertex (Relabel.rim m j))) at ge
    simp only [NineCore.Actual.label_shell] at ge
    exact ge

theorem feasible (two : TwoSteps C) (m : BoundaryPhase.CyclicMap 9) (rev : Bool)
    (short : ∀i,PhysicalWord.word (PhysicalWord.supporter C D P hB) rev i≤4) :
    let w := Relabel.word C D P hB m (orientation m rev)
    fails (program (NormalizedWindows.normalized w ∅ ∅))=false := by
  let a := Relabel.supports C D P hB m
  let b := orientation m rev
  let w := PhysicalWord.word a b
  have small (i : Fin 9) : w i≤4 := by
    rw [show w=atShell m (PhysicalWord.word (PhysicalWord.supporter C D P hB) rev) from
      physical_shift (PhysicalWord.supporter C D P hB) m rev]
    exact short _
  cases h : fails (program (NormalizedWindows.normalized w ∅ ∅))
  · exact h
  · exact (NormalizedWindows.excludes_at C D P hB two (chart C D P hB m rev short)
    (PhysicalWord.seam a b) small h).elim

end
end DiskCovering.N25.B15.NineExterior.CanonicalWindows
