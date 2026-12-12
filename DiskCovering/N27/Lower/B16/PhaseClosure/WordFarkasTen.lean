module

public import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasTenData
meta import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasTenData
public import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasReduction
meta import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasReduction

@[expose] public section


/-! Original B16 10-shell whole-word path family and its actual entrance.
Generated finite data are accepted by the SAME source/route/Farkas checker.
The original frontier index list is preserved in full. -/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Elimination.Residual DiskCovering.N27.Lower.Residual Residual.PhaseClosure.SourceGraphTransport
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rows_size : DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasData10.rows.size = 7052 := by native_decide

def row (i : Fin 7052) : Residual.PhaseClosure.B16WordFarkas.Row :=
  DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasData10.rows[i.val]'(by rw [rows_size]; exact i.isLt)

def family : DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasReduction.Family 10 where
  count := 7052
  row := row
  remaining := DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasData10.remaining
  route := DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasData10.route

theorem checked : family.check = true := by native_decide

theorem frontier_size : family.remaining.size = 5326 := by native_decide

noncomputable section

/-- The actual real cover enters the ORIGINAL 5326-word frontier after
all inherited-source and joint-path whole-word exclusions. -/
theorem actual_in_original_frontier {R : ℝ} (C : ActualCompetitor R)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (hk : D.size = 10)
    (hcount : C.ownerCycle.count = 16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block) :
    ∃ w : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size,
      ∃ base : Fin C.ownerCycle.count, ∃ reverse : Bool,
        Nonempty (Residual.PhaseClosure.FrameGraphTransport.Relabel
          (Residual.PhaseClosure.CanonicalOII.graph 16 (Residual.PhaseClosure.ActualCanonicalTarget.word C D w))
          (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse) ∧
        ∃ t : Fin family.remaining.size, family.remaining[t.val] = w.index.val :=
  family.actual_remaining checked C D hk hcount hsize ha hp hdeep





end
end DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen
