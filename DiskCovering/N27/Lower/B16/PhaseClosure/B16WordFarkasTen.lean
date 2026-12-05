module

public import DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasData10
meta import DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasData10
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasReduction
meta import DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasReduction

@[expose] public section


/-! Original B16 10-shell whole-word path family and its actual entrance.
Generated finite data are accepted by the SAME source/route/Farkas checker.
The original frontier index list is preserved in full. -/
namespace DiskCovering.N27.PhaseClosure.B16WordFarkasTen
open Classification UnitDiskVoronoi CentralPatchBoundary
open Residual Residual.SourceGraphTransport
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rows_size : B16WordFarkasData10.rows.size = 7052 := by native_decide

def row (i : Fin 7052) : B16WordFarkas.Row :=
  B16WordFarkasData10.rows[i.val]'(by rw [rows_size]; exact i.isLt)

def family : B16WordFarkasReduction.Family 10 where
  count := 7052
  row := row
  remaining := B16WordFarkasData10.remaining
  route := B16WordFarkasData10.route

theorem checked : family.check = true := by native_decide

theorem frontier_size : family.remaining.size = 5326 := by native_decide

noncomputable section

/-- The actual real cover enters the ORIGINAL 5326-word frontier after
all inherited-source and joint-path whole-word exclusions. -/
theorem actual_in_original_frontier {R : ℝ} (C : ActualCompetitor R)
    (D : CentralPatchBoundary.Data C.centers C.block) (hk : D.size = 10)
    (hcount : C.ownerCycle.count = 16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0)
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block) :
    ∃ w : SupportWordCensus.Frame C.ownerCycle.count D.size,
      ∃ base : Fin C.ownerCycle.count, ∃ reverse : Bool,
        Nonempty (FrameGraphTransport.Relabel
          (CanonicalOII.graph 16 (ActualCanonicalTarget.word C D w))
          (ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse) ∧
        ∃ t : Fin family.remaining.size, family.remaining[t.val] = w.index.val :=
  family.actual_remaining checked C D hk hcount hsize ha hp hdeep





end
end DiskCovering.N27.PhaseClosure.B16WordFarkasTen
