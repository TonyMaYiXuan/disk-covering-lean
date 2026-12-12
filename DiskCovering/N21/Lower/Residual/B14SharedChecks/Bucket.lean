module

public import DiskCovering.N21.Lower.Residual.B14SharedData
public import DiskCovering.N21.Lower.Residual.B14CommonChecks
public import DiskCovering.Exact.Certificate.FiniteBucketCheck

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B14SharedChecks
open Energy.Graph (weightedEnergy)
open scoped BigOperators

/-- The response is constructed once.  The matrix, all 1092 capped-vertex
checks and the independently checked minimum scans stay in integers. -/
def check (s : Fin 16879) : Bool :=
  let nums := DiskCovering.N21.Lower.Residual.B14SharedData.responseNumerators s
  DiskCovering.N21.Lower.Residual.B14Common.integerCheck (fun k => nums.getD k.val 0)

def bucket (s : Fin 16879) : Fin 33 := ⟨s.val / 512,by omega⟩
def blockCheck : Fin 33 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 16879) bucket check

theorem checked_of_blocks (h : ∀ s, blockCheck s = true) (i : Fin 16879) : check i = true :=
  Exact.Certificate.FiniteBucketCheck.item_of_blocks (bucket := bucket) h (List.mem_finRange i)

theorem sound (s : Fin 16879) (h : check s = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (DiskCovering.N21.Lower.Residual.CappedMatrix.cap : ℝ))
    (hs : ∑ i, x i = 1) :
    ((DiskCovering.N21.Lower.Residual.B14Common.U ^ 2 : ℚ) : ℝ) <
      weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs (fun k => (DiskCovering.N21.Lower.Residual.B14SharedData.response s k : ℝ))
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles (DiskCovering.N21.Lower.Residual.B14SharedData.response s)) x) := by
  exact DiskCovering.N21.Lower.Residual.B14Common.integerCheck_sound
    (fun k => (DiskCovering.N21.Lower.Residual.B14SharedData.responseNumerators s).getD k.val 0) h x hx hc hs
end DiskCovering.N21.Lower.Residual.B14SharedChecks
