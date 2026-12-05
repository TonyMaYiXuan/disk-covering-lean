module

public import DiskCovering.N21.Lower.Residual.B14SharedData
public import DiskCovering.N21.Lower.Residual.B14CommonChecks
public import DiskCovering.Exact.Certificate.FiniteBucketCheck

@[expose] public section

namespace DiskCovering.N21.Residual.B14SharedChecks
open scoped BigOperators

/-- The response is constructed once.  The matrix, all 1092 capped-vertex
checks and the independently checked minimum scans stay in integers. -/
def check (s : Fin 16879) : Bool :=
  let nums := B14SharedData.responseNumerators s
  B14Common.integerCheck (fun k => nums.getD k.val 0)

def bucket (s : Fin 16879) : Fin 33 := ⟨s.val / 512,by omega⟩
def blockCheck : Fin 33 → Bool :=
  FiniteBucketCheck.check (List.finRange 16879) bucket check

theorem checked_of_blocks (h : ∀ s, blockCheck s = true) (i : Fin 16879) : check i = true :=
  FiniteBucketCheck.item_of_blocks (bucket := bucket) h (List.mem_finRange i)

theorem sound (s : Fin 16879) (h : check s = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (CappedMatrix.cap : ℝ))
    (hs : ∑ i, x i = 1) :
    ((B14Common.U ^ 2 : ℚ) : ℝ) <
      weightedEnergy B14Common.pairs (fun k => (B14SharedData.response s k : ℝ))
        (AngleEnergy.point (B14Common.angles (B14SharedData.response s)) x) := by
  exact B14Common.integerCheck_sound
    (fun k => (B14SharedData.responseNumerators s).getD k.val 0) h x hx hc hs
end DiskCovering.N21.Residual.B14SharedChecks
