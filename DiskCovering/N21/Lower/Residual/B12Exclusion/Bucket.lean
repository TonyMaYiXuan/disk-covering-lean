module

public import DiskCovering.Exact.Certificate.FiniteBucketCheck
public import DiskCovering.N21.Lower.Residual.B12Data

@[expose] public section

/-! Independently resumable checks of all 38 original B12 certificates. -/
namespace DiskCovering.N21.Lower.Residual.B12Exclusion

def bucket (j : Fin 38) : Fin 5 := ⟨j.val / 8, by omega⟩
def blockCheck : Fin 5 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 38) bucket (fun j => DiskCovering.N21.Lower.Residual.B12Data.check j)

/-- Every original certificate is checked when all five blocks pass. -/
theorem check_of_blocks
    (h0 : blockCheck 0 = true) (h1 : blockCheck 1 = true)
    (h2 : blockCheck 2 = true) (h3 : blockCheck 3 = true)
    (h4 : blockCheck 4 = true) (j : Fin 38) : DiskCovering.N21.Lower.Residual.B12Data.check j = true := by
  have h : ∀ i, blockCheck i = true := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact Exact.Certificate.FiniteBucketCheck.item_of_blocks (bucket := bucket) h (List.mem_finRange j)

end DiskCovering.N21.Lower.Residual.B12Exclusion
