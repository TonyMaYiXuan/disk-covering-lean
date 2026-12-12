module

public import DiskCovering.Exact.Certificate.FiniteBucketCheck
public import DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate

@[expose] public section

/-! Independent, exhaustive blocks of the original 20-center Bool gate. -/

namespace DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate

def centerBucket (i : Fin 20) : Fin 5 := ⟨i.val / 4, by omega⟩

def blockCheck : Fin 5 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 20) centerBucket centerAccept

/-- The five finite checks are exactly the original full gate. -/
theorem blocks_eq_check : (List.finRange 5).all blockCheck = check :=
  Exact.Certificate.FiniteBucketCheck.check_all (List.finRange 20) centerBucket centerAccept

end DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate
