module

public import DiskCovering.N25.Lower.Candidate.ExactModel
public import DiskCovering.N25.Lower.Candidate.ExactData
meta import DiskCovering.N25.Lower.Candidate.ExactModel
meta import DiskCovering.N25.Lower.Candidate.ExactData

@[expose] public section

/-! The actual finite check is separated from parameterized semantics. -/
namespace DiskCovering.N25.Lower.Candidate

def actualResponse : ResponseCertificate :=
  ⟨Data.weightWords, Data.responseWords, Data.contactWords⟩

theorem actualResponse_check : checkResponse actualResponse = true := by native_decide

theorem actualResponse_identities : ResponseIdentities actualResponse :=
  responseIdentities_of_check actualResponse actualResponse_check

end DiskCovering.N25.Lower.Candidate
