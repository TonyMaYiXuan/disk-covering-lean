module

public import DiskCovering.N16.Lower.Candidate.IntegerInverseWitnessBridge

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate


namespace IntegerWitnessBridge

open DiskCovering.N16.Lower.Candidate.IntegerBridge

/-! Final aggregation layer for the scaled checker.

This module is intentionally separate from the verified core bridge.  The
inverse conversion is cached in `Candidate/IntegerInverseWitnessBridge.lean`, so
this file contains only the final finite-witness conjunction.  A clean check
of this module is the acceptance boundary for the integer-to-rational finite
candidate interface; it still does not establish `HarmonicCertificate`.
-/

set_option maxHeartbeats 0 in
theorem rationalWitnessFacts_actual :
    DiskCovering.N16.Lower.Candidate.Certificate.witnessFacts DiskCovering.N16.Lower.Candidate.Certificate.actual := by
  have hw := DiskCovering.N16.Lower.Candidate.IntegerCertificate.check_sound DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual_check
  rcases hw with ⟨htop, ⟨hweight, htarget, hinverse, hresponse, hrod⟩⟩
  have htopRat : DiskCovering.N16.Lower.Candidate.Certificate.topologyFacts
      (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) := by
    rw [toRational_actual]
    decide +kernel
  have hr : DiskCovering.N16.Lower.Candidate.Certificate.witnessFacts
      (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) := by
    refine ⟨rfl, htopRat, weightFacts_of_scaled hweight,
      targetFacts_of_scaled htarget,
      inverseFacts_of_scaled_actual hinverse,
      responseFacts_of_scaled hresponse,
      rodFacts_of_scaled_actual hrod⟩
  simpa only [toRational_actual] using hr

end IntegerWitnessBridge
end DiskCovering.N16.Lower.Candidate
