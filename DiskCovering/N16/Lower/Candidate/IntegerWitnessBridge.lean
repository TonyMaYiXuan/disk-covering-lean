module

public import DiskCovering.N16.Lower.Candidate.IntegerInverseWitnessBridge

@[expose] public section

namespace DiskCovering.N16

open DiskCovering.N16.Classification
namespace Candidate.IntegerWitnessBridge

open Candidate.IntegerBridge

/-! Final aggregation layer for the scaled checker.

This module is intentionally separate from the verified core bridge.  The
inverse conversion is cached in `Candidate/IntegerInverseWitnessBridge.lean`, so
this file contains only the final finite-witness conjunction.  A clean check
of this module is the acceptance boundary for the integer-to-rational finite
candidate interface; it still does not establish `HarmonicCertificate`.
-/

set_option maxHeartbeats 0 in
theorem rationalWitnessFacts_actual :
    Candidate.Certificate.witnessFacts Candidate.Certificate.actual := by
  have hw := Candidate.IntegerCertificate.check_sound Candidate.IntegerCertificate.actual_check
  rcases hw with ⟨htop, ⟨hweight, htarget, hinverse, hresponse, hrod⟩⟩
  have htopRat : Candidate.Certificate.topologyFacts
      (toRational Candidate.IntegerCertificate.actual) := by
    rw [toRational_actual]
    decide +kernel
  have hr : Candidate.Certificate.witnessFacts
      (toRational Candidate.IntegerCertificate.actual) := by
    refine ⟨rfl, htopRat, weightFacts_of_scaled hweight,
      targetFacts_of_scaled htarget,
      inverseFacts_of_scaled_actual hinverse,
      responseFacts_of_scaled hresponse,
      rodFacts_of_scaled_actual hrod⟩
  simpa only [toRational_actual] using hr

end Candidate.IntegerWitnessBridge
end DiskCovering.N16
