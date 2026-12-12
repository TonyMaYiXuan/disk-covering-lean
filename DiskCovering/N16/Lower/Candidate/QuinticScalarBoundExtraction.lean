module

public import DiskCovering.N16.Lower.Candidate.QuinticScalarBoundsCheck

@[expose] public section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarBoundExtraction

open DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding

/- Extract one entry from the accepted gate without evaluating its closed
235,872-entry Boolean again. Only one loop equation is opened per step. -/
attribute [local irreducible] scalarBoundCheckFast

private theorem and_loop_entry (bound : Nat) (entry loop : Nat → Bool)
    (step : ∀ i, i < bound → loop i = (entry i && loop (i+1)))
    (start n : Nat) (hn : start+n < bound) (accepted : loop start = true) :
    entry (start+n) = true := by
  induction n generalizing start with
  | zero =>
      have hi : start < bound := by omega
      have hs := Bool.and_eq_true_iff.mp ((step start hi).symm.trans accepted)
      simpa only [Nat.add_zero] using hs.1
  | succ n ih =>
      have hi : start < bound := by omega
      have hs := Bool.and_eq_true_iff.mp ((step start hi).symm.trans accepted)
      have hnext := ih (start+1) (by omega) hs.2
      have hindex : start+1+n = start+(n+1) := by omega
      simpa only [hindex] using hnext

private theorem row_step (b e : Nat) (he : e < 54) :
    allScalarBoundsCheckFast.loopB.loopE b e =
      (scalarBoundCheckFast b e && allScalarBoundsCheckFast.loopB.loopE b (e+1)) := by
  rw [allScalarBoundsCheckFast.loopB.loopE.eq_1, dite_eq_left he]

private theorem block_step (b : Nat) (hb : b < 4368) :
    allScalarBoundsCheckFast.loopB b =
      (allScalarBoundsCheckFast.loopB.loopE b 0 && allScalarBoundsCheckFast.loopB (b+1)) := by
  rw [allScalarBoundsCheckFast.loopB.eq_1, dite_eq_left hb]

theorem scalarBoundCheckFast_of_actual (b e : Nat)
    (hb : b < 4368) (he : e < 54) :
    scalarBoundCheckFast b e = true := by
  have hglobal : allScalarBoundsCheckFast.loopB 0 = true :=
    allScalarBoundsCheckFast_true
  have hrow := and_loop_entry 4368
    (fun b => allScalarBoundsCheckFast.loopB.loopE b 0)
    allScalarBoundsCheckFast.loopB block_step 0 b (by simpa using hb) hglobal
  have hrow' : allScalarBoundsCheckFast.loopB.loopE b 0 = true := by
    simpa only [Nat.zero_add] using hrow
  have hentry := and_loop_entry 54 (scalarBoundCheckFast b)
    (allScalarBoundsCheckFast.loopB.loopE b) (row_step b) 0 e
    (by simpa using he) hrow'
  simpa only [Nat.zero_add] using hentry

end DiskCovering.N16.Lower.Candidate.QuinticScalarBoundExtraction
