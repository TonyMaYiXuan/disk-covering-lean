module

public import DiskCovering.N26.Configuration
public import DiskCovering.N26.Root.FrozenGeometry

public section

namespace DiskCovering.N26.Candidate.StationaryLift

open scoped Matrix

/-- Coordinate projections connecting the geometric reaction to the interval tape. -/
theorem tape_c0 (z : Root.Variables) : (Root.quarter z).c0 = (Root.Tape.w6 z, Root.Tape.w25 z) := rfl
theorem tape_c1 (z : Root.Variables) : (Root.quarter z).c1 = (Root.Tape.w9 z, Root.Tape.w16 z) := rfl
theorem tape_c2 (z : Root.Variables) : (Root.quarter z).c2 = (Root.Tape.w48 z, Root.Tape.w49 z) := rfl
theorem tape_c3 (z : Root.Variables) : (Root.quarter z).c3 = (Root.Tape.w83 z, Root.Tape.w84 z) := rfl
theorem tape_c4 (z : Root.Variables) : (Root.quarter z).c4 = (Root.Tape.w25 z, Root.Tape.w100 z) := rfl
theorem tape_c16 (z : Root.Variables) : (Root.quarter z).c16 = (Root.Tape.w0 z, Root.Tape.w25 z) := rfl
theorem tape_c17 (z : Root.Variables) : (Root.quarter z).c17 = (Root.Tape.w18 z, Root.Tape.w24 z) := rfl
theorem tape_c18 (z : Root.Variables) : (Root.quarter z).c18 = (Root.Tape.w25 z, Root.Tape.w29 z) := rfl
theorem tape_c24 (z : Root.Variables) : (Root.quarter z).c24 = (Root.Tape.w1 z, Root.Tape.w25 z) := rfl
theorem tape_q0 (z : Root.Variables) : (Root.quarter z).q0 = (Root.Tape.w6 z, Root.Tape.w3 z) := rfl
theorem tape_q1 (z : Root.Variables) : (Root.quarter z).q1 = (Root.Tape.w40 z, Root.Tape.w41 z) := rfl
theorem tape_q2 (z : Root.Variables) : (Root.quarter z).q2 = (Root.Tape.w60 z, Root.Tape.w61 z) := rfl
theorem tape_q3 (z : Root.Variables) : (Root.quarter z).q3 = (Root.Tape.w95 z, Root.Tape.w96 z) := rfl

/-- The geometric orbit order expressed in the same coordinate tape. -/
theorem centersAt_tape (z : Root.Variables) :
    centersAt z = ![(Root.Tape.w6 z, Root.Tape.w25 z), (Root.Tape.w9 z, Root.Tape.w16 z),
      (Root.Tape.w48 z, Root.Tape.w49 z), (Root.Tape.w83 z, Root.Tape.w84 z),
      (Root.Tape.w25 z, Root.Tape.w100 z), (-Root.Tape.w83 z, Root.Tape.w84 z),
      (-Root.Tape.w48 z, Root.Tape.w49 z), (-Root.Tape.w9 z, Root.Tape.w16 z),
      (-Root.Tape.w6 z, Root.Tape.w25 z), (-Root.Tape.w9 z, -Root.Tape.w16 z),
      (-Root.Tape.w48 z, -Root.Tape.w49 z), (-Root.Tape.w83 z, -Root.Tape.w84 z),
      (Root.Tape.w25 z, -Root.Tape.w100 z), (Root.Tape.w83 z, -Root.Tape.w84 z),
      (Root.Tape.w48 z, -Root.Tape.w49 z), (Root.Tape.w9 z, -Root.Tape.w16 z),
      (Root.Tape.w0 z, Root.Tape.w25 z), (Root.Tape.w18 z, Root.Tape.w24 z),
      (Root.Tape.w25 z, Root.Tape.w29 z), (-Root.Tape.w18 z, Root.Tape.w24 z),
      (-Root.Tape.w0 z, Root.Tape.w25 z), (-Root.Tape.w18 z, -Root.Tape.w24 z),
      (Root.Tape.w25 z, -Root.Tape.w29 z), (Root.Tape.w18 z, -Root.Tape.w24 z),
      (Root.Tape.w1 z, Root.Tape.w25 z), (-Root.Tape.w1 z, Root.Tape.w25 z)] := by
  simp only [centersAt, tape_c0, tape_c1, tape_c16, tape_c17, tape_c18, tape_c2, tape_c24, tape_c3, tape_c4, reflectX, reflectY, antipode]

/-- The geometric orbit order expressed in the same coordinate tape. -/
theorem anchorsAt_tape (z : Root.Variables) :
    anchorsAt z = ![(Root.Tape.w6 z, Root.Tape.w3 z), (Root.Tape.w40 z, Root.Tape.w41 z),
      (Root.Tape.w60 z, Root.Tape.w61 z), (Root.Tape.w95 z, Root.Tape.w96 z),
      (-Root.Tape.w95 z, Root.Tape.w96 z), (-Root.Tape.w60 z, Root.Tape.w61 z),
      (-Root.Tape.w40 z, Root.Tape.w41 z), (-Root.Tape.w6 z, Root.Tape.w3 z),
      (-Root.Tape.w6 z, -Root.Tape.w3 z), (-Root.Tape.w40 z, -Root.Tape.w41 z),
      (-Root.Tape.w60 z, -Root.Tape.w61 z), (-Root.Tape.w95 z, -Root.Tape.w96 z),
      (Root.Tape.w95 z, -Root.Tape.w96 z), (Root.Tape.w60 z, -Root.Tape.w61 z),
      (Root.Tape.w40 z, -Root.Tape.w41 z), (Root.Tape.w6 z, -Root.Tape.w3 z)] := by
  simp only [anchorsAt, tape_q0, tape_q1, tape_q2, tape_q3, reflectX, reflectY, antipode]

end DiskCovering.N26.Candidate.StationaryLift
