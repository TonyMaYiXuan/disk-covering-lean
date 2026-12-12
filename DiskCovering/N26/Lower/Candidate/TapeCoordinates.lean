module

public import DiskCovering.N26.Configuration
public import DiskCovering.N26.Root.FrozenGeometry

public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift
open DiskCovering.N26.Root (reflectX reflectY antipode centersAt anchorsAt)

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
@[expose] noncomputable def centersAtTapeImpl (z : Root.Variables) : Fin 26 → Point := (fun k => match k.val with
  | 0 => (Root.Tape.w6 z, Root.Tape.w25 z)
  | 1 => (Root.Tape.w9 z, Root.Tape.w16 z)
  | 2 => (Root.Tape.w48 z, Root.Tape.w49 z)
  | 3 => (Root.Tape.w83 z, Root.Tape.w84 z)
  | 4 => (Root.Tape.w25 z, Root.Tape.w100 z)
  | 5 => (-Root.Tape.w83 z, Root.Tape.w84 z)
  | 6 => (-Root.Tape.w48 z, Root.Tape.w49 z)
  | 7 => (-Root.Tape.w9 z, Root.Tape.w16 z)
  | 8 => (-Root.Tape.w6 z, Root.Tape.w25 z)
  | 9 => (-Root.Tape.w9 z, -Root.Tape.w16 z)
  | 10 => (-Root.Tape.w48 z, -Root.Tape.w49 z)
  | 11 => (-Root.Tape.w83 z, -Root.Tape.w84 z)
  | 12 => (Root.Tape.w25 z, -Root.Tape.w100 z)
  | 13 => (Root.Tape.w83 z, -Root.Tape.w84 z)
  | 14 => (Root.Tape.w48 z, -Root.Tape.w49 z)
  | 15 => (Root.Tape.w9 z, -Root.Tape.w16 z)
  | 16 => (Root.Tape.w0 z, Root.Tape.w25 z)
  | 17 => (Root.Tape.w18 z, Root.Tape.w24 z)
  | 18 => (Root.Tape.w25 z, Root.Tape.w29 z)
  | 19 => (-Root.Tape.w18 z, Root.Tape.w24 z)
  | 20 => (-Root.Tape.w0 z, Root.Tape.w25 z)
  | 21 => (-Root.Tape.w18 z, -Root.Tape.w24 z)
  | 22 => (Root.Tape.w25 z, -Root.Tape.w29 z)
  | 23 => (Root.Tape.w18 z, -Root.Tape.w24 z)
  | 24 => (Root.Tape.w1 z, Root.Tape.w25 z)
  | _ => (-Root.Tape.w1 z, Root.Tape.w25 z))
@[simp] theorem centersAtTapeImpl_0 (z : Root.Variables) : centersAtTapeImpl z 0 = (Root.Tape.w6 z, Root.Tape.w25 z) := rfl
@[simp] theorem centersAtTapeImpl_1 (z : Root.Variables) : centersAtTapeImpl z 1 = (Root.Tape.w9 z, Root.Tape.w16 z) := rfl
@[simp] theorem centersAtTapeImpl_2 (z : Root.Variables) : centersAtTapeImpl z 2 = (Root.Tape.w48 z, Root.Tape.w49 z) := rfl
@[simp] theorem centersAtTapeImpl_3 (z : Root.Variables) : centersAtTapeImpl z 3 = (Root.Tape.w83 z, Root.Tape.w84 z) := rfl
@[simp] theorem centersAtTapeImpl_4 (z : Root.Variables) : centersAtTapeImpl z 4 = (Root.Tape.w25 z, Root.Tape.w100 z) := rfl
@[simp] theorem centersAtTapeImpl_5 (z : Root.Variables) : centersAtTapeImpl z 5 = (-Root.Tape.w83 z, Root.Tape.w84 z) := rfl
@[simp] theorem centersAtTapeImpl_6 (z : Root.Variables) : centersAtTapeImpl z 6 = (-Root.Tape.w48 z, Root.Tape.w49 z) := rfl
@[simp] theorem centersAtTapeImpl_7 (z : Root.Variables) : centersAtTapeImpl z 7 = (-Root.Tape.w9 z, Root.Tape.w16 z) := rfl
@[simp] theorem centersAtTapeImpl_8 (z : Root.Variables) : centersAtTapeImpl z 8 = (-Root.Tape.w6 z, Root.Tape.w25 z) := rfl
@[simp] theorem centersAtTapeImpl_9 (z : Root.Variables) : centersAtTapeImpl z 9 = (-Root.Tape.w9 z, -Root.Tape.w16 z) := rfl
@[simp] theorem centersAtTapeImpl_10 (z : Root.Variables) : centersAtTapeImpl z 10 = (-Root.Tape.w48 z, -Root.Tape.w49 z) := rfl
@[simp] theorem centersAtTapeImpl_11 (z : Root.Variables) : centersAtTapeImpl z 11 = (-Root.Tape.w83 z, -Root.Tape.w84 z) := rfl
@[simp] theorem centersAtTapeImpl_12 (z : Root.Variables) : centersAtTapeImpl z 12 = (Root.Tape.w25 z, -Root.Tape.w100 z) := rfl
@[simp] theorem centersAtTapeImpl_13 (z : Root.Variables) : centersAtTapeImpl z 13 = (Root.Tape.w83 z, -Root.Tape.w84 z) := rfl
@[simp] theorem centersAtTapeImpl_14 (z : Root.Variables) : centersAtTapeImpl z 14 = (Root.Tape.w48 z, -Root.Tape.w49 z) := rfl
@[simp] theorem centersAtTapeImpl_15 (z : Root.Variables) : centersAtTapeImpl z 15 = (Root.Tape.w9 z, -Root.Tape.w16 z) := rfl
@[simp] theorem centersAtTapeImpl_16 (z : Root.Variables) : centersAtTapeImpl z 16 = (Root.Tape.w0 z, Root.Tape.w25 z) := rfl
@[simp] theorem centersAtTapeImpl_17 (z : Root.Variables) : centersAtTapeImpl z 17 = (Root.Tape.w18 z, Root.Tape.w24 z) := rfl
@[simp] theorem centersAtTapeImpl_18 (z : Root.Variables) : centersAtTapeImpl z 18 = (Root.Tape.w25 z, Root.Tape.w29 z) := rfl
@[simp] theorem centersAtTapeImpl_19 (z : Root.Variables) : centersAtTapeImpl z 19 = (-Root.Tape.w18 z, Root.Tape.w24 z) := rfl
@[simp] theorem centersAtTapeImpl_20 (z : Root.Variables) : centersAtTapeImpl z 20 = (-Root.Tape.w0 z, Root.Tape.w25 z) := rfl
@[simp] theorem centersAtTapeImpl_21 (z : Root.Variables) : centersAtTapeImpl z 21 = (-Root.Tape.w18 z, -Root.Tape.w24 z) := rfl
@[simp] theorem centersAtTapeImpl_22 (z : Root.Variables) : centersAtTapeImpl z 22 = (Root.Tape.w25 z, -Root.Tape.w29 z) := rfl
@[simp] theorem centersAtTapeImpl_23 (z : Root.Variables) : centersAtTapeImpl z 23 = (Root.Tape.w18 z, -Root.Tape.w24 z) := rfl
@[simp] theorem centersAtTapeImpl_24 (z : Root.Variables) : centersAtTapeImpl z 24 = (Root.Tape.w1 z, Root.Tape.w25 z) := rfl
@[simp] theorem centersAtTapeImpl_25 (z : Root.Variables) : centersAtTapeImpl z 25 = (-Root.Tape.w1 z, Root.Tape.w25 z) := rfl
theorem centersAt_tape (z : Root.Variables) : centersAt z = centersAtTapeImpl z := by
  funext k; fin_cases k <;> simp [centersAt, tape_c0, tape_c1, tape_c16, tape_c17, tape_c18, tape_c2, tape_c24, tape_c3, tape_c4, reflectX, reflectY, antipode]

/-- The geometric orbit order expressed in the same coordinate tape. -/
@[expose] noncomputable def anchorsAtTapeImpl (z : Root.Variables) : Fin 16 → Point := (fun k => match k.val with
  | 0 => (Root.Tape.w6 z, Root.Tape.w3 z)
  | 1 => (Root.Tape.w40 z, Root.Tape.w41 z)
  | 2 => (Root.Tape.w60 z, Root.Tape.w61 z)
  | 3 => (Root.Tape.w95 z, Root.Tape.w96 z)
  | 4 => (-Root.Tape.w95 z, Root.Tape.w96 z)
  | 5 => (-Root.Tape.w60 z, Root.Tape.w61 z)
  | 6 => (-Root.Tape.w40 z, Root.Tape.w41 z)
  | 7 => (-Root.Tape.w6 z, Root.Tape.w3 z)
  | 8 => (-Root.Tape.w6 z, -Root.Tape.w3 z)
  | 9 => (-Root.Tape.w40 z, -Root.Tape.w41 z)
  | 10 => (-Root.Tape.w60 z, -Root.Tape.w61 z)
  | 11 => (-Root.Tape.w95 z, -Root.Tape.w96 z)
  | 12 => (Root.Tape.w95 z, -Root.Tape.w96 z)
  | 13 => (Root.Tape.w60 z, -Root.Tape.w61 z)
  | 14 => (Root.Tape.w40 z, -Root.Tape.w41 z)
  | _ => (Root.Tape.w6 z, -Root.Tape.w3 z))
@[simp] theorem anchorsAtTapeImpl_0 (z : Root.Variables) : anchorsAtTapeImpl z 0 = (Root.Tape.w6 z, Root.Tape.w3 z) := rfl
@[simp] theorem anchorsAtTapeImpl_1 (z : Root.Variables) : anchorsAtTapeImpl z 1 = (Root.Tape.w40 z, Root.Tape.w41 z) := rfl
@[simp] theorem anchorsAtTapeImpl_2 (z : Root.Variables) : anchorsAtTapeImpl z 2 = (Root.Tape.w60 z, Root.Tape.w61 z) := rfl
@[simp] theorem anchorsAtTapeImpl_3 (z : Root.Variables) : anchorsAtTapeImpl z 3 = (Root.Tape.w95 z, Root.Tape.w96 z) := rfl
@[simp] theorem anchorsAtTapeImpl_4 (z : Root.Variables) : anchorsAtTapeImpl z 4 = (-Root.Tape.w95 z, Root.Tape.w96 z) := rfl
@[simp] theorem anchorsAtTapeImpl_5 (z : Root.Variables) : anchorsAtTapeImpl z 5 = (-Root.Tape.w60 z, Root.Tape.w61 z) := rfl
@[simp] theorem anchorsAtTapeImpl_6 (z : Root.Variables) : anchorsAtTapeImpl z 6 = (-Root.Tape.w40 z, Root.Tape.w41 z) := rfl
@[simp] theorem anchorsAtTapeImpl_7 (z : Root.Variables) : anchorsAtTapeImpl z 7 = (-Root.Tape.w6 z, Root.Tape.w3 z) := rfl
@[simp] theorem anchorsAtTapeImpl_8 (z : Root.Variables) : anchorsAtTapeImpl z 8 = (-Root.Tape.w6 z, -Root.Tape.w3 z) := rfl
@[simp] theorem anchorsAtTapeImpl_9 (z : Root.Variables) : anchorsAtTapeImpl z 9 = (-Root.Tape.w40 z, -Root.Tape.w41 z) := rfl
@[simp] theorem anchorsAtTapeImpl_10 (z : Root.Variables) : anchorsAtTapeImpl z 10 = (-Root.Tape.w60 z, -Root.Tape.w61 z) := rfl
@[simp] theorem anchorsAtTapeImpl_11 (z : Root.Variables) : anchorsAtTapeImpl z 11 = (-Root.Tape.w95 z, -Root.Tape.w96 z) := rfl
@[simp] theorem anchorsAtTapeImpl_12 (z : Root.Variables) : anchorsAtTapeImpl z 12 = (Root.Tape.w95 z, -Root.Tape.w96 z) := rfl
@[simp] theorem anchorsAtTapeImpl_13 (z : Root.Variables) : anchorsAtTapeImpl z 13 = (Root.Tape.w60 z, -Root.Tape.w61 z) := rfl
@[simp] theorem anchorsAtTapeImpl_14 (z : Root.Variables) : anchorsAtTapeImpl z 14 = (Root.Tape.w40 z, -Root.Tape.w41 z) := rfl
@[simp] theorem anchorsAtTapeImpl_15 (z : Root.Variables) : anchorsAtTapeImpl z 15 = (Root.Tape.w6 z, -Root.Tape.w3 z) := rfl
theorem anchorsAt_tape (z : Root.Variables) : anchorsAt z = anchorsAtTapeImpl z := by
  funext k; fin_cases k <;> simp [anchorsAt, tape_q0, tape_q1, tape_q2, tape_q3, reflectX, reflectY, antipode]

end DiskCovering.N26.Lower.Candidate.StationaryLift
