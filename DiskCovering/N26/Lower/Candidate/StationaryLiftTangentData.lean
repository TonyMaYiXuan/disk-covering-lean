module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftWeights
import DiskCovering.N26.Lower.Candidate.TapeCoordinates

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift
open DiskCovering.N26.Root (centersAt anchorsAt)
open Geometry.Basic (cross)
open Root.Tape
noncomputable section

def axis (j : Fin 2) : Fin 3 := j.castAdd 1
def PathD (z : Root.Variables) (j : Fin 2) (p : Root.Variables → Point) (v : Point) : Prop :=
  along (fun y => (p y).1) z (axis j) v.1 ∧ along (fun y => (p y).2) z (axis j) v.2

def centerD0Impl (z : Root.Variables) : Fin 26 → Point := (fun k => match k.val with
  | 0 => (w25 z,w25 z)
  | 1 => (w75 z,w134 z)
  | 2 => (w153 z,w168 z)
  | 3 => (w221 z,w233 z)
  | 4 => (w25 z,w264 z)
  | 5 => (-(w221 z),w233 z)
  | 6 => (-(w153 z),w168 z)
  | 7 => (-(w75 z),w134 z)
  | 8 => (-(w25 z),w25 z)
  | 9 => (-(w75 z),-(w134 z))
  | 10 => (-(w153 z),-(w168 z))
  | 11 => (-(w221 z),-(w233 z))
  | 12 => (w25 z,-(w264 z))
  | 13 => (w221 z,-(w233 z))
  | 14 => (w153 z,-(w168 z))
  | 15 => (w75 z,-(w134 z))
  | 16 => (w4 z,w25 z)
  | 17 => (w75 z,w165 z)
  | 18 => (w25 z,w25 z)
  | 19 => (-(w75 z),w165 z)
  | 20 => (-(w4 z),w25 z)
  | 21 => (-(w75 z),-(w165 z))
  | 22 => (w25 z,-(w25 z))
  | 23 => (w75 z,-(w165 z))
  | 24 => (w25 z,w25 z)
  | _ => (-(w25 z),w25 z))
@[simp] theorem centerD0Impl_0 (z : Root.Variables) : centerD0Impl z 0 = (w25 z,w25 z) := rfl
@[simp] theorem centerD0Impl_1 (z : Root.Variables) : centerD0Impl z 1 = (w75 z,w134 z) := rfl
@[simp] theorem centerD0Impl_2 (z : Root.Variables) : centerD0Impl z 2 = (w153 z,w168 z) := rfl
@[simp] theorem centerD0Impl_3 (z : Root.Variables) : centerD0Impl z 3 = (w221 z,w233 z) := rfl
@[simp] theorem centerD0Impl_4 (z : Root.Variables) : centerD0Impl z 4 = (w25 z,w264 z) := rfl
@[simp] theorem centerD0Impl_5 (z : Root.Variables) : centerD0Impl z 5 = (-(w221 z),w233 z) := rfl
@[simp] theorem centerD0Impl_6 (z : Root.Variables) : centerD0Impl z 6 = (-(w153 z),w168 z) := rfl
@[simp] theorem centerD0Impl_7 (z : Root.Variables) : centerD0Impl z 7 = (-(w75 z),w134 z) := rfl
@[simp] theorem centerD0Impl_8 (z : Root.Variables) : centerD0Impl z 8 = (-(w25 z),w25 z) := rfl
@[simp] theorem centerD0Impl_9 (z : Root.Variables) : centerD0Impl z 9 = (-(w75 z),-(w134 z)) := rfl
@[simp] theorem centerD0Impl_10 (z : Root.Variables) : centerD0Impl z 10 = (-(w153 z),-(w168 z)) := rfl
@[simp] theorem centerD0Impl_11 (z : Root.Variables) : centerD0Impl z 11 = (-(w221 z),-(w233 z)) := rfl
@[simp] theorem centerD0Impl_12 (z : Root.Variables) : centerD0Impl z 12 = (w25 z,-(w264 z)) := rfl
@[simp] theorem centerD0Impl_13 (z : Root.Variables) : centerD0Impl z 13 = (w221 z,-(w233 z)) := rfl
@[simp] theorem centerD0Impl_14 (z : Root.Variables) : centerD0Impl z 14 = (w153 z,-(w168 z)) := rfl
@[simp] theorem centerD0Impl_15 (z : Root.Variables) : centerD0Impl z 15 = (w75 z,-(w134 z)) := rfl
@[simp] theorem centerD0Impl_16 (z : Root.Variables) : centerD0Impl z 16 = (w4 z,w25 z) := rfl
@[simp] theorem centerD0Impl_17 (z : Root.Variables) : centerD0Impl z 17 = (w75 z,w165 z) := rfl
@[simp] theorem centerD0Impl_18 (z : Root.Variables) : centerD0Impl z 18 = (w25 z,w25 z) := rfl
@[simp] theorem centerD0Impl_19 (z : Root.Variables) : centerD0Impl z 19 = (-(w75 z),w165 z) := rfl
@[simp] theorem centerD0Impl_20 (z : Root.Variables) : centerD0Impl z 20 = (-(w4 z),w25 z) := rfl
@[simp] theorem centerD0Impl_21 (z : Root.Variables) : centerD0Impl z 21 = (-(w75 z),-(w165 z)) := rfl
@[simp] theorem centerD0Impl_22 (z : Root.Variables) : centerD0Impl z 22 = (w25 z,-(w25 z)) := rfl
@[simp] theorem centerD0Impl_23 (z : Root.Variables) : centerD0Impl z 23 = (w75 z,-(w165 z)) := rfl
@[simp] theorem centerD0Impl_24 (z : Root.Variables) : centerD0Impl z 24 = (w25 z,w25 z) := rfl
@[simp] theorem centerD0Impl_25 (z : Root.Variables) : centerD0Impl z 25 = (-(w25 z),w25 z) := rfl
def centerD1Impl (z : Root.Variables) : Fin 26 → Point := (fun k => match k.val with
  | 0 => (w25 z,w25 z)
  | 1 => (w25 z,w25 z)
  | 2 => (w75 z,w303 z)
  | 3 => (w351 z,w362 z)
  | 4 => (w25 z,w390 z)
  | 5 => (-(w351 z),w362 z)
  | 6 => (-(w75 z),w303 z)
  | 7 => (-(w25 z),w25 z)
  | 8 => (-(w25 z),w25 z)
  | 9 => (-(w25 z),-(w25 z))
  | 10 => (-(w75 z),-(w303 z))
  | 11 => (-(w351 z),-(w362 z))
  | 12 => (w25 z,-(w390 z))
  | 13 => (w351 z,-(w362 z))
  | 14 => (w75 z,-(w303 z))
  | 15 => (w25 z,-(w25 z))
  | 16 => (w25 z,w25 z)
  | 17 => (w75 z,w303 z)
  | 18 => (w25 z,w329 z)
  | 19 => (-(w75 z),w303 z)
  | 20 => (-(w25 z),w25 z)
  | 21 => (-(w75 z),-(w303 z))
  | 22 => (w25 z,-(w329 z))
  | 23 => (w75 z,-(w303 z))
  | 24 => (w4 z,w25 z)
  | _ => (-(w4 z),w25 z))
@[simp] theorem centerD1Impl_0 (z : Root.Variables) : centerD1Impl z 0 = (w25 z,w25 z) := rfl
@[simp] theorem centerD1Impl_1 (z : Root.Variables) : centerD1Impl z 1 = (w25 z,w25 z) := rfl
@[simp] theorem centerD1Impl_2 (z : Root.Variables) : centerD1Impl z 2 = (w75 z,w303 z) := rfl
@[simp] theorem centerD1Impl_3 (z : Root.Variables) : centerD1Impl z 3 = (w351 z,w362 z) := rfl
@[simp] theorem centerD1Impl_4 (z : Root.Variables) : centerD1Impl z 4 = (w25 z,w390 z) := rfl
@[simp] theorem centerD1Impl_5 (z : Root.Variables) : centerD1Impl z 5 = (-(w351 z),w362 z) := rfl
@[simp] theorem centerD1Impl_6 (z : Root.Variables) : centerD1Impl z 6 = (-(w75 z),w303 z) := rfl
@[simp] theorem centerD1Impl_7 (z : Root.Variables) : centerD1Impl z 7 = (-(w25 z),w25 z) := rfl
@[simp] theorem centerD1Impl_8 (z : Root.Variables) : centerD1Impl z 8 = (-(w25 z),w25 z) := rfl
@[simp] theorem centerD1Impl_9 (z : Root.Variables) : centerD1Impl z 9 = (-(w25 z),-(w25 z)) := rfl
@[simp] theorem centerD1Impl_10 (z : Root.Variables) : centerD1Impl z 10 = (-(w75 z),-(w303 z)) := rfl
@[simp] theorem centerD1Impl_11 (z : Root.Variables) : centerD1Impl z 11 = (-(w351 z),-(w362 z)) := rfl
@[simp] theorem centerD1Impl_12 (z : Root.Variables) : centerD1Impl z 12 = (w25 z,-(w390 z)) := rfl
@[simp] theorem centerD1Impl_13 (z : Root.Variables) : centerD1Impl z 13 = (w351 z,-(w362 z)) := rfl
@[simp] theorem centerD1Impl_14 (z : Root.Variables) : centerD1Impl z 14 = (w75 z,-(w303 z)) := rfl
@[simp] theorem centerD1Impl_15 (z : Root.Variables) : centerD1Impl z 15 = (w25 z,-(w25 z)) := rfl
@[simp] theorem centerD1Impl_16 (z : Root.Variables) : centerD1Impl z 16 = (w25 z,w25 z) := rfl
@[simp] theorem centerD1Impl_17 (z : Root.Variables) : centerD1Impl z 17 = (w75 z,w303 z) := rfl
@[simp] theorem centerD1Impl_18 (z : Root.Variables) : centerD1Impl z 18 = (w25 z,w329 z) := rfl
@[simp] theorem centerD1Impl_19 (z : Root.Variables) : centerD1Impl z 19 = (-(w75 z),w303 z) := rfl
@[simp] theorem centerD1Impl_20 (z : Root.Variables) : centerD1Impl z 20 = (-(w25 z),w25 z) := rfl
@[simp] theorem centerD1Impl_21 (z : Root.Variables) : centerD1Impl z 21 = (-(w75 z),-(w303 z)) := rfl
@[simp] theorem centerD1Impl_22 (z : Root.Variables) : centerD1Impl z 22 = (w25 z,-(w329 z)) := rfl
@[simp] theorem centerD1Impl_23 (z : Root.Variables) : centerD1Impl z 23 = (w75 z,-(w303 z)) := rfl
@[simp] theorem centerD1Impl_24 (z : Root.Variables) : centerD1Impl z 24 = (w4 z,w25 z) := rfl
@[simp] theorem centerD1Impl_25 (z : Root.Variables) : centerD1Impl z 25 = (-(w4 z),w25 z) := rfl
def centerD (z : Root.Variables) : Fin 2 → Fin 26 → Point :=
  ![centerD0Impl z, centerD1Impl z]

theorem centerD_sound (z : Root.Variables) (hz : z ∈ Root.box)
    (j : Fin 2) (i : Fin 26) :
    PathD z j (fun y => centersAt y i) (centerD z j i) := by
  simp_rw [centersAt_tape]
  fin_cases j <;> fin_cases i <;> simp [PathD, axis, centerD]
  · exact ⟨d6_0 z hz,d25_0 z hz⟩
  · exact ⟨d9_0 z hz,d16_0 z hz⟩
  · exact ⟨d48_0 z hz,d49_0 z hz⟩
  · exact ⟨d83_0 z hz,d84_0 z hz⟩
  · exact ⟨d25_0 z hz,d100_0 z hz⟩
  · exact ⟨along.negative (d83_0 z hz),d84_0 z hz⟩
  · exact ⟨along.negative (d48_0 z hz),d49_0 z hz⟩
  · exact ⟨along.negative (d9_0 z hz),d16_0 z hz⟩
  · exact ⟨along.negative (d6_0 z hz),d25_0 z hz⟩
  · exact ⟨along.negative (d9_0 z hz),along.negative (d16_0 z hz)⟩
  · exact ⟨along.negative (d48_0 z hz),along.negative (d49_0 z hz)⟩
  · exact ⟨along.negative (d83_0 z hz),along.negative (d84_0 z hz)⟩
  · exact ⟨d25_0 z hz,along.negative (d100_0 z hz)⟩
  · exact ⟨d83_0 z hz,along.negative (d84_0 z hz)⟩
  · exact ⟨d48_0 z hz,along.negative (d49_0 z hz)⟩
  · exact ⟨d9_0 z hz,along.negative (d16_0 z hz)⟩
  · exact ⟨d0_0 z hz,d25_0 z hz⟩
  · exact ⟨d18_0 z hz,d24_0 z hz⟩
  · exact ⟨d25_0 z hz,d29_0 z hz⟩
  · exact ⟨along.negative (d18_0 z hz),d24_0 z hz⟩
  · exact ⟨along.negative (d0_0 z hz),d25_0 z hz⟩
  · exact ⟨along.negative (d18_0 z hz),along.negative (d24_0 z hz)⟩
  · exact ⟨d25_0 z hz,along.negative (d29_0 z hz)⟩
  · exact ⟨d18_0 z hz,along.negative (d24_0 z hz)⟩
  · exact ⟨d1_0 z hz,d25_0 z hz⟩
  · exact ⟨along.negative (d1_0 z hz),d25_0 z hz⟩
  · exact ⟨d6_1 z hz,d25_1 z hz⟩
  · exact ⟨d9_1 z hz,d16_1 z hz⟩
  · exact ⟨d48_1 z hz,d49_1 z hz⟩
  · exact ⟨d83_1 z hz,d84_1 z hz⟩
  · exact ⟨d25_1 z hz,d100_1 z hz⟩
  · exact ⟨along.negative (d83_1 z hz),d84_1 z hz⟩
  · exact ⟨along.negative (d48_1 z hz),d49_1 z hz⟩
  · exact ⟨along.negative (d9_1 z hz),d16_1 z hz⟩
  · exact ⟨along.negative (d6_1 z hz),d25_1 z hz⟩
  · exact ⟨along.negative (d9_1 z hz),along.negative (d16_1 z hz)⟩
  · exact ⟨along.negative (d48_1 z hz),along.negative (d49_1 z hz)⟩
  · exact ⟨along.negative (d83_1 z hz),along.negative (d84_1 z hz)⟩
  · exact ⟨d25_1 z hz,along.negative (d100_1 z hz)⟩
  · exact ⟨d83_1 z hz,along.negative (d84_1 z hz)⟩
  · exact ⟨d48_1 z hz,along.negative (d49_1 z hz)⟩
  · exact ⟨d9_1 z hz,along.negative (d16_1 z hz)⟩
  · exact ⟨d0_1 z hz,d25_1 z hz⟩
  · exact ⟨d18_1 z hz,d24_1 z hz⟩
  · exact ⟨d25_1 z hz,d29_1 z hz⟩
  · exact ⟨along.negative (d18_1 z hz),d24_1 z hz⟩
  · exact ⟨along.negative (d0_1 z hz),d25_1 z hz⟩
  · exact ⟨along.negative (d18_1 z hz),along.negative (d24_1 z hz)⟩
  · exact ⟨d25_1 z hz,along.negative (d29_1 z hz)⟩
  · exact ⟨d18_1 z hz,along.negative (d24_1 z hz)⟩
  · exact ⟨d1_1 z hz,d25_1 z hz⟩
  · exact ⟨along.negative (d1_1 z hz),d25_1 z hz⟩

def anchorD0Impl (z : Root.Variables) : Fin 16 → Point := (fun k => match k.val with
  | 0 => (w25 z,w25 z)
  | 1 => (w152 z,w159 z)
  | 2 => (w189 z,w201 z)
  | 3 => (w258 z,w254 z)
  | 4 => (-(w258 z),w254 z)
  | 5 => (-(w189 z),w201 z)
  | 6 => (-(w152 z),w159 z)
  | 7 => (-(w25 z),w25 z)
  | 8 => (-(w25 z),-(w25 z))
  | 9 => (-(w152 z),-(w159 z))
  | 10 => (-(w189 z),-(w201 z))
  | 11 => (-(w258 z),-(w254 z))
  | 12 => (w258 z,-(w254 z))
  | 13 => (w189 z,-(w201 z))
  | 14 => (w152 z,-(w159 z))
  | _ => (w25 z,-(w25 z)))
@[simp] theorem anchorD0Impl_0 (z : Root.Variables) : anchorD0Impl z 0 = (w25 z,w25 z) := rfl
@[simp] theorem anchorD0Impl_1 (z : Root.Variables) : anchorD0Impl z 1 = (w152 z,w159 z) := rfl
@[simp] theorem anchorD0Impl_2 (z : Root.Variables) : anchorD0Impl z 2 = (w189 z,w201 z) := rfl
@[simp] theorem anchorD0Impl_3 (z : Root.Variables) : anchorD0Impl z 3 = (w258 z,w254 z) := rfl
@[simp] theorem anchorD0Impl_4 (z : Root.Variables) : anchorD0Impl z 4 = (-(w258 z),w254 z) := rfl
@[simp] theorem anchorD0Impl_5 (z : Root.Variables) : anchorD0Impl z 5 = (-(w189 z),w201 z) := rfl
@[simp] theorem anchorD0Impl_6 (z : Root.Variables) : anchorD0Impl z 6 = (-(w152 z),w159 z) := rfl
@[simp] theorem anchorD0Impl_7 (z : Root.Variables) : anchorD0Impl z 7 = (-(w25 z),w25 z) := rfl
@[simp] theorem anchorD0Impl_8 (z : Root.Variables) : anchorD0Impl z 8 = (-(w25 z),-(w25 z)) := rfl
@[simp] theorem anchorD0Impl_9 (z : Root.Variables) : anchorD0Impl z 9 = (-(w152 z),-(w159 z)) := rfl
@[simp] theorem anchorD0Impl_10 (z : Root.Variables) : anchorD0Impl z 10 = (-(w189 z),-(w201 z)) := rfl
@[simp] theorem anchorD0Impl_11 (z : Root.Variables) : anchorD0Impl z 11 = (-(w258 z),-(w254 z)) := rfl
@[simp] theorem anchorD0Impl_12 (z : Root.Variables) : anchorD0Impl z 12 = (w258 z,-(w254 z)) := rfl
@[simp] theorem anchorD0Impl_13 (z : Root.Variables) : anchorD0Impl z 13 = (w189 z,-(w201 z)) := rfl
@[simp] theorem anchorD0Impl_14 (z : Root.Variables) : anchorD0Impl z 14 = (w152 z,-(w159 z)) := rfl
@[simp] theorem anchorD0Impl_15 (z : Root.Variables) : anchorD0Impl z 15 = (w25 z,-(w25 z)) := rfl
def anchorD1Impl (z : Root.Variables) : Fin 16 → Point := (fun k => match k.val with
  | 0 => (w25 z,w25 z)
  | 1 => (w25 z,w25 z)
  | 2 => (w320 z,w333 z)
  | 3 => (w386 z,w382 z)
  | 4 => (-(w386 z),w382 z)
  | 5 => (-(w320 z),w333 z)
  | 6 => (-(w25 z),w25 z)
  | 7 => (-(w25 z),w25 z)
  | 8 => (-(w25 z),-(w25 z))
  | 9 => (-(w25 z),-(w25 z))
  | 10 => (-(w320 z),-(w333 z))
  | 11 => (-(w386 z),-(w382 z))
  | 12 => (w386 z,-(w382 z))
  | 13 => (w320 z,-(w333 z))
  | 14 => (w25 z,-(w25 z))
  | _ => (w25 z,-(w25 z)))
@[simp] theorem anchorD1Impl_0 (z : Root.Variables) : anchorD1Impl z 0 = (w25 z,w25 z) := rfl
@[simp] theorem anchorD1Impl_1 (z : Root.Variables) : anchorD1Impl z 1 = (w25 z,w25 z) := rfl
@[simp] theorem anchorD1Impl_2 (z : Root.Variables) : anchorD1Impl z 2 = (w320 z,w333 z) := rfl
@[simp] theorem anchorD1Impl_3 (z : Root.Variables) : anchorD1Impl z 3 = (w386 z,w382 z) := rfl
@[simp] theorem anchorD1Impl_4 (z : Root.Variables) : anchorD1Impl z 4 = (-(w386 z),w382 z) := rfl
@[simp] theorem anchorD1Impl_5 (z : Root.Variables) : anchorD1Impl z 5 = (-(w320 z),w333 z) := rfl
@[simp] theorem anchorD1Impl_6 (z : Root.Variables) : anchorD1Impl z 6 = (-(w25 z),w25 z) := rfl
@[simp] theorem anchorD1Impl_7 (z : Root.Variables) : anchorD1Impl z 7 = (-(w25 z),w25 z) := rfl
@[simp] theorem anchorD1Impl_8 (z : Root.Variables) : anchorD1Impl z 8 = (-(w25 z),-(w25 z)) := rfl
@[simp] theorem anchorD1Impl_9 (z : Root.Variables) : anchorD1Impl z 9 = (-(w25 z),-(w25 z)) := rfl
@[simp] theorem anchorD1Impl_10 (z : Root.Variables) : anchorD1Impl z 10 = (-(w320 z),-(w333 z)) := rfl
@[simp] theorem anchorD1Impl_11 (z : Root.Variables) : anchorD1Impl z 11 = (-(w386 z),-(w382 z)) := rfl
@[simp] theorem anchorD1Impl_12 (z : Root.Variables) : anchorD1Impl z 12 = (w386 z,-(w382 z)) := rfl
@[simp] theorem anchorD1Impl_13 (z : Root.Variables) : anchorD1Impl z 13 = (w320 z,-(w333 z)) := rfl
@[simp] theorem anchorD1Impl_14 (z : Root.Variables) : anchorD1Impl z 14 = (w25 z,-(w25 z)) := rfl
@[simp] theorem anchorD1Impl_15 (z : Root.Variables) : anchorD1Impl z 15 = (w25 z,-(w25 z)) := rfl
def anchorD (z : Root.Variables) : Fin 2 → Fin 16 → Point :=
  ![anchorD0Impl z, anchorD1Impl z]

theorem anchorD_sound (z : Root.Variables) (hz : z ∈ Root.box)
    (j : Fin 2) (i : Fin 16) :
    PathD z j (fun y => anchorsAt y i) (anchorD z j i) := by
  simp_rw [anchorsAt_tape]
  fin_cases j <;> fin_cases i <;> simp [PathD, axis, anchorD]
  · exact ⟨d6_0 z hz,d3_0 z hz⟩
  · exact ⟨d40_0 z hz,d41_0 z hz⟩
  · exact ⟨d60_0 z hz,d61_0 z hz⟩
  · exact ⟨d95_0 z hz,d96_0 z hz⟩
  · exact ⟨along.negative (d95_0 z hz),d96_0 z hz⟩
  · exact ⟨along.negative (d60_0 z hz),d61_0 z hz⟩
  · exact ⟨along.negative (d40_0 z hz),d41_0 z hz⟩
  · exact ⟨along.negative (d6_0 z hz),d3_0 z hz⟩
  · exact ⟨along.negative (d6_0 z hz),along.negative (d3_0 z hz)⟩
  · exact ⟨along.negative (d40_0 z hz),along.negative (d41_0 z hz)⟩
  · exact ⟨along.negative (d60_0 z hz),along.negative (d61_0 z hz)⟩
  · exact ⟨along.negative (d95_0 z hz),along.negative (d96_0 z hz)⟩
  · exact ⟨d95_0 z hz,along.negative (d96_0 z hz)⟩
  · exact ⟨d60_0 z hz,along.negative (d61_0 z hz)⟩
  · exact ⟨d40_0 z hz,along.negative (d41_0 z hz)⟩
  · exact ⟨d6_0 z hz,along.negative (d3_0 z hz)⟩
  · exact ⟨d6_1 z hz,d3_1 z hz⟩
  · exact ⟨d40_1 z hz,d41_1 z hz⟩
  · exact ⟨d60_1 z hz,d61_1 z hz⟩
  · exact ⟨d95_1 z hz,d96_1 z hz⟩
  · exact ⟨along.negative (d95_1 z hz),d96_1 z hz⟩
  · exact ⟨along.negative (d60_1 z hz),d61_1 z hz⟩
  · exact ⟨along.negative (d40_1 z hz),d41_1 z hz⟩
  · exact ⟨along.negative (d6_1 z hz),d3_1 z hz⟩
  · exact ⟨along.negative (d6_1 z hz),along.negative (d3_1 z hz)⟩
  · exact ⟨along.negative (d40_1 z hz),along.negative (d41_1 z hz)⟩
  · exact ⟨along.negative (d60_1 z hz),along.negative (d61_1 z hz)⟩
  · exact ⟨along.negative (d95_1 z hz),along.negative (d96_1 z hz)⟩
  · exact ⟨d95_1 z hz,along.negative (d96_1 z hz)⟩
  · exact ⟨d60_1 z hz,along.negative (d61_1 z hz)⟩
  · exact ⟨d40_1 z hz,along.negative (d41_1 z hz)⟩
  · exact ⟨d6_1 z hz,along.negative (d3_1 z hz)⟩

theorem c2_det (z : Root.Variables) (hz : z ∈ Root.box) :
    cross (centerD z 0 2) (centerD z 1 2) < -3/2 := by
  have hi := (Exact.Interval.subBounds_contains
    (Exact.Interval.mulBounds_contains (xe153 z hz) (xe303 z hz))
    (Exact.Interval.mulBounds_contains (xe168 z hz) (xe75 z hz))).2
  have hn : (Exact.Interval.subBounds (Exact.Interval.mulBounds xb153 xb303)
      (Exact.Interval.mulBounds xb168 xb75)).hi < -3/2 := by decide +kernel
  exact lt_of_le_of_lt hi (by exact_mod_cast hn)

end
end DiskCovering.N26.Lower.Candidate.StationaryLift
