module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftWeights
import DiskCovering.N26.Lower.Candidate.TapeCoordinates

@[expose] public section

namespace DiskCovering.N26.Candidate.StationaryLift
open Root.Tape
noncomputable section

def axis (j : Fin 2) : Fin 3 := j.castAdd 1
def PathD (z : Root.Variables) (j : Fin 2) (p : Root.Variables → Point) (v : Point) : Prop :=
  along (fun y => (p y).1) z (axis j) v.1 ∧ along (fun y => (p y).2) z (axis j) v.2

def centerD (z : Root.Variables) : Fin 2 → Fin 26 → Point :=
  ![![(w25 z,w25 z),
      (w75 z,w134 z),
      (w153 z,w168 z),
      (w221 z,w233 z),
      (w25 z,w264 z),
      (-(w221 z),w233 z),
      (-(w153 z),w168 z),
      (-(w75 z),w134 z),
      (-(w25 z),w25 z),
      (-(w75 z),-(w134 z)),
      (-(w153 z),-(w168 z)),
      (-(w221 z),-(w233 z)),
      (w25 z,-(w264 z)),
      (w221 z,-(w233 z)),
      (w153 z,-(w168 z)),
      (w75 z,-(w134 z)),
      (w4 z,w25 z),
      (w75 z,w165 z),
      (w25 z,w25 z),
      (-(w75 z),w165 z),
      (-(w4 z),w25 z),
      (-(w75 z),-(w165 z)),
      (w25 z,-(w25 z)),
      (w75 z,-(w165 z)),
      (w25 z,w25 z),
      (-(w25 z),w25 z)],
    ![(w25 z,w25 z),
      (w25 z,w25 z),
      (w75 z,w303 z),
      (w351 z,w362 z),
      (w25 z,w390 z),
      (-(w351 z),w362 z),
      (-(w75 z),w303 z),
      (-(w25 z),w25 z),
      (-(w25 z),w25 z),
      (-(w25 z),-(w25 z)),
      (-(w75 z),-(w303 z)),
      (-(w351 z),-(w362 z)),
      (w25 z,-(w390 z)),
      (w351 z,-(w362 z)),
      (w75 z,-(w303 z)),
      (w25 z,-(w25 z)),
      (w25 z,w25 z),
      (w75 z,w303 z),
      (w25 z,w329 z),
      (-(w75 z),w303 z),
      (-(w25 z),w25 z),
      (-(w75 z),-(w303 z)),
      (w25 z,-(w329 z)),
      (w75 z,-(w303 z)),
      (w4 z,w25 z),
      (-(w4 z),w25 z)]]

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

def anchorD (z : Root.Variables) : Fin 2 → Fin 16 → Point :=
  ![![(w25 z,w25 z),
      (w152 z,w159 z),
      (w189 z,w201 z),
      (w258 z,w254 z),
      (-(w258 z),w254 z),
      (-(w189 z),w201 z),
      (-(w152 z),w159 z),
      (-(w25 z),w25 z),
      (-(w25 z),-(w25 z)),
      (-(w152 z),-(w159 z)),
      (-(w189 z),-(w201 z)),
      (-(w258 z),-(w254 z)),
      (w258 z,-(w254 z)),
      (w189 z,-(w201 z)),
      (w152 z,-(w159 z)),
      (w25 z,-(w25 z))],
    ![(w25 z,w25 z),
      (w25 z,w25 z),
      (w320 z,w333 z),
      (w386 z,w382 z),
      (-(w386 z),w382 z),
      (-(w320 z),w333 z),
      (-(w25 z),w25 z),
      (-(w25 z),w25 z),
      (-(w25 z),-(w25 z)),
      (-(w25 z),-(w25 z)),
      (-(w320 z),-(w333 z)),
      (-(w386 z),-(w382 z)),
      (w386 z,-(w382 z)),
      (w320 z,-(w333 z)),
      (w25 z,-(w25 z)),
      (w25 z,-(w25 z))]]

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
  have hi := (Interval.subBounds_contains
    (Interval.mulBounds_contains (xe153 z hz) (xe303 z hz))
    (Interval.mulBounds_contains (xe168 z hz) (xe75 z hz))).2
  have hn : (Interval.subBounds (Interval.mulBounds xb153 xb303)
      (Interval.mulBounds xb168 xb75)).hi < -3/2 := by decide +kernel
  exact lt_of_le_of_lt hi (by exact_mod_cast hn)

end
end DiskCovering.N26.Candidate.StationaryLift
