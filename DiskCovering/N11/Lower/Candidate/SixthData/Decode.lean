module

public import DiskCovering.N11.Lower.Candidate.SixthSchema
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! CompactStream decoders for N11 candidate SixthData. -/

namespace DiskCovering.N11.Lower.Candidate.SixthData.CandidateSixthData11

open DiskCovering.Exact.Certificate

@[no_expose]
def decodeRatVector (n : ℕ) (p : CompactStream.Payload) : Vector ℚ n :=
  let arr := p.decode.getD #[]
  let uLen := (arr.getD 0 0).toNat
  let dOff := 1 + uLen
  let nOff := dOff + n
  Vector.ofFn fun i : Fin n =>
    let dIdx := (arr.getD (dOff + i.val) 0).toNat
    let d := (arr.getD (1 + dIdx) 1).toNat
    let num := arr.getD (nOff + i.val) 0
    mkRat num d

@[no_expose]
def decodeRatMatrix (rows cols : ℕ) (p : CompactStream.Payload) :
    Vector (Vector ℚ cols) rows :=
  let n := rows * cols
  let arr := p.decode.getD #[]
  let uLen := (arr.getD 0 0).toNat
  let dOff := 1 + uLen
  let nOff := dOff + n
  Vector.ofFn fun r : Fin rows =>
    Vector.ofFn fun c : Fin cols =>
      let idx := r.val * cols + c.val
      let dIdx := (arr.getD (dOff + idx) 0).toNat
      let d := (arr.getD (1 + dIdx) 1).toNat
      let num := arr.getD (nOff + idx) 0
      mkRat num d

@[no_expose]
def decodeIntMatrix (rows cols : ℕ) (p : CompactStream.Payload) :
    Vector (Vector ℤ cols) rows :=
  let arr := p.decode.getD #[]
  Vector.ofFn fun r : Fin rows =>
    Vector.ofFn fun c : Fin cols =>
      arr.getD (r.val * cols + c.val) 0

@[no_expose]
def decodeModeVector (n : ℕ) (p : CompactStream.Payload) :
    Vector DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.Mode n :=
  let arr := p.decode.getD #[]
  Vector.ofFn fun i : Fin n =>
    let v := (arr.getD i.val 0).toNat
    if h : v < 703 then ⟨v, h⟩ else ⟨0, by decide⟩

@[no_expose]
def decodeGramLower (p : CompactStream.Payload) :
    Vector (Vector (Vector ℚ 8) 8) 45 :=
  let n := 45 * 28
  let arr := p.decode.getD #[]
  let uLen := (arr.getD 0 0).toNat
  let dOff := 1 + uLen
  let nOff := dOff + n
  Vector.ofFn fun s : Fin 45 =>
    Vector.ofFn fun r : Fin 8 =>
      Vector.ofFn fun c : Fin 8 =>
        if c.val < r.val then
          let tri := r.val * (r.val - 1) / 2 + c.val
          let idx := s.val * 28 + tri
          let dIdx := (arr.getD (dOff + idx) 0).toNat
          let d := (arr.getD (1 + dIdx) 1).toNat
          let num := arr.getD (nOff + idx) 0
          mkRat num d
        else if r.val == c.val then 1 else 0

end DiskCovering.N11.Lower.Candidate.SixthData.CandidateSixthData11
