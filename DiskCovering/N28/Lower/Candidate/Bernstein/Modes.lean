module

public import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part00
public import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part01
public import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part02
public import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part03
public import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part04
public import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part05
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part00
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part01
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part02
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part03
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part04
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Modes.Part05

@[expose] public section

namespace DiskCovering.N28.Lower.Candidate.Bernstein

def actualModes : List Mode := Modes.Modes00.modes ++ Modes.Modes01.modes ++ Modes.Modes02.modes ++ Modes.Modes03.modes ++ Modes.Modes04.modes ++ Modes.Modes05.modes

theorem modes_valid : Modes.Modes00.decoded.isSome = true ∧ Modes.Modes01.decoded.isSome = true ∧ Modes.Modes02.decoded.isSome = true ∧ Modes.Modes03.decoded.isSome = true ∧ Modes.Modes04.decoded.isSome = true ∧ Modes.Modes05.decoded.isSome = true := ⟨Modes.Modes00.valid, Modes.Modes01.valid, Modes.Modes02.valid, Modes.Modes03.valid, Modes.Modes04.valid, Modes.Modes05.valid⟩

end DiskCovering.N28.Lower.Candidate.Bernstein
