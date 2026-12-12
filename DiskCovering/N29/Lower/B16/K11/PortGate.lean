module

public import DiskCovering.N29.Lower.B16.K11.PortGates.Part00
public import DiskCovering.N29.Lower.B16.K11.PortGates.Part01
public import DiskCovering.N29.Lower.B16.K11.PortGates.Part02
public import DiskCovering.N29.Lower.B16.K11.PortGates.Part03
public import DiskCovering.N29.Lower.B16.K11.PortWitness

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports
open DiskCovering.N29.Lower.B16.K11.PortGates.Classification.SixteenRingCore.Eleven.Ports
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)

theorem every (s : Shape) (p : Port) : checked s p=true:=by
  fin_cases p
  · exact family0 s
  · exact family1 s
  · exact family2 s
  · exact family3 s

noncomputable section
variable {n k : ℕ} [NeZero k] {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d m r} {Q : Finset (Fin n)} {v : Fin k→Fin n} {h : k=11}

omit [NeZero k] in
theorem measured (B : Attached D Q v h) : Physical v h d r :=
  original B (every B.index)
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports
