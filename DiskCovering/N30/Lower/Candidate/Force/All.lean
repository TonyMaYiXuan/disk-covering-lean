module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Lower.Candidate.Force.Block000
public import DiskCovering.N30.Lower.Candidate.Force.Block001
public import DiskCovering.N30.Lower.Candidate.Force.Block002
public import DiskCovering.N30.Lower.Candidate.Force.Block003
public import DiskCovering.N30.Lower.Candidate.Force.Block004
meta import DiskCovering.N30.Lower.Candidate.Force.Block000
meta import DiskCovering.N30.Lower.Candidate.Force.Block001
meta import DiskCovering.N30.Lower.Candidate.Force.Block002
meta import DiskCovering.N30.Lower.Candidate.Force.Block003
meta import DiskCovering.N30.Lower.Candidate.Force.Block004

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Force.Stress
open DiskCovering.N30.Lower.Candidate.Stress (Axis Level Site forceCheck forceQuotient forceRow)

def forceBlocks : List { xs : List Site // xs.all forceCheck = true } := [rows000, rows001, rows002, rows003, rows004, rows005, rows006, rows007, rows008, rows009]
theorem forceCoverage : ∀ i : Site, i ∈ forceBlocks.flatMap (fun row => row.1) := by native_decide

theorem forceCongruence (i : Site) (d : Axis) (k : Level) : (forceRow i d k).val Root.exactRoot=0 := by
  obtain ⟨row,_,h⟩ := List.mem_flatMap.mp (forceCoverage i)
  have hrow : forceCheck i = true := List.all_eq_true.mp row.2 i h
  have hh := (of_decide_eq_true hrow : ∀ d k,
    DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation (forceRow i d k) (forceQuotient i d k) (Fin.castAdd 16 k) = true)
  exact DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation_sound Root.exactRoot_spec (hh d k)

end DiskCovering.N30.Lower.Candidate.Force.Stress
