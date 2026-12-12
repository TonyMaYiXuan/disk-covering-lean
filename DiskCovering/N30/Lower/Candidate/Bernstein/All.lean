module

public import DiskCovering.N30.Lower.Candidate.Bernstein.Blocks.Block000
public import DiskCovering.N30.Lower.Candidate.Bernstein.Blocks.Block001
meta import DiskCovering.N30.Lower.Candidate.Bernstein.Blocks.Block000
meta import DiskCovering.N30.Lower.Candidate.Bernstein.Blocks.Block001

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein
open DiskCovering.N30.Lower.Candidate.Bernstein.Blocks

def checkedBlocks : List (CheckedBlock roundedModes) := [block000, block001, block002, block003, block004, block005, block006, block007, block008, block009, block010, block011, block012]

theorem blockCoverage : ∀ a b c : Fin 16, a ≤ b → b ≤ c →
    (a.val,b.val,c.val) ∈ checkedBlocks.flatMap (fun s => s.1) := by
  native_decide

theorem all_coefficients (a b c : Fin 16) (hab : a ≤ b) (hbc : b ≤ c) :
    CoefficientBound roundedModes (a.val,b.val,c.val) := by
  obtain ⟨s, _, h⟩ := List.mem_flatMap.mp (blockCoverage a b c hab hbc)
  exact s.2 _ h

end DiskCovering.N30.Lower.Candidate.Bernstein
