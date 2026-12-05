module

public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block000
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block001
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block002
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block003
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block004
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block005
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block006

@[expose] public section

namespace DiskCovering.N26.Residual.B16TrialWindows
structure Block where
  data : CompactData.Payload
  passed : checked data=true

def blocks : List Block := [
  ⟨Blocks.Block000.code,Blocks.Block000.passed⟩,
  ⟨Blocks.Block001.code,Blocks.Block001.passed⟩,
  ⟨Blocks.Block002.code,Blocks.Block002.passed⟩,
  ⟨Blocks.Block003.code,Blocks.Block003.passed⟩,
  ⟨Blocks.Block004.code,Blocks.Block004.passed⟩,
  ⟨Blocks.Block005.code,Blocks.Block005.passed⟩,
  ⟨Blocks.Block006.code,Blocks.Block006.passed⟩]

def catalog := blocks.flatMap fun b => systems b.data

theorem certified {s : System} (mem : s∈catalog) : s.check=true := by
  obtain ⟨b,_,entry⟩ := List.mem_flatMap.mp mem
  exact fromChecked b.passed entry

end DiskCovering.N26.Residual.B16TrialWindows
