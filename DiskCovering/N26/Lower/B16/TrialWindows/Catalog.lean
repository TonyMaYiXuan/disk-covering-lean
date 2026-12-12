module

public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block000
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block001
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block002
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block003
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block004
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block005
public import DiskCovering.N26.Lower.B16.TrialWindows.Blocks.Block006

@[expose] public section

namespace DiskCovering.N26.Lower.B16.TrialWindows.Residual.B16TrialWindows
structure Block where
  data : Exact.Certificate.CompactStream.Payload
  passed : checked data=true

def blocks : List Block := [
  ⟨Blocks.Residual.B16TrialWindows.Block000.code,Blocks.Residual.B16TrialWindows.Block000.passed⟩,
  ⟨Blocks.Residual.B16TrialWindows.Block001.code,Blocks.Residual.B16TrialWindows.Block001.passed⟩,
  ⟨Blocks.Residual.B16TrialWindows.Block002.code,Blocks.Residual.B16TrialWindows.Block002.passed⟩,
  ⟨Blocks.Residual.B16TrialWindows.Block003.code,Blocks.Residual.B16TrialWindows.Block003.passed⟩,
  ⟨Blocks.Residual.B16TrialWindows.Block004.code,Blocks.Residual.B16TrialWindows.Block004.passed⟩,
  ⟨Blocks.Residual.B16TrialWindows.Block005.code,Blocks.Residual.B16TrialWindows.Block005.passed⟩,
  ⟨Blocks.Residual.B16TrialWindows.Block006.code,Blocks.Residual.B16TrialWindows.Block006.passed⟩]

def catalog := blocks.flatMap fun b => systems b.data

theorem certified {s : System} (mem : s∈catalog) : s.check=true := by
  obtain ⟨b,_,entry⟩ := List.mem_flatMap.mp mem
  exact fromChecked b.passed entry

end DiskCovering.N26.Lower.B16.TrialWindows.Residual.B16TrialWindows
