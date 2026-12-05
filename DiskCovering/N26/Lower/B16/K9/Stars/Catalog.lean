module

public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block001
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block002
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block003
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block004
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block005

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineStars

structure Block where
  code : CompactData.Payload
  checked : accepted code=true

def blocks : List Block := [
  ⟨Blocks.Block000.code,Blocks.Block000.checked⟩,
  ⟨Blocks.Block001.code,Blocks.Block001.checked⟩,
  ⟨Blocks.Block002.code,Blocks.Block002.checked⟩,
  ⟨Blocks.Block003.code,Blocks.Block003.checked⟩,
  ⟨Blocks.Block004.code,Blocks.Block004.checked⟩,
  ⟨Blocks.Block005.code,Blocks.Block005.checked⟩
]

def systems := blocks.flatMap (fun b => rows b.code)

theorem certified {s : System} (member : s∈systems) : s.valid=true := by
  obtain ⟨b,_,entry⟩ := List.mem_flatMap.mp member
  exact checked_system b.checked entry

end DiskCovering.N26.Residual.B16NineStars
