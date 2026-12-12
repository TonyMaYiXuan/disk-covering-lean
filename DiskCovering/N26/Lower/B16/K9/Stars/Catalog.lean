module

public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block000
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block001
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block002
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block003
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block004
public import DiskCovering.N26.Lower.B16.K9.Stars.Blocks.Block005

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars

structure Block where
  code : Exact.Certificate.CompactStream.Payload
  checked : accepted code=true

def blocks : List Block := [
  ⟨Blocks.Residual.B16NineStars.Block000.code,Blocks.Residual.B16NineStars.Block000.checked⟩,
  ⟨Blocks.Residual.B16NineStars.Block001.code,Blocks.Residual.B16NineStars.Block001.checked⟩,
  ⟨Blocks.Residual.B16NineStars.Block002.code,Blocks.Residual.B16NineStars.Block002.checked⟩,
  ⟨Blocks.Residual.B16NineStars.Block003.code,Blocks.Residual.B16NineStars.Block003.checked⟩,
  ⟨Blocks.Residual.B16NineStars.Block004.code,Blocks.Residual.B16NineStars.Block004.checked⟩,
  ⟨Blocks.Residual.B16NineStars.Block005.code,Blocks.Residual.B16NineStars.Block005.checked⟩
]

def systems := blocks.flatMap (fun b => rows b.code)

theorem certified {s : System} (member : s∈systems) : s.valid=true := by
  obtain ⟨b,_,entry⟩ := List.mem_flatMap.mp member
  exact checked_system b.checked entry

end DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
