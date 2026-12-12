module

public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk000
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk001
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk002
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk003
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk004
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk005
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk006
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk007
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk008
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk009
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk010
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk011
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk012
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk013
public import DiskCovering.N23.Lower.Residual.Directory.Bindings.Chunk014

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory
open DiskCovering.N23.Lower.Residual.Directory.Bindings (areaBlock000_certified areaBlock001_certified areaBlock002_certified areaBlock003_certified areaBlock004_certified areaBlock005_certified areaBlock006_certified areaBlock007_certified areaBlock008_certified areaBlock009_certified areaBlock010_certified areaBlock011_certified areaBlock012_certified areaBlock013_certified areaBlock014_certified areaBlock015_certified areaBlock016_certified areaBlock017_certified areaBlock018_certified areaBlock019_certified areaBlock020_certified areaBlock021_certified areaBlock022_certified areaBlock023_certified areaBlock024_certified areaBlock025_certified areaBlock026_certified areaBlock027_certified areaBlock028_certified areaBlock029_certified areaBlock030_certified areaBlock031_certified areaBlock032_certified areaBlock033_certified areaBlock034_certified areaBlock035_certified areaBlock036_certified areaBlock037_certified areaBlock038_certified areaBlock039_certified areaBlock040_certified areaBlock041_certified areaBlock042_certified areaBlock043_certified areaBlock044_certified areaBlock045_certified areaBlock046_certified areaBlock047_certified areaBlock048_certified areaBlock049_certified areaBlock050_certified areaBlock051_certified areaBlock052_certified areaBlock053_certified areaBlock054_certified areaBlock055_certified areaBlock056_certified areaBlock057_certified areaBlock058_certified areaBlock059_certified areaBlock060_certified areaBlock061_certified areaBlock062_certified areaBlock063_certified dBMBlock000_certified dBMBlock001_certified dBMBlock002_certified dBMBlock003_certified dBMBlock004_certified dBMBlock005_certified dBMBlock006_certified dBMBlock007_certified dBMBlock008_certified dBMBlock009_certified dBMBlock010_certified dBMBlock011_certified dBMBlock012_certified dBMBlock013_certified dBMBlock014_certified dBMBlock015_certified dBMBlock016_certified dBMBlock017_certified dBMBlock018_certified dBMBlock019_certified dBMBlock020_certified dBMBlock021_certified dBMBlock022_certified dBMBlock023_certified dBMBlock024_certified reusedAreaBlock000_certified)

theorem all_sources_certified (s : Source) (hs : s ∈ sources) : CertifiedSource s := by
  rw [sources_head] at hs
  obtain ⟨rows, hr, hsr⟩ := List.mem_flatten.mp hs
  rw [blocks_head] at hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact areaBlock000_certified s hsr
  · exact areaBlock001_certified s hsr
  · exact areaBlock002_certified s hsr
  · exact areaBlock003_certified s hsr
  · exact areaBlock004_certified s hsr
  · exact areaBlock005_certified s hsr
  · exact areaBlock006_certified s hsr
  · exact areaBlock007_certified s hsr
  · exact areaBlock008_certified s hsr
  · exact areaBlock009_certified s hsr
  · exact areaBlock010_certified s hsr
  · exact areaBlock011_certified s hsr
  · exact areaBlock012_certified s hsr
  · exact areaBlock013_certified s hsr
  · exact areaBlock014_certified s hsr
  · exact areaBlock015_certified s hsr
  · exact areaBlock016_certified s hsr
  · exact areaBlock017_certified s hsr
  · exact areaBlock018_certified s hsr
  · exact areaBlock019_certified s hsr
  · exact areaBlock020_certified s hsr
  · exact areaBlock021_certified s hsr
  · exact areaBlock022_certified s hsr
  · exact areaBlock023_certified s hsr
  · exact areaBlock024_certified s hsr
  · exact areaBlock025_certified s hsr
  · exact areaBlock026_certified s hsr
  · exact areaBlock027_certified s hsr
  · exact areaBlock028_certified s hsr
  · exact areaBlock029_certified s hsr
  · exact areaBlock030_certified s hsr
  · exact areaBlock031_certified s hsr
  · exact areaBlock032_certified s hsr
  · exact areaBlock033_certified s hsr
  · exact areaBlock034_certified s hsr
  · exact areaBlock035_certified s hsr
  · exact areaBlock036_certified s hsr
  · exact areaBlock037_certified s hsr
  · exact areaBlock038_certified s hsr
  · exact areaBlock039_certified s hsr
  · exact areaBlock040_certified s hsr
  · exact areaBlock041_certified s hsr
  · exact areaBlock042_certified s hsr
  · exact areaBlock043_certified s hsr
  · exact areaBlock044_certified s hsr
  · exact areaBlock045_certified s hsr
  · exact areaBlock046_certified s hsr
  · exact areaBlock047_certified s hsr
  · exact areaBlock048_certified s hsr
  · exact areaBlock049_certified s hsr
  · exact areaBlock050_certified s hsr
  · exact areaBlock051_certified s hsr
  · exact areaBlock052_certified s hsr
  · exact areaBlock053_certified s hsr
  · exact areaBlock054_certified s hsr
  · exact areaBlock055_certified s hsr
  · exact areaBlock056_certified s hsr
  · exact areaBlock057_certified s hsr
  · exact areaBlock058_certified s hsr
  · exact areaBlock059_certified s hsr
  · exact areaBlock060_certified s hsr
  · exact areaBlock061_certified s hsr
  · exact areaBlock062_certified s hsr
  · exact areaBlock063_certified s hsr
  · exact dBMBlock000_certified s hsr
  · exact dBMBlock001_certified s hsr
  · exact dBMBlock002_certified s hsr
  · exact dBMBlock003_certified s hsr
  · exact dBMBlock004_certified s hsr
  · exact dBMBlock005_certified s hsr
  · exact dBMBlock006_certified s hsr
  · exact dBMBlock007_certified s hsr
  · exact dBMBlock008_certified s hsr
  · exact dBMBlock009_certified s hsr
  · exact dBMBlock010_certified s hsr
  · exact dBMBlock011_certified s hsr
  · exact dBMBlock012_certified s hsr
  · exact dBMBlock013_certified s hsr
  · exact dBMBlock014_certified s hsr
  · exact dBMBlock015_certified s hsr
  · exact dBMBlock016_certified s hsr
  · exact dBMBlock017_certified s hsr
  · exact dBMBlock018_certified s hsr
  · exact dBMBlock019_certified s hsr
  · exact dBMBlock020_certified s hsr
  · exact dBMBlock021_certified s hsr
  · exact dBMBlock022_certified s hsr
  · exact dBMBlock023_certified s hsr
  · exact dBMBlock024_certified s hsr
  · exact reusedAreaBlock000_certified s hsr

end DiskCovering.N23.Lower.Residual.Directory
