module

public import DiskCovering.N29.Lower.Classification.EightShellPrice
meta import DiskCovering.N29.Lower.Classification.EightShellPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenStar
open DiskCovering.N29.Lower.Classification.EightPrice
/- Original block, deep-star test and radius cap:
1c5bc069497f49aaa6eabdc6b6d3e069a7ada9b6fba6a417bfd705d2f8763074  the offline certificate generator
fef6af16eeb41d972cff8f766ec9cddb36c41fac2fea2e0e48fd6eb1630c76fc  the exact certificate input
-/
def positive : Price := ⟨6/11,2/33,12299/27500⟩
theorem checked : run positive vDomain dDomain 24=true := by native_decide
end DiskCovering.N29.Lower.B16.Classification.SixteenStar
