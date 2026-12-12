module

public import DiskCovering.N29.Lower.Classification.SharpShell
meta import DiskCovering.N29.Lower.Classification.SharpShell

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SharpShell
open DiskCovering.N29.Lower.Classification.TenInnerRadial
/- Original marked shell, scale and pinned radius source:
6bf696d61f6ab0812cc3a86ba023be32cef6c2168f47d0809ace313b22190e32  the offline certificate generator
1c5bc069497f49aaa6eabdc6b6d3e069a7ada9b6fba6a417bfd705d2f8763074  the offline certificate generator
fef6af16eeb41d972cff8f766ec9cddb36c41fac2fea2e0e48fd6eb1630c76fc  the exact certificate input
-/
def footCap : ℚ := 8941/40000
def nine : Price := ⟨179/329,20/329,5831989/13160000⟩
theorem nine_checked : run nine vDomain dDomain 36=true := by native_decide
theorem foot_checked : (angleRow vDomain scale).check vDomain scale=true ∧
    (angleRow vDomain scale).upper≤footCap := by native_decide
end DiskCovering.N29.Lower.Classification.SharpShell
