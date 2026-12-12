module

public import DiskCovering.N20.Root.IntegerBlockAssembly
public import DiskCovering.N20.Root.IntegerCertificate.Block000
public import DiskCovering.N20.Root.IntegerCertificate.Block001
public import DiskCovering.N20.Root.IntegerCertificate.Block002
public import DiskCovering.N20.Root.IntegerCertificate.Block003
public import DiskCovering.N20.Root.IntegerCertificate.Block004
public import DiskCovering.N20.Root.IntegerCertificate.Block005
public import DiskCovering.N20.Root.IntegerCertificate.Block006
public import DiskCovering.N20.Root.IntegerCertificate.Block007

@[expose] public section

/-! The eight consecutive blocks cover all 198 original rows. The final
block's two out-of-range positions are ignored by the bounded checker. -/
namespace DiskCovering.N20.Root.IntegerRuntime

private theorem block_checked (block : Fin 8) :
    Exact.Certificate.FiniteRangeCheck.check checkAt (block.val * 25) 25 = true := by
  fin_cases block
  · exact IntegerCertificate.Block000.checked
  · exact IntegerCertificate.Block001.checked
  · exact IntegerCertificate.Block002.checked
  · exact IntegerCertificate.Block003.checked
  · exact IntegerCertificate.Block004.checked
  · exact IntegerCertificate.Block005.checked
  · exact IntegerCertificate.Block006.checked
  · exact IntegerCertificate.Block007.checked

theorem actual_check (i : Fin 198) : checkAt i = true :=
  Exact.Certificate.FiniteRangeCheck.all_of_blocks checkAt 25 8 (by decide) (by decide) block_checked i

theorem actualIntegerCheck : checkInteger = true :=
  checkInteger_of_rows actual_check

theorem actualTwoBoxRoot :
    ∃ x : Vector, x ∈ Actual.tinyBox ∧ x ∈ Actual.largeBox ∧ equations x = 0 ∧
      (∀ y ∈ Actual.tinyBox, equations y = 0 → y = x) ∧
      (∀ y ∈ Actual.largeBox, equations y = 0 → y = x) :=
  checkInteger_sound actualIntegerCheck

end DiskCovering.N20.Root.IntegerRuntime
