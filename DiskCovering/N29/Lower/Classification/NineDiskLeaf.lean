module

public import DiskCovering.N29.Lower.Classification.NineDiskBox
meta import DiskCovering.N29.Lower.Classification.NineDiskBox

@[expose] public section

/-! Original source inputs for the 5/2 obstruction.
  the offline certificate generator e6854a10c0f7e991167a6c6a8b46fd2c6003ee11b1c44315c71424690711ea7b
  the offline certificate generator 399bfb868c470513bdcd506a08e2507b7a63e86030247b3351080534b96f4ca4
  the exact certificate input fef6af16eeb41d972cff8f766ec9cddb36c41fac2fea2e0e48fd6eb1630c76fc
-/

namespace DiskCovering.N29.Lower.Classification.NineDisk
open Exact.Interval Set
noncomputable section

/-- The original minimum-reserve leaf, path 011100100110. -/
def tightLeaf : Leaf := ⟨8857/9440, 7065683/20000000, 2360393/5000000, ⟨439101421762387373/1000000000000000000, 113684626647306627/250000000000000000⟩, -3981/163840, -39443/270848⟩

theorem tightLeaf_check : tightLeaf.check ⟨117/64, 59/32⟩ ⟨57/32, 115/64⟩ = true := by native_decide

theorem tightLeaf_bound {t s : ℝ}
    (ht : t ∈ Icc (117/64 : ℝ) (59/32)) (hs : s ∈ Icc (57/32 : ℝ) (115/64)) :
    joint t s ((t-s)^2) ≤ 1/2 ∧ joint t s (1/4) ≤ 1/2 :=
  tightLeaf.sound tightLeaf_check (by simpa [Contains] using ht) (by simpa [Contains] using hs)

end
end DiskCovering.N29.Lower.Classification.NineDisk
