module

public import DiskCovering.N19.Lower.Energy.Scalar.CapacityGapCore
meta import DiskCovering.N19.Lower.Energy.Scalar.CapacityGapCore

@[expose] public section

/-! Generated exact witnesses. The 24 intervals and inverse-function
directions are fixed in CapacityGapCore, whose soundness covers every real
point in [5/2,7/2].  No finite sample is treated as a continuous proof. -/

namespace DiskCovering.N19.Lower.Energy.Scalar.CapacityGapData
open DiskCovering.N19.Lower.Energy.Scalar.CapacityGapCore

def actual : Certificate := (fun k => match k.val with
  | 0 => ⟨449331 / 2000000, 1180669 / 4000000⟩
  | 1 => ⟨10879641 / 50000000, 28830767 / 100000000⟩
  | 2 => ⟨2637491 / 12500000, 28184431 / 100000000⟩
  | 3 => ⟨819331 / 4000000, 27573561 / 100000000⟩
  | 4 => ⟨1990491 / 10000000, 843583 / 3125000⟩
  | 5 => ⟨19361057 / 100000000, 26444739 / 100000000⟩
  | 6 => ⟨942423 / 5000000, 25921247 / 100000000⟩
  | 7 => ⟨9182147 / 50000000, 25421959 / 100000000⟩
  | 8 => ⟨17906083 / 100000000, 2494493 / 10000000⟩
  | 9 => ⟨3494331 / 20000000, 24488451 / 100000000⟩
  | 10 => ⟨3411817 / 20000000, 12025503 / 50000000⟩
  | 11 => ⟨3333333 / 20000000, 23631243 / 100000000⟩
  | 12 => ⟨1629287 / 10000000, 11613977 / 50000000⟩
  | 13 => ⟨15936333 / 100000000, 5710013 / 25000000⟩
  | 14 => ⟨623833 / 4000000, 22466553 / 100000000⟩
  | 15 => ⟨3054047 / 20000000, 2763321 / 12500000⟩
  | 16 => ⟨93491 / 625000, 4351857 / 20000000⟩
  | 17 => ⟨14659887 / 100000000, 4284793 / 20000000⟩
  | 18 => ⟨2874677 / 20000000, 21099931 / 100000000⟩
  | 19 => ⟨2819659 / 20000000, 20786559 / 100000000⟩
  | 20 => ⟨6916961 / 50000000, 10241639 / 50000000⟩
  | 21 => ⟨13579629 / 100000000, 20189559 / 100000000⟩
  | 22 => ⟨13334831 / 100000000, 19904913 / 100000000⟩
  | _ => ⟨13098987 / 100000000, 19628887 / 100000000⟩)

theorem actual_check : check actual = true := by native_decide

end DiskCovering.N19.Lower.Energy.Scalar.CapacityGapData
