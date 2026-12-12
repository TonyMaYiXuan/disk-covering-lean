module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N30.Lower.Classification.AngleSupport
meta import DiskCovering.N30.Lower.Classification.AngleSupport
public import DiskCovering.N30.Root.Comparison
meta import DiskCovering.N30.Root.Comparison

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerAreaBudget
open Root (upperRadiusQ)

structure Support where
  slope : ℚ
  offset : ℚ
  floor : ℚ
  deriving DecidableEq

def support (b : Nat) : Support :=
  match b with
  | 15 => ⟨182/100,42439/100000,5331/100⟩
  | 16 => ⟨1315/1000,21824/100000,50172/1000⟩
  | 17 => ⟨1119/1000,14333/100000,48318/1000⟩
  | 18 => ⟨1009/1000,10374/100000,47037/1000⟩
  | _ => ⟨1,10061/100000,4597/100⟩

def valid (b : Nat) : Bool :=
  let s := support b
  DiskCovering.N30.Lower.Classification.AngleSupport.check s.slope s.offset 15 0 (1/2) &&
    decide (1 ≤ s.slope ∧ 0 ≤ s.offset ∧ 0 ≤ s.floor ∧
      2*upperRadiusQ^2*s.floor + b*s.offset < s.slope*(2*(3141592/1000000)))

theorem rows : ∀ i : Fin 5, valid (15+i.val)=true := by native_decide

def deficitCap (n b : Nat) : ℚ :=
  ((2*n-b-2 : ℕ):ℚ)*(12990382/10000000) - (support b).floor

end DiskCovering.N30.Lower.Classification.OwnerAreaBudget
