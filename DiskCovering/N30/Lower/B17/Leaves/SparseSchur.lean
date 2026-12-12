module

public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.SparseSchur
open Energy.Schur.Exact.HermitianSchur

variable {n : Nat}

/-- Native sparse Hermitian Schur checker routed through the shared precompiled bridge. -/
@[no_expose] def check (ts : Terms n) : Bool :=
  DiskCovering.Energy.Schur.HermitianSchurBridge.check ts

theorem check_eq (ts : Terms n) : check ts = Energy.Schur.Exact.HermitianSchur.check ts :=
  DiskCovering.Energy.Schur.HermitianSchurBridge.check_eq ts

end DiskCovering.N30.Lower.B17.Leaves.SparseSchur
