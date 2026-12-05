module

public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData00
public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData12
public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData24
public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData36
public import DiskCovering.N27.Lower.Candidate.Blocks.ResponseCache
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseData

open scoped Matrix BigOperators
open _root_.DiskCovering.Interval

def aSource : Matrix (Fin 48) (Fin 48) ℚ := ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47]
def fSource : Matrix (Fin 48) (Fin 15) ℚ := ![f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47]

@[noinline] def aTable : FiniteTable.FiniteMatrix ℚ 48 48 := FiniteTable.materialize aSource
@[noinline] def fTable : FiniteTable.FiniteMatrix ℚ 48 15 := FiniteTable.materialize fSource

def InverseAt (i : Fin 48) : Prop :=
  let y : Matrix (Fin 48) (Fin 48) ℚ := yTable.get
  let a : Matrix (Fin 48) (Fin 48) ℚ := aTable.get
  let residual : Matrix (Fin 48) (Fin 48) ℚ := 1 - y * a
  (∑ j, |y i j|) ≤ inverseBound ∧
  (∑ j, |residual i j|) ≤ inverseResidual

def ResponseAt (i : Fin 48) : Prop :=
  let a : Matrix (Fin 48) (Fin 48) ℚ := aTable.get
  let t : Matrix (Fin 48) (Fin 15) ℚ := tTable.get
  let f : Matrix (Fin 48) (Fin 15) ℚ := fTable.get
  let residual : Matrix (Fin 48) (Fin 15) ℚ := a * t + f
  (∑ j, |t i j|) ≤ proposalBound ∧
  (∑ j, |residual i j|) ≤ responseResidual

instance (i : Fin 48) : Decidable (InverseAt i) := by unfold InverseAt; infer_instance
instance (i : Fin 48) : Decidable (ResponseAt i) := by unfold ResponseAt; infer_instance

end DiskCovering.N27.Candidate.ResponseData
