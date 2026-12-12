module

public import DiskCovering.N27.Lower.Candidate.ResponseData
public import DiskCovering.N27.Lower.Candidate.Bundle00
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N27.Lower.Candidate.Blocks.Laplace.Part00
public import DiskCovering.N27.Lower.Candidate.Blocks.Laplace.Part01
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.ResponseBounds

open Exact.Interval DiskCovering.N27.Lower.Candidate.ResponseData DiskCovering.N27.Lower.Candidate.Blocks.Laplace

def CoefficientAt (e : Fin 105) : Prop :=
  CheckSubset (kappaBox (DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).left (DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).right)
    ⟨(DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).kLo,(DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).kHi⟩

instance (e : Fin 105) : Decidable (CoefficientAt e) := by unfold CoefficientAt; infer_instance

end DiskCovering.N27.Lower.Candidate.Blocks.ResponseBounds
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.ResponseData
open DiskCovering.N27.Lower.Candidate.ResponseData (delta inverseProposal responseProposal weightMid)

open scoped Matrix BigOperators
open Exact.Interval

open Exact.Certificate.FiniteTable

@[noinline] def yTable : FiniteMatrix ℚ 48 48 := materialize inverseProposal
@[noinline] def tTable : FiniteMatrix ℚ 48 15 := materialize responseProposal

theorem yRead : yTable.get = inverseProposal := materialize_get _
theorem tRead : tTable.get = responseProposal := materialize_get _

def WeightAt (e : Rod) : Prop := weightMid e - delta ≤ (DiskCovering.N27.Lower.Candidate.ActualStress.weightBounds e).lo ∧
    (DiskCovering.N27.Lower.Candidate.ActualStress.weightBounds e).hi ≤ weightMid e + delta

instance (e : Rod) : Decidable (WeightAt e) := by unfold WeightAt; infer_instance

end DiskCovering.N27.Lower.Candidate.Blocks.ResponseData
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.ResponseData
open DiskCovering.N27.Lower.Candidate.Blocks.Laplace
open DiskCovering.N27.Lower.Candidate.ResponseData (inverseBound inverseResidual proposalBound responseResidual)

open scoped Matrix BigOperators
open Exact.Interval

def aSource : Matrix (Fin 48) (Fin 48) ℚ := (fun | 0 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a0 | 1 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a1 | 2 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a2 | 3 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a3 | 4 => a4 | 5 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a5 | 6 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a6 | 7 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a7 | 8 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a8 | 9 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a9 | 10 => a10 | 11 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a11 | 12 => a12 | 13 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a13 | 14 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a14 | 15 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a15 | 16 => a16 | 17 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a17 | 18 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a18 | 19 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a19 | 20 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a20 | 21 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a21 | 22 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a22 | 23 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a23 | 24 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a24 | 25 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a25 | 26 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a26 | 27 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a27 | 28 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a28 | 29 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a29 | 30 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a30 | 31 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a31 | 32 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a32 | 33 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a33 | 34 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a34 | 35 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a35 | 36 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a36 | 37 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a37 | 38 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a38 | 39 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a39 | 40 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a40 | 41 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a41 | 42 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a42 | 43 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a43 | 44 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a44 | 45 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a45 | 46 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a46 | _ => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.a47)
def fSource : Matrix (Fin 48) (Fin 15) ℚ := (fun | 0 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f4 | 5 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f5 | 6 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f6 | 7 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f7 | 8 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f8 | 9 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f9 | 10 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f10 | 11 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f11 | 12 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f12 | 13 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f13 | 14 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f14 | 15 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f15 | 16 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f16 | 17 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f17 | 18 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f18 | 19 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f19 | 20 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f20 | 21 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f21 | 22 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f22 | 23 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f23 | 24 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f24 | 25 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f25 | 26 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f26 | 27 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f27 | 28 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f28 | 29 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f29 | 30 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f30 | 31 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f31 | 32 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f32 | 33 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f33 | 34 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f34 | 35 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f35 | 36 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f36 | 37 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f37 | 38 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f38 | 39 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f39 | 40 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f40 | 41 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f41 | 42 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f42 | 43 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f43 | 44 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f44 | 45 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f45 | 46 => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f46 | _ => DiskCovering.N27.Lower.Candidate.Blocks.Laplace.f47)

@[noinline] def aTable : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 48 48 := Exact.Certificate.FiniteTable.materialize aSource
@[noinline] def fTable : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 48 15 := Exact.Certificate.FiniteTable.materialize fSource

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

end DiskCovering.N27.Lower.Candidate.Blocks.ResponseData
end
