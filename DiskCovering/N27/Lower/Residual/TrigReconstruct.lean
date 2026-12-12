module

public import DiskCovering.N27.Lower.NativeKernel
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Fast exact trig interval reconstruction using `NativeKernel`'s precompiled
Taylor polynomial evaluators (`cosTaylorFrac`, `sinTaylorFrac`). Reproduces the
exact outward-rounded `10^18` / `10^20` intervals without storing them. -/
namespace DiskCovering.N27.Lower.Residual.TrigReconstruct

open Exact.Interval


@[inline] def scale18 : Nat := 1000000000000000000
@[inline] def scale20 : Nat := 100000000000000000000

@[inline] def floorScaled (scale : Nat) (num : Int) (den : Nat) : Int :=
  Int.ediv (num * (scale : Int)) (den : Int)

@[inline] def ceilScaled (scale : Nat) (num : Int) (den : Nat) : Int :=
  -Int.ediv ((-num) * (scale : Int)) (den : Int)

@[inline] def boundOfFracErr (scale : Nat) (cn : Int) (cd : Nat) (eNum : Int) (eDen : Nat) : Bounds :=
  let cE : Int := cn * (eDen : Int)
  let cdE : Int := (cd : Int) * eNum
  let dE : Nat := cd * eDen
  let s : Rat := (scale : Rat)
  ⟨((floorScaled scale (cE - cdE) dE : Int) : Rat) / s,
   ((ceilScaled scale (cE + cdE) dE : Int) : Rat) / s⟩

@[inline] def cosTurnBound18 (u : Rat) : Bounds :=
  let x := Rat.mul (Rat.mul (DiskCovering.N27.Lower.NativeKernel.rnat 2) DiskCovering.N27.Lower.NativeKernel.piApprox) u
  let (cn, cd) := DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den
  let eNum : Int := (10 : Int) * (u.num.natAbs : Int) + (u.den : Int)
  let eDen : Nat := DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den
  boundOfFracErr scale18 cn cd eNum eDen

@[inline] def sinTurnBound18 (u : Rat) : Bounds :=
  let x := Rat.mul (Rat.mul (DiskCovering.N27.Lower.NativeKernel.rnat 2) DiskCovering.N27.Lower.NativeKernel.piApprox) u
  let (cn, cd) := DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den
  let eNum : Int := (10 : Int) * (u.num.natAbs : Int) + (u.den : Int)
  let eDen : Nat := DiskCovering.N27.Lower.NativeKernel.radErrDen * u.den
  boundOfFracErr scale18 cn cd eNum eDen

@[inline] def cosRadBound (scale : Nat) (x : Rat) : Bounds :=
  let (cn, cd) := DiskCovering.N27.Lower.NativeKernel.cosTaylorFrac x.num x.den
  boundOfFracErr scale cn cd 1 DiskCovering.N27.Lower.NativeKernel.radErrDen

@[inline] def sinRadBound (scale : Nat) (x : Rat) : Bounds :=
  let (cn, cd) := DiskCovering.N27.Lower.NativeKernel.sinTaylorFrac x.num x.den
  boundOfFracErr scale cn cd 1 DiskCovering.N27.Lower.NativeKernel.radErrDen

end DiskCovering.N27.Lower.Residual.TrigReconstruct
