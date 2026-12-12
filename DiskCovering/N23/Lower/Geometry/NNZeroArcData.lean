module

public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Only two prescribed radius/phase points. The price theorem lives in
NNZeroArcPrice; these are transparent, small rational input records. -/
namespace DiskCovering.N23.Lower.Geometry.NNZeroArcData
open Exact.Interval

structure Certificate where
  radius : ℚ
  price : ℚ
  phase : ℚ
  value : ℚ
  bound : ℚ
  sinPhase : Bounds
  cosPhase : Bounds
  sinValue : Bounds
  cosValue : Bounds
  deriving DecidableEq,Repr

def ordinary : Certificate where
  radius := 2
  price := (23 / 100)
  phase := (6 / 25)
  value := (78627343241 / 500000000000)
  bound := (21 / 200)
  sinPhase := ⟨(68454710592868867 / 100000000000000000), (17113677648217217 / 25000000000000000)⟩
  cosPhase := ⟨(2278026960691911 / 3125000000000000), (72896862742141153 / 100000000000000000)⟩
  sinValue := ⟨(9483560120174361 / 20000000000000000), (23708900300435903 / 50000000000000000)⟩
  cosValue := ⟨(44021449846001101 / 50000000000000000), (88042899692002203 / 100000000000000000)⟩

def repeated : Certificate where
  radius := (3 / 2)
  price := (23 / 50)
  phase := (1 / 6)
  value := (212566478889 / 1000000000000)
  bound := (137 / 1000)
  sinPhase := ⟨(49999999999999999 / 100000000000000000), (50000000000000001 / 100000000000000000)⟩
  cosPhase := ⟨(10825317547305483 / 12500000000000000), (17320508075688773 / 20000000000000000)⟩
  sinValue := ⟨(61925794892526077 / 100000000000000000), (30962897446263039 / 50000000000000000)⟩
  cosValue := ⟨(1570375232475193 / 2000000000000000), (78518761623759651 / 100000000000000000)⟩

end DiskCovering.N23.Lower.Geometry.NNZeroArcData
