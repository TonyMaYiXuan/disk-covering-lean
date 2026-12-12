module

public import DiskCovering.Exact.Interval.ArithmeticDAG
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.Exact.Interval.ArithmeticDAG
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate

@[expose] public section

/-! Rational anchor intervals for the B14 staircase rows, with all arithmetic
range obligations checked by the arithmetic DAG elaborator. -/

namespace DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData

open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG

arithmetic_dag v (a : ℝ) := [
  constant (1 / 13),
  sqrt 0,
  input Real.sin (Real.pi * a),
  input Real.cos (Real.pi * a),
  mul 2 2,
  neg 4,
  add 0 5,
  sqrt 6,
  neg 7,
  add 3 8,
  inv 1,
  mul 9 10,
  constant -1,
  add 11 12,
  inv 13,
  mul 13 13,
  add 15 12,
  sqrt 16,
  mul 7 13,
  mul 18 17,
  inv 19,
  mul 2 11,
  mul 21 20,
  neg 22,
  constant 4,
  neg 15,
  add 24 25,
  sqrt 26,
  mul 7 27,
  inv 28,
  mul 21 29,
  add 22 30,
  constant (-1 / 2),
  mul 31 32,
  constant (1 / 2),
  mul 13 34]

def bF0 : Bounds := ⟨(1 / 13), (1 / 13)⟩
def bF1 : Bounds := ⟨(27735009811261 / 100000000000000), (13867504905631 / 50000000000000)⟩
def bF2 : Bounds := ⟨(2783462019201 / 20000000000000), (1739663762001 / 12500000000000)⟩
def bF3 : Bounds := ⟨(24756701718539 / 25000000000000), (99026806874159 / 100000000000000)⟩
def bF4 : Bounds := ⟨(1936915203083 / 100000000000000), (387383040617 / 20000000000000)⟩
def bF5 : Bounds := ⟨(-387383040617 / 20000000000000), (-1936915203083 / 100000000000000)⟩
def bF6 : Bounds := ⟨(2877696244611 / 50000000000000), (230215699569 / 4000000000000)⟩
def bF7 : Bounds := ⟨(5997599774713 / 25000000000000), (23990399098859 / 100000000000000)⟩
def bF8 : Bounds := ⟨(-23990399098859 / 100000000000000), (-5997599774713 / 25000000000000)⟩
def bF9 : Bounds := ⟨(75036407775297 / 100000000000000), (75036407775307 / 100000000000000)⟩
def bF10 : Bounds := ⟨(360555127546391 / 100000000000000), (72111025509281 / 20000000000000)⟩
def bF11 : Bounds := ⟨(67636903940113 / 25000000000000), (270547615760499 / 100000000000000)⟩
def bF12 : Bounds := ⟨-1, -1⟩
def bF13 : Bounds := ⟨(42636903940113 / 25000000000000), (170547615760499 / 100000000000000)⟩
def bF14 : Bounds := ⟨(7329331427039 / 12500000000000), (58634651416329 / 100000000000000)⟩
def bF15 : Bounds := ⟨(290864892415747 / 100000000000000), (290864892415909 / 100000000000000)⟩
def bF16 : Bounds := ⟨(190864892415747 / 100000000000000), (190864892415909 / 100000000000000)⟩
def bF17 : Bounds := ⟨(138153860755227 / 100000000000000), (69076930377643 / 50000000000000)⟩
def bF18 : Bounds := ⟨(40915053674509 / 100000000000000), (40915053674533 / 100000000000000)⟩
def bF19 : Bounds := ⟨(56525726281407 / 100000000000000), (11305145256293 / 20000000000000)⟩
def bF20 : Bounds := ⟨(176910597312909 / 100000000000000), (44227649328273 / 25000000000000)⟩
def bF21 : Bounds := ⟨(3765295064273 / 10000000000000), (7530590128549 / 20000000000000)⟩
def bF22 : Bounds := ⟨(16653014971997 / 25000000000000), (16653014972021 / 25000000000000)⟩
def bF23 : Bounds := ⟨(-16653014972021 / 25000000000000), (-16653014971997 / 25000000000000)⟩
def bF24 : Bounds := ⟨4, 4⟩
def bF25 : Bounds := ⟨(-290864892415909 / 100000000000000), (-290864892415747 / 100000000000000)⟩
def bF26 : Bounds := ⟨(109135107584091 / 100000000000000), (109135107584253 / 100000000000000)⟩
def bF27 : Bounds := ⟨(104467749848501 / 100000000000000), (5223387492429 / 5000000000000)⟩
def bF28 : Bounds := ⟨(5012446023649 / 20000000000000), (25062230118273 / 100000000000000)⟩
def bF29 : Bounds := ⟨(399006790409643 / 100000000000000), (399006790410089 / 100000000000000)⟩
def bF30 : Bounds := ⟨(37559457463521 / 25000000000000), (18779728731789 / 12500000000000)⟩
def bF31 : Bounds := ⟨(27106236217759 / 12500000000000), (54212472435599 / 25000000000000)⟩
def bF32 : Bounds := ⟨(-1 / 2), (-1 / 2)⟩
def bF33 : Bounds := ⟨(-54212472435599 / 50000000000000), (-27106236217759 / 25000000000000)⟩
def bF34 : Bounds := ⟨(1 / 2), (1 / 2)⟩
def bF35 : Bounds := ⟨(42636903940113 / 50000000000000), (341095231521 / 400000000000)⟩

theorem sinF_check : Exact.Interval.RationalTrig.checkSinTurn (1 / 45) (2783462019201 / 20000000000000) (1739663762001 / 12500000000000) = true := by
  native_decide

theorem sinF_contains : Contains ⟨(2783462019201 / 20000000000000), (1739663762001 / 12500000000000)⟩
    (Real.sin (Real.pi * ((2 / 45) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.sinTurnBounds_sound (1 / 45) (2783462019201 / 20000000000000) (1739663762001 / 12500000000000) sinF_check
  have he : 2 * Real.pi * (((1 / 45) : ℚ) : ℝ) = Real.pi * ((2 / 45) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

theorem cosF_check : Exact.Interval.RationalTrig.checkCosTurn (1 / 45) (24756701718539 / 25000000000000) (99026806874159 / 100000000000000) = true := by
  native_decide

theorem cosF_contains : Contains ⟨(24756701718539 / 25000000000000), (99026806874159 / 100000000000000)⟩
    (Real.cos (Real.pi * ((2 / 45) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.cosTurnBounds_sound (1 / 45) (24756701718539 / 25000000000000) (99026806874159 / 100000000000000) cosF_check
  have he : 2 * Real.pi * (((1 / 45) : ℚ) : ℝ) = Real.pi * ((2 / 45) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

arithmetic_dag_ranges v rF bF at ((2 / 45) : ℝ)
  inputs [sinF_contains, cosF_contains]
  nodes [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]

theorem sinValueF_check : Exact.Interval.RationalTrig.checkSinTurn (2493 / 25000) (11727220927273 / 20000000000000) (3664756539773 / 6250000000000) = true := by
  native_decide

theorem sinValueF_contains : Contains ⟨(11727220927273 / 20000000000000), (3664756539773 / 6250000000000)⟩
    (Real.sin (Real.pi * ((2493 / 12500) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.sinTurnBounds_sound (2493 / 25000) (11727220927273 / 20000000000000) (3664756539773 / 6250000000000) sinValueF_check
  have he : 2 * Real.pi * (((2493 / 25000) : ℚ) : ℝ) = Real.pi * ((2493 / 12500) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

def lineF : DiskCovering.Energy.Analytic.ConcaveSupportCertificate.Certificate := {
  anchor := (2 / 45)
  valueUpper := (2493 / 12500)
  derivativeLower := (-667 / 1000)
  derivativeUpper := (-333 / 500)
  price := 2 / 3
  intercept := (2291 / 10000)
  errorUpper := (20257 / 675000000)
}

theorem lineF_check : DiskCovering.Energy.Analytic.ConcaveSupportCertificate.check 0 (4473 / 50000) lineF = true := by
  decide +kernel

def bJ0 : Bounds := ⟨(1 / 13), (1 / 13)⟩
def bJ1 : Bounds := ⟨(27735009811261 / 100000000000000), (13867504905631 / 50000000000000)⟩
def bJ2 : Bounds := ⟨(1960342806591 / 20000000000000), (4900857016479 / 50000000000000)⟩
def bJ3 : Bounds := ⟨(49759236333609 / 50000000000000), (99518472667221 / 100000000000000)⟩
def bJ4 : Bounds := ⟨(480367989919 / 50000000000000), (960735979839 / 100000000000000)⟩
def bJ5 : Bounds := ⟨(-960735979839 / 100000000000000), (-480367989919 / 50000000000000)⟩
def bJ6 : Bounds := ⟨(1682892928117 / 25000000000000), (673157171247 / 10000000000000)⟩
def bJ7 : Bounds := ⟨(25945272618471 / 100000000000000), (6486318154619 / 25000000000000)⟩
def bJ8 : Bounds := ⟨(-6486318154619 / 25000000000000), (-25945272618471 / 100000000000000)⟩
def bJ9 : Bounds := ⟨(36786600024371 / 50000000000000), (58858560039 / 80000000000)⟩
def bJ10 : Bounds := ⟨(360555127546391 / 100000000000000), (72111025509281 / 20000000000000)⟩
def bJ11 : Bounds := ⟨(265271945275703 / 100000000000000), (265271945275743 / 100000000000000)⟩
def bJ12 : Bounds := ⟨-1, -1⟩
def bJ13 : Bounds := ⟨(165271945275703 / 100000000000000), (165271945275743 / 100000000000000)⟩
def bJ14 : Bounds := ⟨(12101267378823 / 20000000000000), (60506336894131 / 100000000000000)⟩
def bJ15 : Bounds := ⟨(273148158952149 / 100000000000000), (136574079476141 / 50000000000000)⟩
def bJ16 : Bounds := ⟨(173148158952149 / 100000000000000), (86574079476141 / 50000000000000)⟩
def bJ17 : Bounds := ⟨(6579288695447 / 5000000000000), (128501732333 / 97656250000)⟩
def bJ18 : Bounds := ⟨(42880256763631 / 100000000000000), (857605135273 / 2000000000000)⟩
def bJ19 : Bounds := ⟨(14106079429141 / 25000000000000), (14106079429153 / 25000000000000)⟩
def bJ20 : Bounds := ⟨(44307137439501 / 25000000000000), (35445709951631 / 20000000000000)⟩
def bJ21 : Bounds := ⟨(26001197485581 / 100000000000000), (13000598742797 / 50000000000000)⟩
def bJ22 : Bounds := ⟨(46081545223409 / 100000000000000), (46081545223473 / 100000000000000)⟩
def bJ23 : Bounds := ⟨(-46081545223473 / 100000000000000), (-46081545223409 / 100000000000000)⟩
def bJ24 : Bounds := ⟨4, 4⟩
def bJ25 : Bounds := ⟨(-136574079476141 / 50000000000000), (-273148158952149 / 100000000000000)⟩
def bJ26 : Bounds := ⟨(63425920523859 / 50000000000000), (126851841047851 / 100000000000000)⟩
def bJ27 : Bounds := ⟨(22525704521521 / 20000000000000), (22525704521533 / 20000000000000)⟩
def bJ28 : Bounds := ⟨(29221777236699 / 100000000000000), (29221777236721 / 100000000000000)⟩
def bJ29 : Bounds := ⟨(42776316781623 / 12500000000000), (342210534253243 / 100000000000000)⟩
def bJ30 : Bounds := ⟨(4448941841379 / 5000000000000), (88978836827693 / 100000000000000)⟩
def bJ31 : Bounds := ⟨(135060382050989 / 100000000000000), (67530191025583 / 50000000000000)⟩
def bJ32 : Bounds := ⟨(-1 / 2), (-1 / 2)⟩
def bJ33 : Bounds := ⟨(-67530191025583 / 100000000000000), (-33765095512747 / 50000000000000)⟩
def bJ34 : Bounds := ⟨(1 / 2), (1 / 2)⟩
def bJ35 : Bounds := ⟨(82635972637851 / 100000000000000), (5164748289867 / 6250000000000)⟩

theorem sinJ_check : Exact.Interval.RationalTrig.checkSinTurn (1 / 64) (1960342806591 / 20000000000000) (4900857016479 / 50000000000000) = true := by
  native_decide

theorem sinJ_contains : Contains ⟨(1960342806591 / 20000000000000), (4900857016479 / 50000000000000)⟩
    (Real.sin (Real.pi * ((1 / 32) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.sinTurnBounds_sound (1 / 64) (1960342806591 / 20000000000000) (4900857016479 / 50000000000000) sinJ_check
  have he : 2 * Real.pi * (((1 / 64) : ℚ) : ℝ) = Real.pi * ((1 / 32) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

theorem cosJ_check : Exact.Interval.RationalTrig.checkCosTurn (1 / 64) (49759236333609 / 50000000000000) (99518472667221 / 100000000000000) = true := by
  native_decide

theorem cosJ_contains : Contains ⟨(49759236333609 / 50000000000000), (99518472667221 / 100000000000000)⟩
    (Real.cos (Real.pi * ((1 / 32) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.cosTurnBounds_sound (1 / 64) (49759236333609 / 50000000000000) (99518472667221 / 100000000000000) cosJ_check
  have he : 2 * Real.pi * (((1 / 64) : ℚ) : ℝ) = Real.pi * ((1 / 32) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

arithmetic_dag_ranges v rJ bJ at ((1 / 32) : ℝ)
  inputs [sinJ_contains, cosJ_contains]
  nodes [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]

theorem sinValueJ_check : Exact.Interval.RationalTrig.checkSinTurn (206853 / 2000000) (60506528666201 / 100000000000000) (15126632166551 / 25000000000000) = true := by
  native_decide

theorem sinValueJ_contains : Contains ⟨(60506528666201 / 100000000000000), (15126632166551 / 25000000000000)⟩
    (Real.sin (Real.pi * ((206853 / 1000000) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.sinTurnBounds_sound (206853 / 2000000) (60506528666201 / 100000000000000) (15126632166551 / 25000000000000) sinValueJ_check
  have he : 2 * Real.pi * (((206853 / 2000000) : ℚ) : ℝ) = Real.pi * ((206853 / 1000000) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

theorem cosValueJ_check : Exact.Interval.RationalTrig.checkCosTurn (23801 / 250000) (20658985838807 / 25000000000000) (82635943355231 / 100000000000000) = true := by
  native_decide

theorem cosValueJ_contains : Contains ⟨(20658985838807 / 25000000000000), (82635943355231 / 100000000000000)⟩
    (Real.cos (Real.pi * ((23801 / 125000) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.cosTurnBounds_sound (23801 / 250000) (20658985838807 / 25000000000000) (82635943355231 / 100000000000000) cosValueJ_check
  have he : 2 * Real.pi * (((23801 / 250000) : ℚ) : ℝ) = Real.pi * ((23801 / 125000) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

def lineJ : DiskCovering.Energy.Analytic.ConcaveSupportCertificate.Certificate := {
  anchor := (1 / 32)
  valueUpper := (2483 / 12500)
  derivativeLower := (-169 / 250)
  derivativeUpper := (-27 / 40)
  price := 2 / 3
  intercept := (1099 / 5000)
  errorUpper := (7 / 24000)
}

theorem lineJ_check : DiskCovering.Energy.Analytic.ConcaveSupportCertificate.check 0 (4473 / 50000) lineJ = true := by
  decide +kernel

end DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData
