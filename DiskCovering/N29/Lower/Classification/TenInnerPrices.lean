module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenPrice

open scoped BigOperators

/-! Inputs for the two original price lists.
  the offline certificate generator 2d9b8087979447b56edd2bb3a3dc275d963c95a6fbe648c20f2ef238ccc17f40
  the offline certificate generator 54aee419f6ae1e08a3eb855689b0c894ad8a63cb5436d7fa17352d481e84eb9c
  the offline certificate generator 399bfb868c470513bdcd506a08e2507b7a63e86030247b3351080534b96f4ca4
  the exact certificate input fef6af16eeb41d972cff8f766ec9cddb36c41fac2fea2e0e48fd6eb1630c76fc
-/

inductive Layer | eighteen | nineteen deriving DecidableEq, Repr
def terms : Layer → ℕ | .eighteen => 9 | .nineteen => 28
def outerCount : Layer → ℕ | .eighteen => 18 | .nineteen => 19

def radius18 : Vector ℚ 9 :=
  #v[(63/25), (66/25), (69/25), (72/25), (3/1), (78/25), (81/25), (84/25), (451/100)]

def radius19 : Vector ℚ 28 :=
  #v[(63/25), (51/20), (129/50), (261/100), (66/25), (267/100), (27/10), (273/100), (69/25), (279/100), (141/50), (57/20), (72/25), (291/100), (147/50), (297/100), (3/1), (153/50), (309/100), (78/25), (63/20), (159/50), (321/100), (81/25), (327/100), (33/10), (333/100), (451/100)]

def price18 : Vector ℚ 9 :=
  #v[(43503/200000), (88787/1000000), (31401/500000), (20459/500000), (12581/1000000), (4493/250000), (1579/100000), (2811/1000000), (84341/250000)]

def price19 : Vector ℚ 28 :=
  #v[(82251/500000), (7561/125000), (35021/1000000), (6371/250000), (2773/125000), (14119/1000000), (723/50000), (3259/200000), (2823/200000), (3429/250000), (6137/500000), (11443/1000000), (10321/1000000), (147/15625), (8441/1000000), (3773/500000), (1381/1000000), (771/200000), (1223/250000), (4611/1000000), (4079/1000000), (4027/1000000), (311/100000), (3693/1000000), (189/125000), (3381/1000000), (981/250000), (38929/125000)]

def radius : (l : Layer) → Fin (terms l) → ℚ
  | .eighteen => radius18.get
  | .nineteen => radius19.get
def price : (l : Layer) → Fin (terms l) → ℚ
  | .eighteen => price18.get
  | .nineteen => price19.get
def lam : Layer → ℚ
  | .eighteen => (10173/50000)
  | .nineteen => (105143/500000)
def outerCap : Layer → ℚ
  | .eighteen => (19/250)
  | .nineteen => (279/4000)
def shellCap : Layer → ℚ
  | .eighteen => (39/200)
  | .nineteen => (4033/20000)

theorem table_bounds (l : Layer) :
    (∀ k,149/100 < radius l k ∧ radius l k ≤ 451/100 ∧ 0 < price l k) ∧
    0 < lam l ∧ lam l + (∑ k,price l k) = 1 ∧ outerCap l ≤ shellCap l ∧
    9*shellCap l + (outerCount l : ℚ)*outerCap l < 31415/10000 := by
  cases l <;> native_decide

end DiskCovering.N29.Lower.Classification.TenPrice
