module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
meta import Mathlib.Algebra.BigOperators.Fin
meta import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open scoped BigOperators

-- Source: the offline certificate generator 62d4b768796d4d8001ed705274d5651260375054a3534291dffe7e1a9ac94bc0
def testRadius (k : Fin 40) : ℚ := (#[(63/25), (127/50), (64/25), (129/50), (13/5), (131/50), (66/25), (133/50), (67/25), (27/10), (68/25), (137/50), (69/25), (139/50), (14/5), (141/50), (71/25), (143/50), (72/25), (29/10), (73/25), (147/50), (74/25), (149/50), (3/1), (151/50), (76/25), (79/25), (159/50), (16/5), (161/50), (81/25), (163/50), (82/25), (33/10), (83/25), (167/50), (84/25), (169/50), (451/100)] : Array ℚ).getD k.val 0
def price (k : Fin 40) : ℚ := (#[(2561/200000), (71059/1000000), (4/125), (5619/200000), (22741/1000000), (581/31250), (3341/200000), (13253/1000000), (6927/500000), (1967/250000), (10921/1000000), (5069/500000), (10401/1000000), (1231/125000), (243/25000), (9349/1000000), (4559/500000), (4413/500000), (134/15625), (4163/500000), (1011/125000), (7857/1000000), (3821/500000), (7423/1000000), (3609/500000), (7021/1000000), (471/250000), (1579/500000), (2979/1000000), (699/250000), (2621/1000000), (38/15625), (1127/500000), (2051/1000000), (233/125000), (813/500000), (711/500000), (271/250000), (817/1000000), (360809/1000000)] : Array ℚ).getD k.val 0
def lam : ℚ := (234759/1000000)
def outerCap : ℚ := (101/1250)
def fixedCap : ℚ := (933/6250)
def markedCap : ℚ := (29/160)

theorem prices_valid : (∀ k,149/100 < testRadius k ∧ testRadius k≤451/100 ∧ 0<price k) ∧
    lam + ∑ k,price k = 1 := by native_decide

end DiskCovering.N29.Lower.B18.Classification.Eighteen
