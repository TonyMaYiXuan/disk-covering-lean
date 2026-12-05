module

public import DiskCovering.Exact.Root.PolynomialExpr
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.Root
open PolynomialExpr (Expr)

def centerExpr : Fin 24 → Expr 42 × Expr 42 := ![(.var 0,0),
  (.var 3,-.var 4),
  (.const (9/20),0),
  (.var 3,.var 4),
  (.var 5,-.var 6),
  (.var 5,.var 6),
  (.var 7,.var 8),
  (.var 1,0),
  (.var 7,-.var 8),
  (.var 9,.var 10),
  (.var 9,-.var 10),
  (.var 11,.var 12),
  (.var 11,-.var 12),
  (.var 13,-.var 14),
  (.var 13,.var 14),
  (.var 15,.var 16),
  (.var 17,.var 18),
  (.var 17,-.var 18),
  (.var 15,-.var 16),
  (.var 2,0),
  (.var 19,-.var 20),
  (.var 21,.var 22),
  (.var 21,-.var 22),
  (.var 19,.var 20)]

def activeContact : Fin 18 → Fin 24 × Fin 24 × Option (Fin 24) := ![(9, 16, none),
  (9, 19, none),
  (11, 12, none),
  (11, 23, none),
  (13, 20, none),
  (13, 22, none),
  (15, 16, none),
  (15, 21, none),
  (0, 1, some 8),
  (0, 4, some 7),
  (0, 4, some 8),
  (1, 8, some 13),
  (1, 12, some 20),
  (4, 7, some 10),
  (4, 8, some 18),
  (4, 10, some 17),
  (6, 14, some 21),
  (7, 9, some 19)]

def contactScale : Fin 18 → ℚ := ![2,
  2,
  2,
  2,
  2,
  2,
  2,
  3,
  12,
  11,
  11,
  12,
  12,
  11,
  11,
  11,
  11,
  12]

end DiskCovering.N24.Root
