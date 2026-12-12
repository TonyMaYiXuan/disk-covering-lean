module

public import DiskCovering.Exact.Root.PolynomialExpr
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.Root
open Exact.Root.PolynomialExpr (Expr)

def centerExpr : Fin 24 → Expr 42 × Expr 42 := (
  _root_.Matrix.vecCons ((.var 0,0)) <|
  _root_.Matrix.vecCons ((.var 3,-.var 4)) <|
  _root_.Matrix.vecCons ((.const (9/20),0)) <|
  _root_.Matrix.vecCons ((.var 3,.var 4)) <|
  _root_.Matrix.vecCons ((.var 5,-.var 6)) <|
  _root_.Matrix.vecCons ((.var 5,.var 6)) <|
  _root_.Matrix.vecCons ((.var 7,.var 8)) <|
  _root_.Matrix.vecCons ((.var 1,0)) <|
  _root_.Matrix.vecCons ((.var 7,-.var 8)) <|
  _root_.Matrix.vecCons ((.var 9,.var 10)) <|
  _root_.Matrix.vecCons ((.var 9,-.var 10)) <|
  _root_.Matrix.vecCons ((.var 11,.var 12)) <|
  _root_.Matrix.vecCons ((.var 11,-.var 12)) <|
  _root_.Matrix.vecCons ((.var 13,-.var 14)) <|
  _root_.Matrix.vecCons ((.var 13,.var 14)) <|
  _root_.Matrix.vecCons ((.var 15,.var 16)) <|
  _root_.Matrix.vecCons ((.var 17,.var 18)) <|
  _root_.Matrix.vecCons ((.var 17,-.var 18)) <|
  _root_.Matrix.vecCons ((.var 15,-.var 16)) <|
  _root_.Matrix.vecCons ((.var 2,0)) <|
  _root_.Matrix.vecCons ((.var 19,-.var 20)) <|
  _root_.Matrix.vecCons ((.var 21,.var 22)) <|
  _root_.Matrix.vecCons ((.var 21,-.var 22)) <|
  _root_.Matrix.vecCons ((.var 19,.var 20)) <|
  _root_.Matrix.vecEmpty)

def activeContact : Fin 18 → Fin 24 × Fin 24 × Option (Fin 24) := (
  _root_.Matrix.vecCons ((9, 16, none)) <|
  _root_.Matrix.vecCons ((9, 19, none)) <|
  _root_.Matrix.vecCons ((11, 12, none)) <|
  _root_.Matrix.vecCons ((11, 23, none)) <|
  _root_.Matrix.vecCons ((13, 20, none)) <|
  _root_.Matrix.vecCons ((13, 22, none)) <|
  _root_.Matrix.vecCons ((15, 16, none)) <|
  _root_.Matrix.vecCons ((15, 21, none)) <|
  _root_.Matrix.vecCons ((0, 1, some 8)) <|
  _root_.Matrix.vecCons ((0, 4, some 7)) <|
  _root_.Matrix.vecCons ((0, 4, some 8)) <|
  _root_.Matrix.vecCons ((1, 8, some 13)) <|
  _root_.Matrix.vecCons ((1, 12, some 20)) <|
  _root_.Matrix.vecCons ((4, 7, some 10)) <|
  _root_.Matrix.vecCons ((4, 8, some 18)) <|
  _root_.Matrix.vecCons ((4, 10, some 17)) <|
  _root_.Matrix.vecCons ((6, 14, some 21)) <|
  _root_.Matrix.vecCons ((7, 9, some 19)) <|
  _root_.Matrix.vecEmpty)

def contactScale : Fin 18 → ℚ := (
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (3) <|
  _root_.Matrix.vecCons (12) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (12) <|
  _root_.Matrix.vecCons (12) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (12) <|
  _root_.Matrix.vecEmpty)

end DiskCovering.N24.Root
