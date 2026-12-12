module

public import DiskCovering.N11.Lower.Residual.Compressed.Schema

@[expose] public section

/-! Small constructors for the concrete integer square factors. These are
ordinary polynomial terms; no factorization algorithm is part of the proof. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open scoped BigOperators
open MvPolynomial

def noSquares (B : ℕ) : PolynomialCertificate B :=
  ⟨0,fun k => Fin.elim0 k⟩

def linearFactor {B : ℕ} (row : Fin B → ℚ) : FlatPoly B :=
  List.ofFn fun i : Fin B => (monomialVar i, row i)

def quotient10 {n : ℕ} (k : Fin (n*10)) : Fin n :=
  ⟨k.val/10, by have h := k.isLt; omega⟩

def remainder10 {n : ℕ} (k : Fin n) : Fin 10 :=
  ⟨k.val%10,Nat.mod_lt _ (by omega)⟩

def quadraticSquares (L V : Fin 10 → Fin 10 → ℚ) : PolynomialCertificate 10 :=
  ⟨110, Fin.addCases
    (m := 10) (n := 100)
    (fun k : Fin 10 => ⟨1/1000,linearFactor (L k),none⟩)
    (fun k : Fin 100 => ⟨V (quotient10 k) (remainder10 k)/1000,
      flatConst 1,
      some (quotient10 k,remainder10 k)⟩)⟩

def rotateIndex (s i : Fin 10) : Fin 10 :=
  ⟨(i.val+s.val)%10,Nat.mod_lt _ (by omega)⟩

def rotatedQuadraticFactor (basis : Fin 55 → Fin 10 × Fin 10)
    (row : Fin 55 → ℚ) (s : Fin 10) : FlatPoly 10 :=
  List.ofFn fun i : Fin 55 =>
    (monomialAdd (monomialVar (rotateIndex s (basis i).1))
      (monomialVar (rotateIndex s (basis i).2)), row i)

def rotatedLinearFactor (row : Fin 10 → ℚ) (s : Fin 10) : FlatPoly 10 :=
  List.ofFn fun i : Fin 10 => (monomialVar (rotateIndex s i), row i)

/-- All 650 terms are explicitly included: 55 global quadratic squares and
10 linear squares times an own-coordinate cap, for each of 10 rotations. -/
def wheelSquares (basis : Fin 55 → Fin 10 × Fin 10)
    (global : Fin 55 → Fin 55 → ℚ) (owncap : Fin 10 → Fin 10 → ℚ) :
    PolynomialCertificate 10 :=
  ⟨650, Fin.addCases (m := 550) (n := 100)
    (fun k : Fin 550 => ⟨1/1000,
      rotatedQuadraticFactor basis (global (quotient10 k)) (remainder10 k),none⟩)
    (fun k : Fin 100 => ⟨1/1000,
      rotatedLinearFactor (owncap (quotient10 k)) (remainder10 k),
      some (remainder10 k,remainder10 k)⟩)⟩

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
