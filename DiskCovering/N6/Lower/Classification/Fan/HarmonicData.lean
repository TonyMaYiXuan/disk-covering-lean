module

public import DiskCovering.N6.Lower.Classification.Fan.Model

@[expose] public section

/-! An exact two-by-two elimination for the fan's eight free vertices.
This is a symbolic identity in seven raw edge weights. Positivity is not
assumed here; the four displayed denominators must only be nonzero.
The actual root's positive interval bounds discharge them in Response. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace DiskCovering.N6.Lower.Classification.Fan.HarmonicData

open scoped BigOperators Matrix
noncomputable section

structure Parameters where
  u : ℝ
  v : ℝ
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  ell : ℝ

def rawWeight (P : Parameters) : Edge → ℝ :=
  (Fin.cons (P.u) (Fin.cons (P.v) (Fin.cons (P.v) (Fin.cons (P.w) (Fin.cons (P.x) (Fin.cons (P.y) (Fin.cons (P.y) (Fin.cons (P.x) (Fin.cons (P.w) (![P.v, P.v, P.u, P.z, 1, P.ell, P.z, P.ell, 1]))))))))) : Fin 18 → ℝ)

def da (P : Parameters) : ℝ := 2*(P.u+P.z)
def db (P : Parameters) : ℝ := 2*(P.y+P.ell)
def dc (P : Parameters) : ℝ := P.w+P.x+1
def K (P : Parameters) : ℝ := P.z^2/da P+P.ell^2/db P
def L (P : Parameters) : ℝ := P.z+P.ell+1-1/dc P-K P
def denominator (P : Parameters) : ℝ := (L P)^2-(K P)^2

def rhsPlus (P : Parameters) (p : Anchor → ℝ) : ℝ :=
  (P.z*P.u/da P)*(p 0+p 5)+(P.w*p 1+P.x*p 2)/dc P+
    (P.ell*P.y/db P)*(p 2+p 3)

def rhsMinus (P : Parameters) (p : Anchor → ℝ) : ℝ :=
  (P.z*P.u/da P)*(p 0+p 5)+(P.w*p 4+P.x*p 3)/dc P+
    (P.ell*P.y/db P)*(p 2+p 3)

def qPlus (P : Parameters) (p : Anchor → ℝ) : ℝ :=
  (L P*rhsPlus P p+K P*rhsMinus P p)/denominator P

def qMinus (P : Parameters) (p : Anchor → ℝ) : ℝ :=
  (K P*rhsPlus P p+L P*rhsMinus P p)/denominator P

def solve (P : Parameters) (p : Anchor → ℝ) : Free → ℝ :=
  ![(P.u*(p 0+p 5)+P.z*(qPlus P p+qMinus P p))/da P,
    (p 0+p 1)/2,
    (P.w*p 1+P.x*p 2+qPlus P p)/dc P,
    (P.y*(p 2+p 3)+P.ell*(qPlus P p+qMinus P p))/db P,
    (P.w*p 4+P.x*p 3+qMinus P p)/dc P,
    (p 4+p 5)/2,
    qPlus P p,
    qMinus P p]

def operator (P : Parameters) (f : Free → ℝ) : Free → ℝ :=
  ![da P*f 0-P.z*(f 6+f 7),
    2*P.v*f 1,
    dc P*f 2-f 6,
    db P*f 3-P.ell*(f 6+f 7),
    dc P*f 4-f 7,
    2*P.v*f 5,
    (P.z+P.ell+1)*f 6-P.z*f 0-f 2-P.ell*f 3,
    (P.z+P.ell+1)*f 7-P.z*f 0-P.ell*f 3-f 4]

def boundaryRhs (P : Parameters) (p : Anchor → ℝ) : Free → ℝ :=
  ![P.u*(p 0+p 5),P.v*(p 0+p 1),P.w*p 1+P.x*p 2,
    P.y*(p 2+p 3),P.x*p 3+P.w*p 4,P.v*(p 4+p 5),0,0]

def basis (j : Anchor) (i : Anchor) : ℝ := if i=j then 1 else 0

def matrix (P : Parameters) : Matrix Free Anchor ℝ :=
  fun i j => solve P (basis j) i

theorem coupled_plus (P : Parameters) (p : Anchor → ℝ)
    (hd : denominator P ≠ 0) :
    L P*qPlus P p-K P*qMinus P p = rhsPlus P p := by
  unfold qPlus qMinus denominator
  have hd' : (L P)^2-(K P)^2 ≠ 0 := hd
  field_simp [hd']; ring

theorem coupled_minus (P : Parameters) (p : Anchor → ℝ)
    (hd : denominator P ≠ 0) :
    L P*qMinus P p-K P*qPlus P p = rhsMinus P p := by
  unfold qPlus qMinus denominator
  have hd' : (L P)^2-(K P)^2 ≠ 0 := hd
  field_simp [hd']; ring

/-- Substituting the four center eliminations reduces the last two vertex
equations exactly to the displayed two-by-two system. -/
theorem solve_equations (P : Parameters) (p : Anchor → ℝ)
    (ha : da P ≠ 0) (hb : db P ≠ 0) (hc : dc P ≠ 0)
    (hd : denominator P ≠ 0) :
    operator P (solve P p) = boundaryRhs P p := by
  have hplus := coupled_plus P p hd
  have hminus := coupled_minus P p hd
  funext i
  fin_cases i
  · dsimp only [operator,solve,boundaryRhs,Matrix.cons_val]
    norm_num
    field_simp [ha]
    ring
  · dsimp only [operator,solve,boundaryRhs,Matrix.cons_val]
    norm_num; ring
  · dsimp only [operator,solve,boundaryRhs,Matrix.cons_val]
    norm_num
    field_simp [hc]
    ring
  · dsimp only [operator,solve,boundaryRhs,Matrix.cons_val]
    norm_num
    field_simp [hb]
    ring
  · dsimp only [operator,solve,boundaryRhs,Matrix.cons_val]
    norm_num
    field_simp [hc]
    ring
  · dsimp only [operator,solve,boundaryRhs,Matrix.cons_val]
    norm_num; ring
  · change (P.z+P.ell+1)*qPlus P p -
        P.z*((P.u*(p 0+p 5)+P.z*(qPlus P p+qMinus P p))/da P) -
        (P.w*p 1+P.x*p 2+qPlus P p)/dc P -
        P.ell*((P.y*(p 2+p 3)+P.ell*(qPlus P p+qMinus P p))/db P) = 0
    calc
      _ = L P*qPlus P p-K P*qMinus P p-rhsPlus P p := by
        simp only [L,K,rhsPlus]
        ring
      _ = 0 := by linarith
  · change (P.z+P.ell+1)*qMinus P p -
        P.z*((P.u*(p 0+p 5)+P.z*(qPlus P p+qMinus P p))/da P) -
        P.ell*((P.y*(p 2+p 3)+P.ell*(qPlus P p+qMinus P p))/db P) -
        (P.w*p 4+P.x*p 3+qMinus P p)/dc P = 0
    calc
      _ = L P*qMinus P p-K P*qPlus P p-rhsMinus P p := by
        simp only [L,K,rhsMinus]
        ring
      _ = 0 := by linarith

theorem free_action (P : Parameters) (f : Free → ℝ) :
    (Energy.Harmonic.DirichletResponse.freeLaplacian edges (rawWeight P)).mulVec f =
      operator P f := by
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec,dotProduct,Energy.Harmonic.DirichletResponse.freeLaplacian,
      Energy.Harmonic.DirichletResponse.laplacian,Energy.Harmonic.DirichletResponse.incidence,
      edges,rawWeight,operator,da,db,dc,Fin.sum_univ_succ,
      Fin.castAdd,Fin.castLE,Fin.natAdd,Fin.eq_mk_iff_val_eq] <;>
    ring_nf <;> simp only [true_or]

theorem boundary_column (P : Parameters) (j : Anchor) :
    (fun i => Energy.Harmonic.DirichletResponse.boundaryBlock edges (rawWeight P) i j) =
      -boundaryRhs P (basis j) := by
  funext i
  fin_cases i <;> fin_cases j <;>
    norm_num [Energy.Harmonic.DirichletResponse.boundaryBlock,Energy.Harmonic.DirichletResponse.laplacian,
      Energy.Harmonic.DirichletResponse.incidence,edges,rawWeight,boundaryRhs,basis,
      Fin.sum_univ_succ,Fin.castAdd,Fin.castLE,Fin.natAdd,
      Fin.eq_mk_iff_val_eq]

/-- Complete Dirichlet matrix equation for all six boundary coordinates. -/
theorem matrix_equation (P : Parameters)
    (ha : da P ≠ 0) (hb : db P ≠ 0) (hc : dc P ≠ 0)
    (hd : denominator P ≠ 0) :
    Energy.Harmonic.DirichletResponse.freeLaplacian edges (rawWeight P) * matrix P +
      Energy.Harmonic.DirichletResponse.boundaryBlock edges (rawWeight P) = 0 := by
  ext i j
  have hsolve := congrFun (solve_equations P (basis j) ha hb hc hd) i
  have hfree := congrFun (free_action P (solve P (basis j))) i
  have hbound := congrFun (boundary_column P j) i
  change (∑ k, Energy.Harmonic.DirichletResponse.freeLaplacian edges (rawWeight P) i k *
      solve P (basis j) k) +
    Energy.Harmonic.DirichletResponse.boundaryBlock edges (rawWeight P) i j = 0
  change (∑ k, Energy.Harmonic.DirichletResponse.freeLaplacian edges (rawWeight P) i k *
      solve P (basis j) k) = operator P (solve P (basis j)) i at hfree
  change Energy.Harmonic.DirichletResponse.boundaryBlock edges (rawWeight P) i j =
      -boundaryRhs P (basis j) i at hbound
  rw [hfree,hsolve,hbound]
  ring

end
end DiskCovering.N6.Lower.Classification.Fan.HarmonicData
