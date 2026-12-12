module

public import DiskCovering.N14.Lower.Candidate.ResponseData
public import DiskCovering.N14.Root.Realization
public import DiskCovering.Energy.Graph.LinearResponse
public import Mathlib.Data.List.FinRange
meta import DiskCovering.N14.Lower.Candidate.ResponseData
meta import DiskCovering.N14.Root.Realization
meta import DiskCovering.Energy.Graph.LinearResponse

@[expose] public section
/-! Exact polynomial response on the same root, original vertices and rods.

The response is supplied explicitly. All 220 balance equations and all 44
root-coordinate recovery equations are checked as polynomial identities.
The four symmetry blocks used by its optional discovery program have no
role in soundness and impose no restriction on a competing realization. -/
namespace DiskCovering.N14.Lower.Candidate.Response
open Root (chartVariable)
open Geometry.Basic (vsmul)
open Energy.Graph (divergence scalarDivergence weightedForce)
open scoped BigOperators
open Root.PolynomialSemantics

abbrev Vertex := Fin 32
abbrev Anchor := Fin 10
abbrev Edge := Fin 44

def edges (e : Edge) : Vertex × Vertex := DiskCovering.N14.Lower.Candidate.ResponseData.edges[e.val]!
def anchorIndex (i : Anchor) : Vertex := ⟨i.val, by omega⟩
def freeIndex (i : Fin 22) : Vertex := ⟨10+i.val, by omega⟩
def anchorSet : Finset Vertex := Finset.univ.filter (fun v => v.val < 10)

theorem edges_binding (e : Edge) :
    ((edges e).1.val,(edges e).2.val) = Root.Input.activeEdges[e.val]?.getD (0,0) := by
  have h : ∀ e : Edge,
      ((edges e).1.val,(edges e).2.val) = Root.Input.activeEdges[e.val]?.getD (0,0) := by
    decide +kernel
  exact h e

theorem edge_mem (e : Edge) :
    ((edges e).1.val,(edges e).2.val) ∈ Root.Input.activeEdges := by
  have h : ∀ e : Edge,
      ((edges e).1.val,(edges e).2.val) ∈ Root.Input.activeEdges := by decide +kernel
  exact h e

def expr (v : Vertex) (j : Anchor) : Expr :=
  if v.val < 10 then .const (if v.val=j.val then 1 else 0)
  else .atom (DiskCovering.N14.Lower.Candidate.ResponseData.coefficients[(v.val-10)*10+j.val]!)

noncomputable def matrix (v : Vertex) (j : Anchor) : ℝ :=
  (expr v j).eval chartVariable

noncomputable def weight (e : Edge) : ℝ := Root.Realization.weight e.val

def sumExpr {n : ℕ} (f : Fin n → Expr) : Expr :=
  (List.ofFn f).foldr (fun a b => a+b) 0

theorem eval_foldr (expressions : List Expr) (x : ℝ) :
    (expressions.foldr (fun a b => a+b) 0).eval x =
      (expressions.map (Expr.eval x)).sum := by
  induction expressions with
  | nil => simp [Expr.eval]
  | cons a es ih => simpa only [List.foldr_cons, List.map_cons,
      List.sum_cons, Expr.eval] using congrArg (fun y => a.eval x+y) ih

theorem eval_sum {n : ℕ} (f : Fin n → Expr) (x : ℝ) :
    (sumExpr f).eval x = ∑ i, (f i).eval x := by
  rw [sumExpr, eval_foldr, List.map_ofFn]
  simp only [List.sum_ofFn, Function.comp_apply]

def balance (i : Fin 22) (j : Anchor) : Expr := sumExpr fun e : Edge =>
  let p := edges e
  let term := Root.Program.weight e.val*(expr p.1 j-expr p.2 j)
  (if p.1=freeIndex i then term else 0) -
    (if p.2=freeIndex i then term else 0)

def balances : List Expr :=
  (List.finRange 22).flatMap fun i => (List.finRange 10).map (balance i)

def coordinate (i : Fin 22) (second : Bool) : Expr :=
  sumExpr (fun j : Anchor => expr (freeIndex i) j *
    (if second then (Root.Program.point j.val).2 else (Root.Program.point j.val).1)) -
  (if second then (Root.Program.point (10+i.val)).2
    else (Root.Program.point (10+i.val)).1)

def coordinates : List Expr :=
  (List.finRange 22).flatMap fun i => [coordinate i false, coordinate i true]

def check : Bool :=
  decide (DiskCovering.N14.Lower.Candidate.ResponseData.coefficients.size=220 ∧ DiskCovering.N14.Lower.Candidate.ResponseData.edges.size=44) &&
  checkIdentities Root.Input.chartPolynomial balances DiskCovering.N14.Lower.Candidate.ResponseData.balanceQuotients &&
  checkIdentities Root.Input.chartPolynomial coordinates DiskCovering.N14.Lower.Candidate.ResponseData.coordinateQuotients

theorem actual_check : check = true := by native_decide

theorem balance_zero (i : Fin 22) (j : Anchor) :
    (balance i j).eval chartVariable = 0 := by
  have hc : checkIdentities Root.Input.chartPolynomial balances
      DiskCovering.N14.Lower.Candidate.ResponseData.balanceQuotients = true := by
    have h := actual_check
    simp only [check, Bool.and_eq_true] at h
    exact h.1.2
  apply checkIdentities_sound Root.chartPolynomial_zero balances
    DiskCovering.N14.Lower.Candidate.ResponseData.balanceQuotients hc (balance i j)
  apply List.mem_flatMap.mpr
  refine ⟨i, by simp, ?_⟩
  exact List.mem_map.mpr ⟨j, by simp, rfl⟩

theorem coordinate_zero (i : Fin 22) (second : Bool) :
    (coordinate i second).eval chartVariable = 0 := by
  have hc : checkIdentities Root.Input.chartPolynomial coordinates
      DiskCovering.N14.Lower.Candidate.ResponseData.coordinateQuotients = true := by
    have h := actual_check
    simp only [check, Bool.and_eq_true] at h
    exact h.2
  apply checkIdentities_sound Root.chartPolynomial_zero coordinates
    DiskCovering.N14.Lower.Candidate.ResponseData.coordinateQuotients hc (coordinate i second)
  apply List.mem_flatMap.mpr
  refine ⟨i, by simp, ?_⟩
  cases second <;> simp

theorem balance_semantics (i : Fin 22) (j : Anchor) :
    scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
      (Energy.Graph.LinearResponse.columnForce edges weight matrix j) (freeIndex i) = 0 := by
  have h := balance_zero i j
  rw [balance, eval_sum] at h
  simpa only [scalarDivergence, Energy.Graph.LinearResponse.columnForce,
    ← Finset.sum_sub_distrib, weight, Root.Realization.weight, matrix,
    Expr.eval_sub, Expr.eval_mul, apply_ite (Expr.eval chartVariable), Expr.eval,
    Rat.cast_natCast, Nat.cast_zero, Rat.cast_zero, Int.cast_zero] using h

noncomputable def harmonic (q : Anchor → Point) : Vertex → Point :=
  Energy.Graph.LinearResponse.realization matrix q

theorem harmonic_free (q : Anchor → Point) (v : Vertex) (hv : v ∉ anchorSet) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges weight (harmonic q)) v = (0,0) := by
  have hval : 10 ≤ v.val := by simpa [anchorSet] using hv
  let i : Fin 22 := ⟨v.val-10, by omega⟩
  have he : freeIndex i=v := by apply Fin.ext; dsimp [freeIndex,i]; omega
  rw [← he]
  exact Energy.Graph.LinearResponse.harmonic edges weight matrix q (freeIndex i) (balance_semantics i)

theorem harmonic_anchor (q : Anchor → Point) (i : Anchor) :
    harmonic q (anchorIndex i) = q i := by
  apply Energy.Graph.LinearResponse.anchor
  intro j
  simp only [matrix, expr, anchorIndex, Fin.val_mk]
  by_cases hij : i = j
  · subst j
    norm_num [Expr.eval]
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [Expr.eval, Ne.symm hij, hv]

theorem coefficient_reconstruction (i : Fin 22) :
    Energy.Graph.LinearResponse.realization matrix
      (fun j : Anchor => Root.Realization.coefficientPoint j.val) (freeIndex i) =
        Root.Realization.coefficientPoint (10+i.val) := by
  apply Prod.ext
  · have h := coordinate_zero i false
    change (sumExpr (fun j : Anchor => expr (freeIndex i) j *
      (Root.Program.point j.val).1)).eval chartVariable -
      (Root.Program.point (10+i.val)).1.eval chartVariable = 0 at h
    rw [eval_sum] at h
    exact sub_eq_zero.mp h
  · have h := coordinate_zero i true
    change (sumExpr (fun j : Anchor => expr (freeIndex i) j *
      (Root.Program.point j.val).2)).eval chartVariable -
      (Root.Program.point (10+i.val)).2.eval chartVariable = 0 at h
    rw [eval_sum] at h
    exact sub_eq_zero.mp h

/-- The explicit response reproduces the original root configuration, before
or after a common scale and planar rotation. The displayed version uses the
public physical root points. -/
theorem root_reconstruction (v : Vertex) :
    harmonic (fun j : Anchor => Root.Realization.actualPoint j.val) v =
      Root.Realization.actualPoint v.val := by
  by_cases hv : v.val < 10
  · let j : Anchor := ⟨v.val,hv⟩
    have he : anchorIndex j=v := by apply Fin.ext; rfl
    rw [← he, harmonic_anchor]
    rfl
  · let i : Fin 22 := ⟨v.val-10, by omega⟩
    have he : freeIndex i=v := by apply Fin.ext; dsimp [freeIndex,i]; omega
    rw [← he]
    have h := coefficient_reconstruction i
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    dsimp only [Energy.Graph.LinearResponse.realization] at hx hy
    apply Prod.ext
    · dsimp [harmonic, Energy.Graph.LinearResponse.realization, Root.Realization.actualPoint,
        Root.Realization.framePoint, vsmul]
      calc
        _ = (DiskCovering.N14.Root.radius*Real.sqrt chartVariable)*
            (∑ j, matrix (freeIndex i) j*(Root.Realization.coefficientPoint j.val).1) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = _ := by rw [hx]; dsimp only [freeIndex, Fin.val_mk]; ring
    · dsimp [harmonic, Energy.Graph.LinearResponse.realization, Root.Realization.actualPoint,
        Root.Realization.framePoint, vsmul]
      calc
        _ = DiskCovering.N14.Root.radius*(∑ j, matrix (freeIndex i) j*(Root.Realization.coefficientPoint j.val).2) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = _ := by rw [hy]; rfl

end DiskCovering.N14.Lower.Candidate.Response
