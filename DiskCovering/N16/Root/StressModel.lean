module

public import DiskCovering.N16.Lower.Candidate.Geometry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace DiskCovering.N16.Root.StressModel
open Geometry.Basic (cross sqNorm vsmul vsub)
open scoped BigOperators
noncomputable section

/-- Original shape parameters only inside this import adapter: (s,j,b,c,d,e,f,g,R). -/
abbrev Parameters := Fin 9 → ℝ
def parameters : Parameters :=
  ![s exactRoot.t,1+h exactRoot.t,b exactRoot.t exactRoot.R,c exactRoot.t exactRoot.R,
    (Q exactRoot.t exactRoot.R).1,(Q exactRoot.t exactRoot.R).2,
    f exactRoot.t exactRoot.R,g exactRoot.t exactRoot.R,exactRoot.R]

def centers (z : Parameters) : Fin 16 → Point :=
  fun i => (#v[
    (z 0,0),(-z 0,0),(0,z 1),(0,-z 1),
    (z 2,z 3),(-z 2,z 3),(-z 2,-z 3),(z 2,-z 3),
    (z 4,z 5),(-z 4,z 5),(-z 4,-z 5),(z 4,-z 5),
    (z 6,z 7),(-z 6,z 7),(-z 6,-z 7),(z 6,-z 7)] : Vector Point 16)[i]

def circum (a b c : Point) : Point :=
  let u := vsub b a
  let v := vsub c a
  let d := 2*cross u v
  (a.1+(sqNorm u*v.2-u.2*sqNorm v)/d,
   a.2+(u.1*sqNorm v-sqNorm u*v.1)/d)

def boundary (a b : Point) (R : ℝ) : Point :=
  let n := vsub b a
  let k := (sqNorm b-sqNorm a)/2
  let foot := vsmul (k/sqNorm n) n
  let height := Real.sqrt ((R^2-sqNorm foot)/sqNorm n)
  (foot.1+height*n.2,foot.2-height*n.1)

def constraint (z : Parameters) (i : Fin 22) : ℝ :=
  let C := fun j : ℕ => centers z ⟨j%16,Nat.mod_lt _ (by decide)⟩
  if hi : i.val < 10 then
    let f := Lower.Candidate.Input.movingTriples ⟨i.val,hi⟩
    sqDist (circum (C f.1) (C f.2.1) (C f.2.2)) (C f.1)-1
  else
    let e := Lower.Candidate.Input.movingPairs ⟨i.val-10,by omega⟩
    sqDist (boundary (C e.1) (C e.2) (z 8)) (C e.1)-1

def orbitSum (k : Fin 8) (z : Parameters) : ℝ :=
  ∑ i : Fin 22, if Lower.Candidate.Input.movingOrbits i = k then constraint z i else 0
def orbitPartial (i : Fin 9) (k : Fin 8) : ℝ :=
  deriv (fun x => orbitSum k (Function.update parameters i x)) (parameters i)
def stationarityMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i k => orbitPartial ⟨i.val+1,by omega⟩ k
def radiusCoordinate : Fin 8 → ℝ := fun i => if i.val = 7 then 1 else 0
def multipliers : Fin 8 → ℝ := Matrix.mulVec stationarityMatrix⁻¹ radiusCoordinate

theorem multipliers_spec (h : IsUnit stationarityMatrix.det) :
    Matrix.mulVec stationarityMatrix multipliers = radiusCoordinate := by
  unfold multipliers
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv stationarityMatrix h,
    Matrix.one_mulVec]

def boundaryAlpha (i : Fin 12) : ℝ :=
  let next : Fin 16 := ⟨(i.val+1)%12,by omega⟩
  let current : Fin 16 := ⟨i.val,by omega⟩
  cross (Lower.Candidate.starAnchor i) (Lower.Candidate.starCenter next) /
    cross (Lower.Candidate.starAnchor i) (vsub (Lower.Candidate.starCenter next) (Lower.Candidate.starCenter current))

def faceAlpha (i : Fin 10) (j : Fin 3) : ℝ :=
  let f := Lower.Candidate.Input.activeFaces i
  let a := Lower.Candidate.starCenter ⟨f.1%16,Nat.mod_lt _ (by decide)⟩
  let b := Lower.Candidate.starCenter ⟨f.2.1%16,Nat.mod_lt _ (by decide)⟩
  let c := Lower.Candidate.starCenter ⟨f.2.2%16,Nat.mod_lt _ (by decide)⟩
  let p := Lower.Candidate.starWitness i
  let den := cross (vsub b a) (vsub c a)
  let alpha := cross (vsub b p) (vsub c p)/den
  let beta := cross (vsub c p) (vsub a p)/den
  ![alpha,beta,1-alpha-beta] j

/-- Exact weights from the one existing root, never the dyadic proposal. -/
def weights (e : Lower.Candidate.Edge) : ℝ :=
  if ha : e.val < 12 then
    let i : Fin 12 := ⟨e.val,ha⟩
    2*radius*multipliers (Lower.Candidate.Input.boundaryOrbits i)*boundaryAlpha i
  else if hb : e.val < 24 then
    let i : Fin 12 := ⟨e.val-12,by omega⟩
    2*radius*multipliers (Lower.Candidate.Input.boundaryOrbits i)*(1-boundaryAlpha i)
  else
    let i : Fin 10 := ⟨(e.val-24)/3,by omega⟩
    let j : Fin 3 := ⟨(e.val-24)%3,Nat.mod_lt _ (by decide)⟩
    2*radius*multipliers (Lower.Candidate.Input.faceOrbits i)*faceAlpha i j

end
end DiskCovering.N16.Root.StressModel
