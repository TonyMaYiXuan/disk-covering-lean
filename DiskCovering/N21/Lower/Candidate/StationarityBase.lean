module

public import DiskCovering.N21.Lower.Candidate.StationarityAlgebra
public import DiskCovering.N21.Lower.Candidate.StationarityRoles

@[expose] public section

/-! Same-root stationarity in the full 47-node realization.  The candidate
reflection is used only to transport its own reduced KKT equations back to
its twenty supported physical centers; no restriction is placed on a
competitor.  All local determinant remainders are removed by exact contacts. -/

namespace DiskCovering.N21.Candidate.Stationarity
open scoped BigOperators
open Root StationarityAlgebra

def escale (t : Expr 36) (p : EPoint) : EPoint := (t * p.1, t * p.2)
noncomputable def pointEval (p : EPoint) : Point := (p.1.eval exactRoot, p.2.eval exactRoot)

def orbitSize (f : Fin 14) : ℚ := if f = 10 ∨ f = 11 then 1 else 2
def triangleFactorExpr (f : Fin 14) : Expr 36 :=
  Expr.const (1 / orbitSize f) * radiusExpr * Stress.multiplier (Upper.faceConstraint f)

def triangleGradientExpr (f : Fin 14) : Fin 3 → EPoint :=
  let a := centerExpr (Data.activeFace f 0)
  let b := centerExpr (Data.activeFace f 1)
  let c := centerExpr (Data.activeFace f 2)
  let u := pointSub b a
  let v := pointSub c a
  let w := pointSub c b
  let A := Root.dot u u
  let B := Root.dot v v
  let C := Root.dot w w
  let d := Root.cross u v
  let rr := Expr.sq radiusExpr
  ![(-2*u.1*B*C - 2*v.1*A*C - 8*rr*d*(b.2-c.2),
       -2*u.2*B*C - 2*v.2*A*C - 8*rr*d*(c.1-b.1)),
    (2*u.1*B*C - 2*w.1*A*B - 8*rr*d*(c.2-a.2),
       2*u.2*B*C - 2*w.2*A*B - 8*rr*d*(a.1-c.1)),
    (2*v.1*A*C + 2*w.1*A*B - 8*rr*d*(a.2-b.2),
       2*v.2*A*C + 2*w.2*A*B - 8*rr*d*(b.1-a.1))]

def boundaryGradientExpr (j : Fin 13) : Fin 2 → EPoint :=
  let a := centerExpr (Data.boundaryPair j 0)
  let b := centerExpr (Data.boundaryPair j 1)
  let A := Expr.const (1/2) * (1 + Root.dot a a - Expr.sq radiusExpr)
  let B := Expr.const (1/2) * (1 + Root.dot b b - Expr.sq radiusExpr)
  let m := (A*b.2-B*a.2, a.1*B-b.1*A)
  let d := Root.cross a b
  ![(2*m.1*(a.1*b.2)+2*m.2*(B-b.1*a.1)-2*d*b.2,
       2*m.1*(a.2*b.2-B)-2*m.2*b.1*a.2+2*d*b.1),
    (-2*m.1*b.1*a.2+2*m.2*(a.1*b.1-A)+2*d*a.2,
       2*m.1*(A-b.2*a.2)+2*m.2*a.1*b.2-2*d*a.1)]

def triangleRodExpr (f : Fin 14) (j : Fin 3) : EPoint :=
  escale (triangleFactorExpr f) (triangleGradientExpr f j)

def boundaryRodExpr (j : Fin 13) (s : Fin 2) : EPoint :=
  if j = 0 then escale (radiusExpr * Stress.multiplier 0)
    (pointSub (centerExpr (Data.boundaryPair j s)) (1, 0))
  else escale (Expr.const (1/2) * radiusExpr * Stress.multiplier (Upper.pairConstraint j))
    (boundaryGradientExpr j s)

def rodExpr (k : Fin 68) : EPoint :=
  let c := Data.supportedCenter (Data.rodCenterIndex k)
  let e := Data.rodEndpoint k
  if h : e.val < 13 then
    let j : Fin 13 := ⟨e.val, h⟩
    boundaryRodExpr j (if c = Data.boundaryPair j 0 then 0 else 1)
  else
    let f : Fin 14 := ⟨e.val - 13, by omega⟩
    triangleRodExpr f (if c = Data.activeFace f 0 then 0 else
      if c = Data.activeFace f 1 then 1 else 2)

theorem triangleGradientExpr_value (f : Fin 14) (j : Fin 3) :
    pointEval (triangleGradientExpr f j) =
      triangleGradient (centers (Data.activeFace f 0)) (centers (Data.activeFace f 1))
        (centers (Data.activeFace f 2)) radius j := by
  fin_cases j <;> apply Prod.ext <;>
    dsimp [triangleGradientExpr, pointEval, Expr.eval, Expr.sq, radiusExpr,
      Root.dot, Root.cross, pointSub, triangleGradient, triangleD, vsub, sqNorm,
      DiskCovering.cross, centers, Root.centersAt, radius, Root.radius] <;> norm_num <;> ring

theorem boundaryGradientExpr_value (j : Fin 13) (s : Fin 2) :
    pointEval (boundaryGradientExpr j s) =
      boundaryGradient (centers (Data.boundaryPair j 0)) (centers (Data.boundaryPair j 1)) radius s := by
  fin_cases s <;> apply Prod.ext <;>
    dsimp [boundaryGradientExpr, pointEval, Expr.eval, Expr.sq, radiusExpr,
      Root.dot, Root.cross, boundaryGradient, Upper.boundaryNumerator, sqNorm,
      DiskCovering.cross, centers, Root.centersAt, radius, Root.radius] <;> norm_num <;> ring

theorem triangleWeight_value (f : Fin 14) (s : Fin 3) :
    (Stress.triangleWeightExpr f s).eval exactRoot =
      4 * (triangleFactorExpr f).eval exactRoot *
        triangleB (centers (Data.activeFace f 0)) (centers (Data.activeFace f 1))
          (centers (Data.activeFace f 2)) s := by
  fin_cases s <;>
    dsimp [Stress.triangleWeightExpr, Stress.triangleNumerator, triangleFactorExpr,
      orbitSize, Expr.eval, Expr.sq, radiusExpr, Root.dot, Root.cross, pointSub,
      triangleB, triangleM, triangleD, vsub, sqNorm, DiskCovering.cross, centers, Root.centersAt]
  all_goals push_cast; ring

theorem boundaryWeight_value (j : Fin 13) (s : Fin 2) (hj : j ≠ 0) :
    (Stress.boundaryWeightExpr j s).eval exactRoot =
      (radiusExpr * Stress.multiplier (Upper.pairConstraint j)).eval exactRoot *
        boundaryB (centers (Data.boundaryPair j 0)) (centers (Data.boundaryPair j 1)) radius s := by
  simp only [Stress.boundaryWeightExpr, ite_eq_right hj]
  fin_cases s <;>
    dsimp [Expr.eval, Expr.sq, radiusExpr,
      Root.dot, Root.cross, boundaryB, Upper.boundaryNumerator, sqNorm,
      DiskCovering.cross, centers, Root.centersAt, radius, Root.radius]
  all_goals norm_num
  all_goals ring_nf
  all_goals simp

theorem triangle_rod_force (f : Fin 14) (s : Fin 3) :
    vsmul ((Stress.triangleWeightExpr f s).eval exactRoot)
      (vsub (centers (Data.activeFace f s)) (Upper.witness f)) = pointEval (triangleRodExpr f s) := by
  have hd := Upper.face_determinant_nonzero f
  have he := Upper.root_triangle_polynomial f
  rw [← Stress.root_label_binding.1] at hd he
  have h := triangle_force_identity
    (centers (Data.activeFace f 0)) (centers (Data.activeFace f 1))
    (centers (Data.activeFace f 2)) radius s hd he
  have hsite : ![centers (Data.activeFace f 0), centers (Data.activeFace f 1),
      centers (Data.activeFace f 2)] s = centers (Data.activeFace f s) := by fin_cases s <;> rfl
  rw [hsite] at h
  have hs := congrArg (vsmul (4 * (triangleFactorExpr f).eval exactRoot)) h
  rw [triangleWeight_value]
  have hw : Upper.witness f = circumcenter (centers (Data.activeFace f 0))
      (centers (Data.activeFace f 1)) (centers (Data.activeFace f 2)) := by
    rw [Stress.root_label_binding.1]; rfl
  rw [hw]
  have hg := triangleGradientExpr_value f s
  apply Prod.ext
  · have hx := congrArg Prod.fst hs
    have hgx := congrArg Prod.fst hg
    dsimp [vsmul, vsub, triangleRodExpr, pointEval, escale, Expr.eval] at hx hgx ⊢
    rw [hgx]
    nlinarith only [hx]
  · have hy := congrArg Prod.snd hs
    have hgy := congrArg Prod.snd hg
    dsimp [vsmul, vsub, triangleRodExpr, pointEval, escale, Expr.eval] at hy hgy ⊢
    rw [hgy]
    nlinarith only [hy]

theorem boundary_rod_force (j : Fin 13) (s : Fin 2) :
    vsmul ((Stress.boundaryWeightExpr j s).eval exactRoot)
      (vsub (centers (Data.boundaryPair j s)) (Upper.anchor j)) = pointEval (boundaryRodExpr j s) := by
  by_cases hj : j = 0
  · subst j
    fin_cases s <;>
      simp [Stress.boundaryWeightExpr, boundaryRodExpr, Upper.anchor, pointEval,
        escale, pointSub, centers, Root.centersAt, Expr.eval, vsmul, vsub]
  · have hd := Upper.pair_determinant_nonzero j hj
    have he := Upper.root_boundary_polynomial j hj
    rw [← Stress.root_label_binding.2] at hd he
    have h := boundary_force_identity (centers (Data.boundaryPair j 0))
      (centers (Data.boundaryPair j 1)) radius s hd he
    have hsite : ![centers (Data.boundaryPair j 0), centers (Data.boundaryPair j 1)] s =
        centers (Data.boundaryPair j s) := by fin_cases s <;> rfl
    rw [hsite] at h
    have hs := congrArg (vsmul ((radiusExpr * Stress.multiplier (Upper.pairConstraint j)).eval exactRoot)) h
    rw [boundaryWeight_value j s hj]
    have ha : Upper.anchor j = Upper.boundaryPointOf (centers (Data.boundaryPair j 0))
        (centers (Data.boundaryPair j 1)) radius := by
      rw [Stress.root_label_binding.2]
      simp [Upper.anchor, hj, Upper.boundaryPoint]
    rw [ha]
    have hg := boundaryGradientExpr_value j s
    apply Prod.ext
    · have hx := congrArg Prod.fst hs
      have hgx := congrArg Prod.fst hg
      simp only [boundaryRodExpr, ite_eq_right hj] at ⊢
      dsimp [vsmul, vsub, pointEval, escale, Expr.eval] at hx hgx ⊢
      rw [hgx]
      linear_combination hx
    · have hy := congrArg Prod.snd hs
      have hgy := congrArg Prod.snd hg
      simp only [boundaryRodExpr, ite_eq_right hj] at ⊢
      dsimp [vsmul, vsub, pointEval, escale, Expr.eval] at hy hgy ⊢
      rw [hgy]
      linear_combination hy

noncomputable def net (v : Fin 47) : Point :=
  divergence (fun e => (Data.rod e).1) (fun e => (Data.rod e).2)
    (weightedForce Data.rod Stress.weight Stress.rootRealization) v

theorem rod_force_polynomial (k : Fin 68) :
    weightedForce Data.rod Stress.weight Stress.rootRealization k = pointEval (rodExpr k) := by
  have hb := boundary_rod_force
  have ht := triangle_rod_force
  fin_cases k <;>
    norm_num [weightedForce, Stress.weight, Stress.weightExpr, Stress.rootRealization,
      Bridge.realization, Data.rod, Data.centerNode, Data.endpointNode, Data.anchorNode,
      Data.witnessNode, Data.rodCenterIndex, Data.rodEndpoint, Data.supportedCenter,
      Data.activeFace, Data.boundaryPair, rodExpr] <;>
    first | exact hb _ _ | exact ht _ _

/-- The reflection lift of each reduced KKT coordinate.  Singleton axis
centers have multiplicity one; all other physical centers have multiplicity
two.  Reflected y-components carry the actual negative sign. -/
def centerStationarityExpr : Fin 20 → EPoint :=
  let H (x y : Fin 21) : EPoint :=
    (Expr.const (1/2) * radiusExpr * stationarity x,
      Expr.const (1/2) * radiusExpr * stationarity y)
  let R (x y : Fin 21) : EPoint :=
    (Expr.const (1/2) * radiusExpr * stationarity x,
      -(Expr.const (1/2) * radiusExpr * stationarity y))
  ![H 0 1, H 2 3, H 4 5, H 6 7, H 8 9, H 10 11,
    (radiusExpr * stationarity 12, 0), R 6 7, R 4 5, R 2 3, R 0 1,
    H 13 14, R 17 18, R 15 16, H 15 16, H 17 18,
    (radiusExpr * stationarity 19, 0), R 13 14, R 8 9, R 10 11]


end DiskCovering.N21.Candidate.Stationarity
