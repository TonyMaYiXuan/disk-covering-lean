module

public import DiskCovering.N21.Lower.Candidate.StationarityAlgebra
public import DiskCovering.N21.Lower.Candidate.StationarityRoles

@[expose] public section

/-! Same-root stationarity in the full 47-node realization.  The candidate
reflection is used only to transport its own reduced KKT equations back to
its twenty supported physical centers; no restriction is placed on a
competitor.  All local determinant remainders are removed by exact contacts. -/

namespace DiskCovering.N21.Lower.Candidate.Stationarity
open Energy.Graph (divergence weightedForce)
open Geometry.Basic (circumcenter sqNorm vsmul vsub)
open scoped BigOperators
open Root DiskCovering.N21.Lower.Candidate.StationarityAlgebra

def escale (t : Expr 36) (p : EPoint) : EPoint := (t * p.1, t * p.2)
noncomputable def pointEval (p : EPoint) : Point := (p.1.eval exactRoot, p.2.eval exactRoot)

def orbitSize (f : Fin 14) : ℚ := if f = 10 ∨ f = 11 then 1 else 2
def triangleFactorExpr (f : Fin 14) : Expr 36 :=
  Expr.const (1 / orbitSize f) * radiusExpr * DiskCovering.N21.Lower.Candidate.Stress.multiplier (Root.Upper.faceConstraint f)

def triangleGradientExpr (f : Fin 14) : Fin 3 → EPoint :=
  let a := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 0)
  let b := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 1)
  let c := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 2)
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
  let a := centerExpr (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0)
  let b := centerExpr (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)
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
  if j = 0 then escale (radiusExpr * DiskCovering.N21.Lower.Candidate.Stress.multiplier 0)
    (pointSub (centerExpr (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j s)) (1, 0))
  else escale (Expr.const (1/2) * radiusExpr * DiskCovering.N21.Lower.Candidate.Stress.multiplier (Root.Upper.pairConstraint j))
    (boundaryGradientExpr j s)

def rodExpr (k : Fin 68) : EPoint :=
  let c := DiskCovering.N21.Lower.Candidate.Data.supportedCenter (DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k)
  let e := DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k
  if h : e.val < 13 then
    let j : Fin 13 := ⟨e.val, h⟩
    boundaryRodExpr j (if c = DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0 then 0 else 1)
  else
    let f : Fin 14 := ⟨e.val - 13, by omega⟩
    triangleRodExpr f (if c = DiskCovering.N21.Lower.Candidate.Data.activeFace f 0 then 0 else
      if c = DiskCovering.N21.Lower.Candidate.Data.activeFace f 1 then 1 else 2)

theorem triangleGradientExpr_value (f : Fin 14) (j : Fin 3) :
    pointEval (triangleGradientExpr f j) =
      triangleGradient (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 0)) (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 1))
        (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 2)) radius j := by
  fin_cases j <;> apply Prod.ext <;>
    dsimp [triangleGradientExpr, pointEval, Expr.eval, Expr.sq, radiusExpr,
      Root.dot, Root.cross, pointSub, triangleGradient, triangleD, vsub, sqNorm,
      Geometry.Basic.cross, centers, Root.centers, Root.centersAt, radius, Root.radius] <;> norm_num <;> ring

theorem boundaryGradientExpr_value (j : Fin 13) (s : Fin 2) :
    pointEval (boundaryGradientExpr j s) =
      boundaryGradient (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0)) (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)) radius s := by
  fin_cases s <;> apply Prod.ext <;>
    dsimp [boundaryGradientExpr, pointEval, Expr.eval, Expr.sq, radiusExpr,
      Root.dot, Root.cross, boundaryGradient, Root.Upper.boundaryNumerator, sqNorm,
      Geometry.Basic.cross, centers, Root.centers, Root.centersAt, radius, Root.radius] <;> norm_num <;> ring

theorem triangleWeight_value (f : Fin 14) (s : Fin 3) :
    (DiskCovering.N21.Lower.Candidate.Stress.triangleWeightExpr f s).eval exactRoot =
      4 * (triangleFactorExpr f).eval exactRoot *
        triangleB (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 0)) (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 1))
          (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 2)) s := by
  fin_cases s <;>
    dsimp [DiskCovering.N21.Lower.Candidate.Stress.triangleWeightExpr, DiskCovering.N21.Lower.Candidate.Stress.triangleNumerator, triangleFactorExpr,
      orbitSize, Expr.eval, Expr.sq, radiusExpr, Root.dot, Root.cross, pointSub,
      triangleB, triangleM, triangleD, vsub, sqNorm, Geometry.Basic.cross, centers, Root.centers, Root.centersAt]
  all_goals push_cast; ring

theorem boundaryWeight_value (j : Fin 13) (s : Fin 2) (hj : j ≠ 0) :
    (DiskCovering.N21.Lower.Candidate.Stress.boundaryWeightExpr j s).eval exactRoot =
      (radiusExpr * DiskCovering.N21.Lower.Candidate.Stress.multiplier (Root.Upper.pairConstraint j)).eval exactRoot *
        boundaryB (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0)) (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)) radius s := by
  simp only [DiskCovering.N21.Lower.Candidate.Stress.boundaryWeightExpr, ite_eq_right hj]
  fin_cases s <;>
    dsimp [Expr.eval, Expr.sq, radiusExpr,
      Root.dot, Root.cross, boundaryB, Root.Upper.boundaryNumerator, sqNorm,
      Geometry.Basic.cross, centers, Root.centers, Root.centersAt, radius, Root.radius]
  all_goals norm_num
  all_goals ring_nf
  all_goals simp

theorem triangle_rod_force (f : Fin 14) (s : Fin 3) :
    vsmul ((DiskCovering.N21.Lower.Candidate.Stress.triangleWeightExpr f s).eval exactRoot)
      (vsub (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f s)) (Root.Upper.witness f)) = pointEval (triangleRodExpr f s) := by
  have hd := Root.Upper.face_determinant_nonzero f
  have he := Root.Upper.root_triangle_polynomial f
  rw [← DiskCovering.N21.Lower.Candidate.Stress.root_label_binding.1] at hd he
  have h := triangle_force_identity
    (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 0)) (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 1))
    (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 2)) radius s hd he
  have hsite : ![centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 0), centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 1),
      centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 2)] s = centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f s) := by fin_cases s <;> rfl
  rw [hsite] at h
  have hs := congrArg (vsmul (4 * (triangleFactorExpr f).eval exactRoot)) h
  rw [triangleWeight_value]
  have hw : Root.Upper.witness f = circumcenter (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 0))
      (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 1)) (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f 2)) := by
    rw [DiskCovering.N21.Lower.Candidate.Stress.root_label_binding.1]; rfl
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
    vsmul ((DiskCovering.N21.Lower.Candidate.Stress.boundaryWeightExpr j s).eval exactRoot)
      (vsub (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j s)) (Root.Upper.anchor j)) = pointEval (boundaryRodExpr j s) := by
  by_cases hj : j = 0
  · subst j
    fin_cases s <;>
      simp [DiskCovering.N21.Lower.Candidate.Stress.boundaryWeightExpr, boundaryRodExpr, Root.Upper.anchor, pointEval,
        escale, pointSub, centers, Root.centers, Root.centersAt, Expr.eval, vsmul, vsub]
  · have hd := Root.Upper.pair_determinant_nonzero j hj
    have he := Root.Upper.root_boundary_polynomial j hj
    rw [← DiskCovering.N21.Lower.Candidate.Stress.root_label_binding.2] at hd he
    have h := boundary_force_identity (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0))
      (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)) radius s hd he
    have hsite : ![centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0), centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)] s =
        centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j s) := by fin_cases s <;> rfl
    rw [hsite] at h
    have hs := congrArg (vsmul ((radiusExpr * DiskCovering.N21.Lower.Candidate.Stress.multiplier (Root.Upper.pairConstraint j)).eval exactRoot)) h
    rw [boundaryWeight_value j s hj]
    have ha : Root.Upper.anchor j = Root.Upper.boundaryPointOf (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0))
        (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)) radius := by
      rw [DiskCovering.N21.Lower.Candidate.Stress.root_label_binding.2]
      simp [Root.Upper.anchor, hj, Root.Upper.boundaryPoint]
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
  divergence (fun e => (DiskCovering.N21.Lower.Candidate.Data.rod e).1) (fun e => (DiskCovering.N21.Lower.Candidate.Data.rod e).2)
    (weightedForce DiskCovering.N21.Lower.Candidate.Data.rod DiskCovering.N21.Lower.Candidate.Stress.weight DiskCovering.N21.Lower.Candidate.Stress.rootRealization) v

theorem rod_force_polynomial (k : Fin 68) :
    weightedForce DiskCovering.N21.Lower.Candidate.Data.rod DiskCovering.N21.Lower.Candidate.Stress.weight DiskCovering.N21.Lower.Candidate.Stress.rootRealization k = pointEval (rodExpr k) := by
  have hb := boundary_rod_force
  have ht := triangle_rod_force
  fin_cases k <;>
    norm_num [weightedForce, DiskCovering.N21.Lower.Candidate.Stress.weight, DiskCovering.N21.Lower.Candidate.Stress.weightExpr, DiskCovering.N21.Lower.Candidate.Stress.rootRealization,
      DiskCovering.N21.Lower.Candidate.Bridge.realization, DiskCovering.N21.Lower.Candidate.Data.rod, DiskCovering.N21.Lower.Candidate.Data.centerNode, DiskCovering.N21.Lower.Candidate.Data.endpointNode, DiskCovering.N21.Lower.Candidate.Data.anchorNode,
      DiskCovering.N21.Lower.Candidate.Data.witnessNode, DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex, DiskCovering.N21.Lower.Candidate.Data.rodEndpoint, DiskCovering.N21.Lower.Candidate.Data.supportedCenter,
      DiskCovering.N21.Lower.Candidate.Data.activeFace, DiskCovering.N21.Lower.Candidate.Data.boundaryPair, rodExpr] <;>
    first | exact hb _ _ | exact ht _ _

/-- The reflection lift of each reduced KKT coordinate.  Singleton axis
centers have multiplicity one; all other physical centers have multiplicity
two.  Reflected y-components carry the actual negative sign. -/
def centerStationarityExprImpl : Fin 20 → EPoint := (fun k => match k.val with
  | 0 => (Expr.const (1/2) * radiusExpr * stationarity 0, Expr.const (1/2) * radiusExpr * stationarity 1)
  | 1 => (Expr.const (1/2) * radiusExpr * stationarity 2, Expr.const (1/2) * radiusExpr * stationarity 3)
  | 2 => (Expr.const (1/2) * radiusExpr * stationarity 4, Expr.const (1/2) * radiusExpr * stationarity 5)
  | 3 => (Expr.const (1/2) * radiusExpr * stationarity 6, Expr.const (1/2) * radiusExpr * stationarity 7)
  | 4 => (Expr.const (1/2) * radiusExpr * stationarity 8, Expr.const (1/2) * radiusExpr * stationarity 9)
  | 5 => (Expr.const (1/2) * radiusExpr * stationarity 10, Expr.const (1/2) * radiusExpr * stationarity 11)
  | 6 => (radiusExpr * stationarity 12, 0)
  | 7 => (Expr.const (1/2) * radiusExpr * stationarity 6, -(Expr.const (1/2) * radiusExpr * stationarity 7))
  | 8 => (Expr.const (1/2) * radiusExpr * stationarity 4, -(Expr.const (1/2) * radiusExpr * stationarity 5))
  | 9 => (Expr.const (1/2) * radiusExpr * stationarity 2, -(Expr.const (1/2) * radiusExpr * stationarity 3))
  | 10 => (Expr.const (1/2) * radiusExpr * stationarity 0, -(Expr.const (1/2) * radiusExpr * stationarity 1))
  | 11 => (Expr.const (1/2) * radiusExpr * stationarity 13, Expr.const (1/2) * radiusExpr * stationarity 14)
  | 12 => (Expr.const (1/2) * radiusExpr * stationarity 17, -(Expr.const (1/2) * radiusExpr * stationarity 18))
  | 13 => (Expr.const (1/2) * radiusExpr * stationarity 15, -(Expr.const (1/2) * radiusExpr * stationarity 16))
  | 14 => (Expr.const (1/2) * radiusExpr * stationarity 15, Expr.const (1/2) * radiusExpr * stationarity 16)
  | 15 => (Expr.const (1/2) * radiusExpr * stationarity 17, Expr.const (1/2) * radiusExpr * stationarity 18)
  | 16 => (radiusExpr * stationarity 19, 0)
  | 17 => (Expr.const (1/2) * radiusExpr * stationarity 13, -(Expr.const (1/2) * radiusExpr * stationarity 14))
  | 18 => (Expr.const (1/2) * radiusExpr * stationarity 8, -(Expr.const (1/2) * radiusExpr * stationarity 9))
  | _ => (Expr.const (1/2) * radiusExpr * stationarity 10, -(Expr.const (1/2) * radiusExpr * stationarity 11)))
@[simp] theorem centerStationarityExprImpl_0 : centerStationarityExprImpl 0 = (Expr.const (1/2) * radiusExpr * stationarity 0, Expr.const (1/2) * radiusExpr * stationarity 1) := rfl
@[simp] theorem centerStationarityExprImpl_1 : centerStationarityExprImpl 1 = (Expr.const (1/2) * radiusExpr * stationarity 2, Expr.const (1/2) * radiusExpr * stationarity 3) := rfl
@[simp] theorem centerStationarityExprImpl_2 : centerStationarityExprImpl 2 = (Expr.const (1/2) * radiusExpr * stationarity 4, Expr.const (1/2) * radiusExpr * stationarity 5) := rfl
@[simp] theorem centerStationarityExprImpl_3 : centerStationarityExprImpl 3 = (Expr.const (1/2) * radiusExpr * stationarity 6, Expr.const (1/2) * radiusExpr * stationarity 7) := rfl
@[simp] theorem centerStationarityExprImpl_4 : centerStationarityExprImpl 4 = (Expr.const (1/2) * radiusExpr * stationarity 8, Expr.const (1/2) * radiusExpr * stationarity 9) := rfl
@[simp] theorem centerStationarityExprImpl_5 : centerStationarityExprImpl 5 = (Expr.const (1/2) * radiusExpr * stationarity 10, Expr.const (1/2) * radiusExpr * stationarity 11) := rfl
@[simp] theorem centerStationarityExprImpl_6 : centerStationarityExprImpl 6 = (radiusExpr * stationarity 12, 0) := rfl
@[simp] theorem centerStationarityExprImpl_7 : centerStationarityExprImpl 7 = (Expr.const (1/2) * radiusExpr * stationarity 6, -(Expr.const (1/2) * radiusExpr * stationarity 7)) := rfl
@[simp] theorem centerStationarityExprImpl_8 : centerStationarityExprImpl 8 = (Expr.const (1/2) * radiusExpr * stationarity 4, -(Expr.const (1/2) * radiusExpr * stationarity 5)) := rfl
@[simp] theorem centerStationarityExprImpl_9 : centerStationarityExprImpl 9 = (Expr.const (1/2) * radiusExpr * stationarity 2, -(Expr.const (1/2) * radiusExpr * stationarity 3)) := rfl
@[simp] theorem centerStationarityExprImpl_10 : centerStationarityExprImpl 10 = (Expr.const (1/2) * radiusExpr * stationarity 0, -(Expr.const (1/2) * radiusExpr * stationarity 1)) := rfl
@[simp] theorem centerStationarityExprImpl_11 : centerStationarityExprImpl 11 = (Expr.const (1/2) * radiusExpr * stationarity 13, Expr.const (1/2) * radiusExpr * stationarity 14) := rfl
@[simp] theorem centerStationarityExprImpl_12 : centerStationarityExprImpl 12 = (Expr.const (1/2) * radiusExpr * stationarity 17, -(Expr.const (1/2) * radiusExpr * stationarity 18)) := rfl
@[simp] theorem centerStationarityExprImpl_13 : centerStationarityExprImpl 13 = (Expr.const (1/2) * radiusExpr * stationarity 15, -(Expr.const (1/2) * radiusExpr * stationarity 16)) := rfl
@[simp] theorem centerStationarityExprImpl_14 : centerStationarityExprImpl 14 = (Expr.const (1/2) * radiusExpr * stationarity 15, Expr.const (1/2) * radiusExpr * stationarity 16) := rfl
@[simp] theorem centerStationarityExprImpl_15 : centerStationarityExprImpl 15 = (Expr.const (1/2) * radiusExpr * stationarity 17, Expr.const (1/2) * radiusExpr * stationarity 18) := rfl
@[simp] theorem centerStationarityExprImpl_16 : centerStationarityExprImpl 16 = (radiusExpr * stationarity 19, 0) := rfl
@[simp] theorem centerStationarityExprImpl_17 : centerStationarityExprImpl 17 = (Expr.const (1/2) * radiusExpr * stationarity 13, -(Expr.const (1/2) * radiusExpr * stationarity 14)) := rfl
@[simp] theorem centerStationarityExprImpl_18 : centerStationarityExprImpl 18 = (Expr.const (1/2) * radiusExpr * stationarity 8, -(Expr.const (1/2) * radiusExpr * stationarity 9)) := rfl
@[simp] theorem centerStationarityExprImpl_19 : centerStationarityExprImpl 19 = (Expr.const (1/2) * radiusExpr * stationarity 10, -(Expr.const (1/2) * radiusExpr * stationarity 11)) := rfl
def centerStationarityExpr : Fin 20 → EPoint := centerStationarityExprImpl


end DiskCovering.N21.Lower.Candidate.Stationarity
