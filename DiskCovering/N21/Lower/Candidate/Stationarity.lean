module

public import DiskCovering.N21.Lower.Candidate.StationarityEndpoints
meta import DiskCovering.N21.Lower.Candidate.StationarityEndpoints
public import DiskCovering.N21.Lower.Candidate.CenterStationarityActual
meta import DiskCovering.N21.Lower.Candidate.CenterStationarityActual

@[expose] public section

namespace DiskCovering.N21.Candidate.Stationarity
open scoped BigOperators
open Root StationarityAlgebra

/-- A finite polynomial identity, before selecting a root.  It checks every
actual incident rod and the full x/y transport, including the singleton
triangle orbits.  No equilibrium is entered as certificate data. -/
theorem center_polynomial_identity (z : Vector) (i : Fin 20) :
    ((∑ k : Fin 68, if Data.rodCenterIndex k = i then (rodExpr k).1.eval z else 0),
      (∑ k : Fin 68, if Data.rodCenterIndex k = i then (rodExpr k).2.eval z else 0)) =
    ((centerStationarityExpr i).1.eval z, (centerStationarityExpr i).2.eval z) := by
  exact CenterStationarityCertificate.actual_identity z i

theorem stationarity_zero (j : Fin 21) : (stationarity j).eval exactRoot = 0 := by
  have h := congrFun exactRoot_system (⟨15 + j.val, by omega⟩ : Fin 36)
  have hn : ¬15 + j.val < 15 := by omega
  have he : (⟨15 + j.val - 15, by omega⟩ : Fin 21) = j := by
    apply Fin.ext
    change 15 + j.val - 15 = j.val
    omega
  simpa only [system, equations, dite_eq_right hn, he, Pi.zero_apply] using h

theorem center_balance (i : Fin 20) : net (Data.centerNode i) = (0, 0) := by
  have hsrc (k : Fin 68) : (Data.rod k).1 = Data.centerNode i ↔ Data.rodCenterIndex k = i := by
    simp [Data.rod, Data.centerNode, Fin.ext_iff]
  have htgt (k : Fin 68) : (Data.rod k).2 ≠ Data.centerNode i := by
    have hk := (Data.rodEndpoint k).isLt
    have hi := i.isLt
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Data.rod, Data.endpointNode] at hval
    split_ifs at hval <;>
      simp only [Data.anchorNode, Data.centerNode, Data.witnessNode, Fin.val_mk] at hval <;>
      omega
  have hnet : net (Data.centerNode i) =
      ((∑ k : Fin 68, if Data.rodCenterIndex k = i then (rodExpr k).1.eval exactRoot else 0),
       (∑ k : Fin 68, if Data.rodCenterIndex k = i then (rodExpr k).2.eval exactRoot else 0)) := by
    simp only [net, divergence, scalarDivergence, rod_force_polynomial, pointEval,
      hsrc, ite_eq_right (htgt _), Finset.sum_const_zero, sub_zero]
  rw [hnet, center_polynomial_identity]
  fin_cases i <;> simp [centerStationarityExpr, Expr.eval, stationarity_zero]


theorem witness_balance (f : Fin 14) : net (Data.witnessNode f) = (0, 0) := by
  rw [witness_net]
  have hd := Upper.face_determinant_nonzero f
  rw [← Stress.root_label_binding.1] at hd
  have h := triangle_endpoint_balance
    (centers (Data.activeFace f 0)) (centers (Data.activeFace f 1))
    (centers (Data.activeFace f 2)) (4 * (triangleFactorExpr f).eval exactRoot) hd
  have hw : Upper.witness f = circumcenter (centers (Data.activeFace f 0))
      (centers (Data.activeFace f 1)) (centers (Data.activeFace f 2)) := by
    rw [Stress.root_label_binding.1]; rfl
  have hpoints : (![centers (Data.activeFace f 0), centers (Data.activeFace f 1),
      centers (Data.activeFace f 2)] : Fin 3 → Point) =
      fun s => centers (Data.activeFace f s) := by
    funext s
    fin_cases s <;> rfl
  rw [hpoints] at h
  simp_rw [triangleWeight_value, hw]
  apply Prod.ext
  · exact h.1
  · exact h.2

theorem free_balance (v : Fin 47) (hv : 13 ≤ v.val) : net v = (0, 0) := by
  by_cases hc : v.val < 33
  · let i : Fin 20 := ⟨v.val - 13, by omega⟩
    have he : Data.centerNode i = v := by apply Fin.ext; dsimp [Data.centerNode, i]; omega
    rw [← he]
    exact center_balance i
  · let f : Fin 14 := ⟨v.val - 33, by omega⟩
    have he : Data.witnessNode f = v := by apply Fin.ext; dsimp [Data.witnessNode, f]; omega
    rw [← he]
    exact witness_balance f

def radialExpr (j : Fin 13) : Expr 36 :=
  if j = 0 then 2 * radiusExpr * Stress.multiplier 0 * (1 - (centerExpr 0).1) else
  let a := centerExpr (Data.boundaryPair j 0)
  let b := centerExpr (Data.boundaryPair j 1)
  let A := Expr.const (1/2) * (1 + Root.dot a a - Expr.sq radiusExpr)
  let B := Expr.const (1/2) * (1 + Root.dot b b - Expr.sq radiusExpr)
  let m := (A*b.2-B*a.2, a.1*B-b.1*A)
  radiusExpr * Stress.multiplier (Upper.pairConstraint j) *
    (Root.cross m b + Root.cross a m - Expr.sq (Root.cross a b))

noncomputable def radial (j : Fin 13) : ℝ := (radialExpr j).eval exactRoot

def radialCheck : Bool := decide (∀ j : Fin 13, 0 < (radialExpr j).enclose.lo)
theorem actual_radialCheck : radialCheck = true := by native_decide
theorem radial_positive (j : Fin 13) : 0 < radial j := by
  have h : ∀ j : Fin 13, 0 < (radialExpr j).enclose.lo := of_decide_eq_true actual_radialCheck
  exact Expr.eval_positive (h j)


theorem anchor_radial_eq (j : Fin 13) : net (Data.anchorNode j) = vsmul (radial j) (Upper.anchor j) := by
  rw [anchor_net]
  by_cases hj : j = 0
  · subst j
    apply Prod.ext <;>
      norm_num [Stress.boundaryWeightExpr, Upper.anchor, Data.boundaryPair, radial,
        radialExpr, Expr.eval, Expr.sq, radiusExpr, Stress.multiplier, centers,
        Root.centersAt, centerExpr, vsmul,
        Exact.vecCons_eq_fastVecCons, Exact.fastVecCons]
    ring
  · have hd := Upper.pair_determinant_nonzero j hj
    rw [← Stress.root_label_binding.2] at hd
    have h := boundary_endpoint_radial (centers (Data.boundaryPair j 0))
      (centers (Data.boundaryPair j 1)) radius
      ((radiusExpr * Stress.multiplier (Upper.pairConstraint j)).eval exactRoot) hd
    have ha : Upper.anchor j = Upper.boundaryPointOf (centers (Data.boundaryPair j 0))
        (centers (Data.boundaryPair j 1)) radius := by
      rw [Stress.root_label_binding.2]
      simp [Upper.anchor, hj, Upper.boundaryPoint]
    have hr : radial j =
        (radiusExpr * Stress.multiplier (Upper.pairConstraint j)).eval exactRoot *
          (boundaryB (centers (Data.boundaryPair j 0)) (centers (Data.boundaryPair j 1)) radius 0 +
           boundaryB (centers (Data.boundaryPair j 0)) (centers (Data.boundaryPair j 1)) radius 1 -
           (DiskCovering.cross (centers (Data.boundaryPair j 0)) (centers (Data.boundaryPair j 1)))^2) := by
      simp only [radial, radialExpr, ite_eq_right hj]
      dsimp [boundaryB, Upper.boundaryNumerator, Expr.eval,
        Expr.sq, Root.dot, Root.cross, radiusExpr, centers, Root.centersAt, sqNorm,
        DiskCovering.cross, radius, Root.radius]
      norm_num
      ring_nf
      simp
    simp_rw [boundaryWeight_value j 0 hj, boundaryWeight_value j 1 hj, ha, hr]
    exact h

theorem anchor_radial (j : Fin 13) :
    ∃ μ : ℝ, 0 < μ ∧ net (Data.anchorNode j) = vsmul μ (Upper.anchor j) :=
  ⟨radial j, radial_positive j, anchor_radial_eq j⟩

end DiskCovering.N21.Candidate.Stationarity
