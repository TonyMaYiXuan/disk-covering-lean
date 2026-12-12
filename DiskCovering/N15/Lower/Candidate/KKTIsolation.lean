module

public import DiskCovering.N15.Lower.Candidate.CoordinateEnergy
public import DiskCovering.N15.Lower.Candidate.AnchorIsolation
meta import DiskCovering.N15.Lower.Candidate.CoordinateEnergy
meta import DiskCovering.N15.Lower.Candidate.AnchorIsolation

@[expose] public section

namespace DiskCovering.N15.Lower.Candidate
open Geometry.Basic (dot sqNorm sqNorm_nonneg vsub)

open scoped BigOperators
open Exact.Matrix.FiniteQuadraticForm

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def delta (z : Root.Vector) (p : Nat → Point) (i : Fin 76) : ℝ :=
  (if i.val%2 = 0 then (p (i.val/2+1)).1 else (p (i.val/2+1)).2) -
    rootValue z i.val

theorem delta_point (z : Root.Vector) (p : Nat → Point) (hbase : p 0 = (1,0))
    (v : Fin 39) : pointDelta (delta z p) v.val =
      vsub (p v.val) (Root.point z v) := by
  fin_cases v <;>
    norm_num [pointDelta,extendD,delta,rootValue,Root.point,Root.node,Root.extend,vsub,hbase]

noncomputable def multiplier (z : Root.Vector) (k : Fin 71) : ℝ :=
  rootValue z (77+k.val)

private def addQuadratic (p q : Root.Quadratic) : Root.Quadratic :=
  ⟨p.constant+q.constant,p.linear++q.linear,p.quadratic++q.quadratic⟩

private def sumQuadratics (ps : List Root.Quadratic) : Root.Quadratic :=
  ps.foldr addQuadratic ⟨0,[],[]⟩

private theorem eval_addQuadratic (p q : Root.Quadratic) (z : Root.Vector) :
    (addQuadratic p q).eval (Root.extend z) =
      p.eval (Root.extend z)+q.eval (Root.extend z) := by
  simp only [addQuadratic,Root.Quadratic.eval,Int.cast_add,List.map_append,List.sum_append]
  ring

private theorem eval_sumQuadratics (ps : List Root.Quadratic) (z : Root.Vector) :
    (sumQuadratics ps).eval (Root.extend z) =
      (ps.map (fun p => p.eval (Root.extend z))).sum := by
  induction ps with
  | nil => simp [sumQuadratics,Root.Quadratic.eval]
  | cons p ps ih =>
      change (addQuadratic p (sumQuadratics ps)).eval _ = _
      rw [eval_addQuadratic,ih]
      rfl

/-- A weighted coordinate in the original sparse integer language. -/
private def weightedCoordinate (k v d : Nat) (c : Int) : Root.Quadratic :=
  if c = 0 then ⟨0,[],[]⟩
  else if v = 0 then ⟨0,if d = 0 then [(c,77+k)] else [],[]⟩
  else ⟨0,[],[(c,2*(v-1)+d,77+k)]⟩

private theorem eval_weightedCoordinate (k v d : Nat) (c : Int) (z : Root.Vector) :
    (weightedCoordinate k v d c).eval (Root.extend z) =
      (c : ℝ)*rootCoord z v d*rootValue z (77+k) := by
  by_cases hc : c = 0
  · simp [weightedCoordinate,hc,Root.Quadratic.eval]
  by_cases hv : v = 0
  · by_cases hd : d = 0 <;>
      simp [weightedCoordinate,hc,hv,hd,Root.Quadratic.eval,rootCoord,rootValue]
  · simp [weightedCoordinate,hc,hv,Root.Quadratic.eval,rootCoord,rootValue]

private def stationarityTerm (i : Fin 76) (k : Fin 71) : Root.Quadratic :=
  if hk : k.val < 61 then
    addQuadratic
      (weightedCoordinate k.val (rod ⟨k.val,hk⟩).1 (i.val%2)
        (2*incidence ⟨k.val,hk⟩ i))
      (weightedCoordinate k.val (rod ⟨k.val,hk⟩).2 (i.val%2)
        (-(2*incidence ⟨k.val,hk⟩ i)))
  else if i.val/2 = k.val-61 then
    weightedCoordinate k.val (k.val-61+1) (i.val%2) 2
  else ⟨0,[],[]⟩

private theorem eval_stationarityTerm (i : Fin 76) (k : Fin 71) (z : Root.Vector) :
    (stationarityTerm i k).eval (Root.extend z) =
      multiplier z k*derivativeRow z k i := by
  unfold stationarityTerm derivativeRow
  split
  · rw [eval_addQuadratic,eval_weightedCoordinate,eval_weightedCoordinate]
    simp only [multiplier,Int.cast_neg,Int.cast_mul,Int.cast_ofNat]
    ring
  · split
    · rw [eval_weightedCoordinate]
      simp only [multiplier,Int.cast_ofNat]
      ring
    · simp [Root.Quadratic.eval]

private def sortQuadratic (p : Root.Quadratic) : Root.Quadratic :=
  ⟨p.constant,
    p.linear.mergeSort (fun a b => decide (a.2 ≤ b.2)),
    p.quadratic.mergeSort (fun a b =>
      decide (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))⟩

private theorem eval_sortQuadratic (p : Root.Quadratic) (z : Root.Vector) :
    (sortQuadratic p).eval (Root.extend z) = p.eval (Root.extend z) := by
  have hl := ((List.mergeSort_perm p.linear
    (fun a b => decide (a.2 ≤ b.2))).map
      (fun t => (t.1 : ℝ)*Root.extend z t.2)).sum_eq
  have hq := ((List.mergeSort_perm p.quadratic
    (fun a b => decide (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))).map
      (fun t => (t.1 : ℝ)*Root.extend z t.2.1*Root.extend z t.2.2)).sum_eq
  simp only [sortQuadratic,Root.Quadratic.eval,hl,hq]

private def stationaritySparseRow (i : Fin 76) : Root.Quadratic :=
  sortQuadratic (sumQuadratics (List.ofFn (stationarityTerm i)))

private def stationarityBindingCheck : Bool :=
  (List.finRange 76).all (fun i => decide
    (Root.polynomials.getD (71+i.val) ⟨0,[],[]⟩ = stationaritySparseRow i))

private theorem stationarity_binding_checked : stationarityBindingCheck = true := by
  native_decide

/-- Actual coefficient binding of the 76 Cartesian stationarity rows.
The finite gate compares every original sparse row, including coefficient
and variable order. Parametric evaluation then gives the real identity. -/
theorem stationarity_polynomial (z : Root.Vector) (i : Fin 76) :
    Root.system z ⟨71+i.val,by omega⟩ =
      ∑ k : Fin 71,multiplier z k*derivativeRow z k i := by
  have hrow : Root.polynomials.getD (71+i.val) ⟨0,[],[]⟩ = stationaritySparseRow i :=
    of_decide_eq_true (List.all_eq_true.mp stationarity_binding_checked i (by simp))
  change (Root.polynomials.getD (71+i.val) ⟨0,[],[]⟩).eval (Root.extend z) = _
  rw [hrow]
  simp only [stationaritySparseRow,eval_sortQuadratic,eval_sumQuadratics,
    List.map_ofFn,List.sum_ofFn,Function.comp_apply,eval_stationarityTerm]

theorem stationarity_work (z : Root.Vector) (hz : Root.RootSpec z)
    (d : Fin 76 → ℝ) :
    (∑ e : Fin 61,Root.weight z e*rowWork z d (rodRow e)) +
      (∑ a : Fin 10,Root.anchorMultiplier z a*rowWork z d (circleRow a)) = 0 := by
  have hrow (i : Fin 76) : (∑ k : Fin 71,multiplier z k*derivativeRow z k i) = 0 := by
    rw [← stationarity_polynomial]
    exact congrFun hz.1 ⟨71+i.val,by omega⟩
  have htotal : (∑ k : Fin 71,multiplier z k*rowWork z d k) = 0 := by
    simp only [rowWork,Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (i : Fin 76) :
        (∑ k : Fin 71,multiplier z k*(derivativeRow z k i*d i)) = 0 := by
      simp only [← mul_assoc,← Finset.sum_mul,hrow,zero_mul]
    simp only [hterm,Finset.sum_const_zero]
  rw [Fin.sum_univ_add (a := 61) (b := 10)] at htotal
  convert htotal using 1
  congr 1

/-- Geometric interpretation of each literal active-rod derivative. -/
theorem rod_rowWork (z : Root.Vector) (d : Fin 76 → ℝ) (e : Fin 61) :
    rowWork z d (rodRow e) =
      2*dot (vsub (Root.node z (rod e).1) (Root.node z (rod e).2))
        (vsub (pointDelta d (rod e).1) (pointDelta d (rod e).2)) := by
  have hrow (i : Fin 76) : derivativeRow z (rodRow e) i =
      2*((Root.node z (rod e).1).1-(Root.node z (rod e).2).1)*edgeBasis e 0 i +
      2*((Root.node z (rod e).1).2-(Root.node z (rod e).2).2)*edgeBasis e 1 i := by
    have hi : i.val%2 = 0 ∨ i.val%2 = 1 := by omega
    rcases hi with hi | hi <;>
      simp [derivativeRow,rodRow,e.isLt,edgeBasis_eq,hi,rootCoord,rootValue,Root.node] <;>
      split_ifs <;> ring
  unfold rowWork
  simp only [hrow,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  rw [edge_selection,edge_selection]
  simp [component,dot,vsub]
  ring

theorem circle_rowWork (z : Root.Vector) (d : Fin 76 → ℝ) (a : Fin 10) :
    rowWork z d (circleRow a) =
      2*dot (Root.node z (a.val+1)) (pointDelta d (a.val+1)) := by
  have hrow (i : Fin 76) : derivativeRow z (circleRow a) i =
      2*(Root.node z (a.val+1)).1*nodeBasis (a.val+1) 0 i +
      2*(Root.node z (a.val+1)).2*nodeBasis (a.val+1) 1 i := by
    have hi : i.val%2 = 0 ∨ i.val%2 = 1 := by omega
    have hk : ¬61+a.val < 61 := by omega
    rcases hi with hi | hi <;>
      simp [derivativeRow,circleRow,hk,nodeBasis,hi,rootCoord,rootValue,Root.node]
  unfold rowWork
  simp only [hrow,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  rw [node_selection d _ (by omega),node_selection d _ (by omega)]
  simp [component,dot]
  ring

noncomputable def rodSlack (z : Root.Vector) (p : Nat → Point) (e : Fin 61) : ℝ :=
  z 76-sqDist (p (rod e).1) (p (rod e).2)

noncomputable def rodDisplacement (z : Root.Vector) (p : Nat → Point) (e : Fin 61) : ℝ :=
  sqDist (pointDelta (delta z p) (rod e).1) (pointDelta (delta z p) (rod e).2)

noncomputable def anchorSquare (z : Root.Vector) (p : Nat → Point) (a : Fin 10) : ℝ :=
  sqNorm (pointDelta (delta z p) (a.val+1))

theorem rod_work_slack (z : Root.Vector) (hz : Root.RootSpec z)
    (p : Nat → Point) (hbase : p 0 = (1,0)) (e : Fin 61) :
    rowWork z (delta z p) (rodRow e) = -(rodSlack z p e+rodDisplacement z p e) := by
  have hu : pointDelta (delta z p) (rod e).1 =
      vsub (p (rod e).1) (Root.node z (rod e).1) := by
    simpa only [Root.point] using delta_point z p hbase ⟨(rod e).1,(rod_endpoints e).1⟩
  have hv : pointDelta (delta z p) (rod e).2 =
      vsub (p (rod e).2) (Root.node z (rod e).2) := by
    simpa only [Root.point] using delta_point z p hbase ⟨(rod e).2,(rod_endpoints e).2⟩
  rw [rod_rowWork,hu,hv,rod_displacement_identity]
  have hb : sqDist (Root.node z (rod e).1) (Root.node z (rod e).2) = z 76 :=
    Root.bars_eq z hz e
  rw [hb]
  simp only [rodSlack,rodDisplacement,hu,hv]
  ring

theorem circle_work_square (z : Root.Vector) (hz : Root.RootSpec z)
    (p : Nat → Point) (hbase : p 0 = (1,0))
    (hunit : ∀ a : Fin 10,sqNorm (p (a.val+1)) = 1) (a : Fin 10) :
    rowWork z (delta z p) (circleRow a) = -anchorSquare z p a := by
  have hv : pointDelta (delta z p) (a.val+1) =
      vsub (p (a.val+1)) (Root.node z (a.val+1)) := by
    simpa only [Root.point] using delta_point z p hbase ⟨a.val+1,by omega⟩
  have hu : sqNorm (Root.node z (a.val+1)) = 1 := by
    have h := Root.anchors_unit z hz ⟨a.val+1,by omega⟩
    simpa [Root.anchor,sqDist,sqNorm] using h
  rw [circle_rowWork,hv]
  simpa only [anchorSquare,hv] using
    unit_anchor_displacement_identity _ _ hu (hunit a)

theorem anchorSquare_eq_distance (z : Root.Vector) (p : Nat → Point)
    (hbase : p 0 = (1,0)) (a : Fin 10) :
    anchorSquare z p a = sqDist (p (a.val+1)) (Root.node z (a.val+1)) := by
  have hv := delta_point z p hbase ⟨a.val+1,by omega⟩
  change sqNorm (pointDelta (delta z p) (a.val+1)) = _
  rw [hv]
  rfl

/-- The actual 61-rod anchor-only uniqueness theorem. Every premise is
geometric or a statement that z is the specified root; the matrix and the
numeric isolation margin are supplied by the actual checked data. -/
theorem actual_anchor_isolation (z : Root.Vector) (hz : Root.RootSpec z)
    (p : Nat → Point) (hbase : p 0 = (1,0))
    (hunit : ∀ a : Fin 10,sqNorm (p (a.val+1)) = 1)
    (hrods : ∀ e : Fin 61,sqDist (p (rod e).1) (p (rod e).2) ≤ z 76)
    (hball : (∑ a : Fin 10,sqDist (p (a.val+1)) (Root.node z (a.val+1))) ≤
      (13/100 : ℝ)^2) :
    ∀ v : Fin 39,p v.val = Root.point z v := by
  have hw : ∀ e,0 ≤ Root.weight z e := fun e => (Root.weights_bounds z hz.2 e).1.le
  have hs : ∀ e,0 ≤ rodSlack z p e := fun e => sub_nonneg.mpr (hrods e)
  have hv : ∀ e,0 ≤ rodDisplacement z p e := by
    intro e
    unfold rodDisplacement sqDist
    positivity
  have hu : ∀ a,0 ≤ anchorSquare z p a := fun a => sqNorm_nonneg _
  have hm : ∀ a,-(1/80 : ℝ) ≤ Root.anchorMultiplier z a :=
    fun a => (Root.anchorMultipliers_bounds z hz.2 a).1.le
  have hbalance : (∑ e,Root.weight z e*(rodSlack z p e+rodDisplacement z p e)) =
      ∑ a,(-Root.anchorMultiplier z a)*anchorSquare z p a := by
    have h := stationarity_work z hz (delta z p)
    simp_rw [rod_work_slack z hz p hbase,circle_work_square z hz p hbase hunit] at h
    simp only [mul_neg,Finset.sum_neg_distrib] at h
    simp only [neg_mul,Finset.sum_neg_distrib]
    linarith
  have hball' : (∑ a,anchorSquare z p a) ≤ (13/100 : ℝ)^2 := by
    simpa only [anchorSquare_eq_distance z p hbase] using hball
  have henergy : quad (stressMatrix z) (delta z p) =
      stressValue (Root.weight z) (rodSlack z p) (rodDisplacement z p)
        (Root.anchorMultiplier z) (anchorSquare z p) := by
    rw [stress_matrix_energy]
    simp_rw [rod_work_slack z hz p hbase,circle_work_square z hz p hbase hunit]
    have hsq (a b : ℝ) : (a*(-b))^2 = (a*b)^2 := by ring
    simp only [hsq,neg_sq,stressValue,rodDisplacement,anchorSquare]
  have hd : delta z p = 0 := isolated_of_augmented_stress (delta z p)
    (Root.weight z) (rodSlack z p) (rodDisplacement z p)
    (Root.anchorMultiplier z) (anchorSquare z p) hw hs hv hu hm hbalance hball'
    (fun hne => by rw [← henergy]; exact actual_stress_positive z hz _ hne)
  intro v
  have hvd := delta_point z p hbase v
  rw [hd] at hvd
  have hzero : pointDelta (0 : Fin 76 → ℝ) v.val = (0,0) := by
    simp [pointDelta,extendD]
  rw [hzero] at hvd
  apply Prod.ext
  · have h := congrArg Prod.fst hvd
    dsimp [vsub] at h
    linarith
  · have h := congrArg Prod.snd hvd
    dsimp [vsub] at h
    linarith

end DiskCovering.N15.Lower.Candidate
