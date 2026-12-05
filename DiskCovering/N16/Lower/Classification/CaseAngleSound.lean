module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.CaseAngleCompute
public import DiskCovering.N16.Lower.Classification.FanBoundaryAngle
public import DiskCovering.N16.Lower.Classification.FanAngleLift
public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.Geometry.Rod.RodAngleCertificate

@[expose] public section

/-! Bind every original case matrix entry to the same real auxiliary rods. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root DiskCovering.N16.Residual.Forest

open DiskCovering
open DiskCovering.N16
open DiskCovering.N16.Classification.Model

noncomputable section

/-- The checked Lean BFS/Floyd computation implies every original matrix
difference bound for actual rods and a single, consistently normalized
boundary lift. It does not assume `CaseAngularDomain`. -/
theorem caseAngleCheck_difference (k : Fin 176) (ρ : ℝ) (z : ℕ → Point)
    (T : Point → Point) (u : ℕ → ℝ)
    (hcheck : caseAngleCheck k = true)
    (hr0 : 0 ≤ ρ) (hrUpper : ρ ≤ (Classification.Input.forceUpper : ℝ))
    (hrods : ∀ e ∈ auxiliary (Classification.Input.caseBoundary k) (Classification.Input.caseFaces k),
      length (vsub (z e.2) (z e.1)) ≤ ρ)
    (hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q))
    (hanchor : ∀ i < Classification.Input.caseBoundary k,
      T (z i) = boundaryPoint (u i))
    (hu0 : ∀ i < Classification.Input.caseBoundary k, 0 ≤ u i)
    (hu1 : ∀ i < Classification.Input.caseBoundary k, u i ≤ 1)
    (horder : ∀ i j, i < Classification.Input.caseBoundary k → j < Classification.Input.caseBoundary k →
      i ≤ j → u i ≤ u j)
    (hB : 0 < Classification.Input.caseBoundary k)
    (hclose : u (Classification.Input.caseBoundary k) = u 0+1)
    (hlinear : ∀ i < Classification.Input.caseBoundary k, u (i+1)-u i ≤ 9974/100000) :
    ∀ i j : Fin (Classification.Input.caseBoundary k),
      u j.val-u i.val ≤
        ((((Classification.Input.caseDifferenceNumerators k).getD i.val []).getD j.val 0 : ℤ) : ℝ)/100000 := by
  let B := Classification.Input.caseBoundary k
  let faces := Classification.Input.caseFaces k
  have hb := (Residual.Forest.RuntimeInput.rowAt_binding k).1
  have hf := (Residual.Forest.RuntimeInput.rowAt_binding k).2.1
  cases hgen : caseAngleEdges B faces with
  | none => simp [caseAngleCheck,caseAngleCheckRow,B,faces,hb,hf,hgen] at hcheck
  | some edges =>
      have hchecked : (decide (B+16+faces.length = 46) = true ∧
          edges.all (fanEdgeCheck B faces) = true) ∧
          (List.finRange B).all (fun i => (List.finRange B).all (fun j =>
            decide (fanMatrixGet (fanFloydArray (B := B) edges) i j ≤
              (((Residual.Forest.RuntimeInput.rowAt k).differenceNumerators.getD i.val #[]).getD j.val 0)))) = true := by
        have hraw : caseAngleCheckRow (Residual.Forest.RuntimeInput.rowAt k) = true := hcheck
        unfold caseAngleCheckRow at hraw
        rw [hb,hf] at hraw
        dsimp only at hraw
        rw [show caseAngleEdges (Classification.Input.caseBoundary k)
          (Classification.Input.caseFaces k) = some edges from hgen] at hraw
        simpa only [Bool.and_eq_true] using hraw
      have hgap (i : ℕ) (hi : i < B) :=
        fan_lift_cyclic_gap u B (9974/100000) hclose hlinear i hi
      have hforward (i j : ℕ) (hi : i < B) (hj : j < B) :=
        fan_lift_forward_upper u B (9974/100000) hB hclose hlinear i j hi hj
      have hedges : ∀ e ∈ edges, fanEdgeCheck B faces e = true →
          100000*u e.target-100000*u e.source ≤ (e.weight : ℝ) := by
        intro e _ hedge
        by_cases hzero : e.kind = 0
        · exact fanBoundaryEdge_actual_angle_bound B faces e u (Or.inl hzero)
            hedge hu0 hu1 horder hgap
        by_cases hone : e.kind = 1
        · exact fanBoundaryEdge_actual_angle_bound B faces e u (Or.inr hone)
            hedge hu0 hu1 horder hgap
        by_cases htwo : e.kind = 2
        · exact fanEdge_actual_angle_bound ρ z hr0 hrUpper B faces e T u htwo
            hedge hrods hisometry hanchor hu0 hu1 horder hforward
        · simp [fanEdgeCheck,hzero,hone,htwo] at hedge
      have hbox : ∀ i j : Fin B, 100000*u j.val-100000*u i.val ≤ 100000 := by
        intro i j
        have hi := hu0 i.val i.isLt
        have hj := hu1 j.val j.isLt
        nlinarith
      have comparison : RodAngleCertificate.matrixCheck 100000
          (edges.map fanClosureEdge) (fun i j : Fin B =>
            (((Classification.Input.caseDifferenceNumerators k).getD i.val []).getD j.val 0)) = true := by
        unfold RodAngleCertificate.matrixCheck
        simpa only [fanMatrixGet, fanFloydArray, caseAngleRuntime_difference] using hchecked.2
      intro i j
      have bound := RodAngleCertificate.matrix_sound_of_checked_edges (fun i => 100000 * u i)
        fanClosureEdge hchecked.1.2 comparison (by simpa using hbox)
        (by simpa [fanClosureEdge] using hedges) i j
      change u j.val - u i.val ≤ _ / 100000
      linarith

/-- A checked case together with its actual normalized anchors and rods
constructs the original complete angular domain, including every matrix row. -/
theorem caseAngleCheck_domain (k : Fin 176) (ρ : ℝ) (z : ℕ → Point)
    (T : Point → Point) (u : ℕ → ℝ)
    (hcheck : caseAngleCheck k = true)
    (hr0 : 0 ≤ ρ) (hrUpper : ρ ≤ (Classification.Input.forceUpper : ℝ))
    (hrods : ∀ e ∈ auxiliary (Classification.Input.caseBoundary k) (Classification.Input.caseFaces k),
      length (vsub (z e.2) (z e.1)) ≤ ρ)
    (hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q))
    (hanchor : ∀ i < Classification.Input.caseBoundary k,
      T (z i) = boundaryPoint (u i))
    (hu0 : ∀ i < Classification.Input.caseBoundary k, 0 ≤ u i)
    (hu1 : ∀ i < Classification.Input.caseBoundary k, u i ≤ 1)
    (horder : ∀ i j, i < Classification.Input.caseBoundary k → j < Classification.Input.caseBoundary k →
      i ≤ j → u i ≤ u j)
    (hB : 0 < Classification.Input.caseBoundary k) (hfirst : u 0 = 0)
    (hclose : u (Classification.Input.caseBoundary k) = u 0+1)
    (hlinear : ∀ i < Classification.Input.caseBoundary k, u (i+1)-u i ≤ 9974/100000) :
    Classification.CaseAngularDomain k (fun i => u i.val) := by
  have hdiff := caseAngleCheck_difference k ρ z T u hcheck hr0 hrUpper hrods
    hisometry hanchor hu0 hu1 horder hB hclose hlinear
  refine ⟨hfirst, ?_, ?_⟩
  · intro i hi
    refine ⟨hu0 i.val hi, hu1 i.val hi, ?_⟩
    by_cases hnext : i.val+1 < Classification.Input.caseBoundary k
    · have hmon := horder i.val (i.val+1) hi hnext (by omega)
      have hupper := hlinear i.val hi
      constructor
      · simpa [Classification.caseGap,hnext] using sub_nonneg.mpr hmon
      · norm_num [Classification.caseGap,hnext,Classification.Input.gapCapTurns] at hupper ⊢
        exact hupper
    · have he : i.val+1 = Classification.Input.caseBoundary k := by omega
      have hupper := hlinear i.val hi
      rw [he,hclose,hfirst] at hupper
      have hn := hu1 i.val hi
      constructor
      · simp [Classification.caseGap,hnext]
        linarith
      · norm_num [Classification.caseGap,hnext,Classification.Input.gapCapTurns] at hupper ⊢
        linarith
  · intro i j hi hj
    let i' : Fin (Classification.Input.caseBoundary k) := ⟨i.val,hi⟩
    let j' : Fin (Classification.Input.caseBoundary k) := ⟨j.val,hj⟩
    have h := hdiff i' j'
    simpa [Classification.caseDifference,i',j'] using h

end
end DiskCovering.N16.Classification
