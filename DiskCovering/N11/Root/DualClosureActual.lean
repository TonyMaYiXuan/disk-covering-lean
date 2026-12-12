module

public import DiskCovering.N11.Root.DualClosureRows

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 800000
namespace DiskCovering.N11.Root.RootDualClosureActual11

open DiskCovering.N11.Root.RootQuadraticTrace11 QuadraticTraceData.RootQuadraticTrace11
open Lower.Exact.DualNormClosure
open DiskCovering.N11.Root.RootQuadraticScale11

/-- Read a normalized semantic value without reducing the concrete environment. -/
theorem represents_of_pair_mem (z : DiskCovering.N11.Root.RootJet11.Chart) (w : Jet)
    (env : List (Row × Jet)) (row : Row) (value : Jet)
    (t : DiskCovering.N11.Root.RootQuadraticTrace11.Triple)
    (hrep : PrefixRepresents z w env) (hmem : (row,value) ∈ env)
    (hvalue : row.value = t) :
    Lower.Exact.QuadraticTraceCore.Represents w value (evalTripleJet z t) := by
  rw [← hvalue]
  exact hrep (row,value) hmem

theorem actual_final_represents (direction : Fin 2) :
    Lower.Exact.QuadraticTraceCore.Represents
      (RootQuadraticScale11.Chart.extensionRoot (DiskCovering.N11.Root.RootJet11.actual direction))
      (recipeResult (DiskCovering.N11.Root.RootJet11.actual direction))
      (evalTripleJet (DiskCovering.N11.Root.RootJet11.actual direction) finalTriple) := by
  obtain ⟨row, hmem, hvalue, hpair⟩ := actual_final_pair_mem direction
  exact represents_of_pair_mem (DiskCovering.N11.Root.RootJet11.actual direction)
    (RootQuadraticScale11.Chart.extensionRoot (DiskCovering.N11.Root.RootJet11.actual direction))
    (runRows (DiskCovering.N11.Root.RootJet11.actual direction) actualRows expectedRecipe.toList [])
    row (recipeResult (DiskCovering.N11.Root.RootJet11.actual direction)) finalTriple
    (actual_rows_represent direction) hpair hvalue

/-- Semantic closure depends only on the norm identity, representation and
scalar branch/denominator facts.  No concrete row or polynomial is reduced. -/
theorem closure_of_evaluated_trace (z : DiskCovering.N11.Root.RootJet11.Chart)
    (t : DiskCovering.N11.Root.RootQuadraticTrace11.Triple) (W : Poly) (hz : z.Regular)
    (hw : evalMPolyOfTerms W z.x z.b z.R =
      RootQuadraticScale11.Chart.extensionSquare z)
    (hn : (evalMPolyOfTerms t.A z.x z.b z.R)^2 -
      evalMPolyOfTerms W z.x z.b z.R * (evalMPolyOfTerms t.C z.x z.b z.R)^2 = 0)
    (hrep : Lower.Exact.QuadraticTraceCore.Represents
      (RootQuadraticScale11.Chart.extensionRoot z) (recipeResult z) (evalTripleJet z t))
    (hbpos : 0 < z.b.fst)
    (hA : 0 < (evalMPolyOfTerms t.A z.x z.b z.R).fst)
    (hC : (evalMPolyOfTerms t.C z.x z.b z.R).fst < 0)
    (hD : (evalMPolyOfTerms t.D z.x z.b z.R).fst ≠ 0) : z.closure = 0 := by
  have hn' : (evalMPolyOfTerms t.A z.x z.b z.R)^2 -
      (evalMPolyOfTerms t.C z.x z.b z.R)^2 * evalMPolyOfTerms W z.x z.b z.R = 0 := by
    rw [mul_comm ((evalMPolyOfTerms t.C z.x z.b z.R)^2)]
    exact hn
  have hw' : RootQuadraticScale11.Chart.extensionRoot z ^ 2 =
      evalMPolyOfTerms W z.x z.b z.R :=
    (RootQuadraticScale11.Chart.extensionRoot_sq z hz).trans hw.symm
  have hpos : 0 ≤ (RootQuadraticScale11.Chart.extensionRoot z).fst :=
    (RootQuadraticScale11.Chart.extensionRoot_fst_pos z hz hbpos).le
  rw [recipeResult_eq_scaledClosure, scaledClosure_eq_chartClosure z hz] at hrep
  exact Lower.Exact.DualNormClosure.closure_zero hn' hw' hpos
    (mul_neg_of_pos_of_neg hA hC) hD hrep

theorem dualClosure_actual : DiskCovering.N11.Root.RootJet11.DualClosureGoal := by
  intro direction
  apply closure_of_evaluated_trace (DiskCovering.N11.Root.RootJet11.actual direction) finalTriple traceW
    (DiskCovering.N11.Root.RootJet11.actual_regularity direction) (traceW_eval_extension _)
    (actual_jet_norm_factor_zero direction) (actual_final_represents direction)
  · have hb := DiskCovering.N11.Root.RootCertificate11.primaryEnclosures_of_check
      DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
    have hbpos : 0 < candidateParameters.b :=
      (by norm_num : (0 : ℝ) < (2348 : ℝ)/1000).trans hb.b_bounds.1
    exact hbpos
  · rw [actualEval_fst]
    exact finalBranch.1
  · rw [actualEval_fst]
    exact finalBranch.2
  · rw [actualEval_fst]
    obtain ⟨row, hrow, hvalue⟩ := actual_final_row_get
    have hden := (all_actual_row_denominators_nonzero row (memOfGetSome hrow)).1
    rw [hvalue] at hden
    exact hden

end DiskCovering.N11.Root.RootDualClosureActual11
