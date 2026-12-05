module

public import DiskCovering.N11.Root.RootDualClosureInterval

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace DiskCovering.N11.RootDualClosureActual11

open DiskCovering.N11
open DiskCovering.N11.RootQuadraticTrace11
open DiskCovering.QuadraticNorm
open DiskCovering.QuadraticTraceCore
open DiskCovering.DualNormClosure
open DiskCovering.RootQuadraticScale11
open DiskCovering.Interval
open DiskCovering.BoundedPolynomialCircuit

/-! The finite tensor evaluator crosses into polynomial semantics once.
These operation equations use the existing conversion theorems rather than
unfolding the tensor algebra in the geometric proof. -/
theorem rawOfRow_atom (W : Poly) (prior : List Row)
    (value : RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.atom, [], value, factor, atomValue⟩ =
      atomValue.map tripleMvPoly := by
  cases atomValue <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, Option.bind_none, Option.bind_some,
      Option.map_none, Option.map_some, cTripleToMv_triple]

theorem rawOfRow_neg (W : Poly) (prior : List Row) (i : ℕ)
    (value : RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.neg, [i], value, factor, atomValue⟩ =
      (prior[i]?).map (fun t => rawNeg (tripleMvPoly t.value)) := by
  cases hi : prior[i]? <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, getInput, hi, Option.bind_none,
      Option.bind_some, Option.map_none, Option.map_some, cTripleToMv_neg,
      cTripleToMv_triple]

theorem rawOfRow_add (W : Poly) (prior : List Row) (i j : ℕ)
    (value : RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.add, [i,j], value, factor, atomValue⟩ =
      match prior[i]?, prior[j]? with
      | some t, some u => some (rawAdd (tripleMvPoly t.value) (tripleMvPoly u.value))
      | _, _ => none := by
  cases hi : prior[i]? <;> cases hj : prior[j]? <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, getInput, hi, hj, Option.bind_none,
      Option.bind_some, Option.map_none, Option.map_some, cTripleToMv_add,
      cTripleToMv_triple]

theorem rawOfRow_mul (W : Poly) (prior : List Row) (i j : ℕ)
    (value : RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.mul, [i,j], value, factor, atomValue⟩ =
      match prior[i]?, prior[j]? with
      | some t, some u => some (rawMul (polyMvPoly W) (tripleMvPoly t.value) (tripleMvPoly u.value))
      | _, _ => none := by
  cases hi : prior[i]? <;> cases hj : prior[j]? <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, getInput, hi, hj, Option.bind_none,
      Option.bind_some, Option.map_none, Option.map_some, cTripleToMv_mul,
      cTripleToMv_triple, polyCPoly_toMv]

theorem rawOfRow_inverse (W : Poly) (prior : List Row) (i : ℕ)
    (value : RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.inverse, [i], value, factor, atomValue⟩ =
      (prior[i]?).map (fun t => rawInverse (polyMvPoly W) (tripleMvPoly t.value)) := by
  cases hi : prior[i]? <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, getInput, hi, Option.bind_none,
      Option.bind_some, Option.map_none, Option.map_some, cTripleToMv_inverse,
      cTripleToMv_triple, polyCPoly_toMv]

theorem actual_semantic_row (direction : Fin 2) (row : Row) (step : RecipeStep)
    (prior : List Row) (env : List (Row × Jet))
    (hrowmem : row ∈ actualRows)
    (hwell : recipeStepWellFormed step = true)
    (hmatch : rowRecipeMatches row step = true)
    (htrace : rowArithmeticCheck traceW prior row = true)
    (hprefix : prior = env.map Prod.fst)
    (hrep : PrefixRepresents (RootJet11.actual direction)
      (RootQuadraticScale11.Chart.extensionRoot (RootJet11.actual direction)) env) :
    DiskCovering.QuadraticTraceCore.Represents
      (RootQuadraticScale11.Chart.extensionRoot (RootJet11.actual direction))
      (recipeStepValue (RootJet11.actual direction) (env.map Prod.snd) step)
      (evalTripleJet (RootJet11.actual direction) row.value) := by
  let z := RootJet11.actual direction
  have hz : z.Regular := RootJet11.actual_regularity direction
  have hw : RootQuadraticScale11.Chart.extensionRoot z ^ 2 =
      evalMPoly (polyMvPoly traceW) z.x z.b z.R := by
    calc
      _ = RootQuadraticScale11.Chart.extensionSquare z :=
        RootQuadraticScale11.Chart.extensionRoot_sq z hz
      _ = evalMPolyOfTerms traceW z.x z.b z.R := (traceW_eval_extension z).symm
      _ = evalMPoly (polyMvPoly traceW) z.x z.b z.R := rfl
  have hden := all_actual_row_denominators_nonzero row hrowmem
  have hfactor : (evalMPolyOfTerms row.factor z.x z.b z.R).fst ≠ 0 := by
    change (evalMPolyOfTerms row.factor (RootJet11.actual direction).x
      (RootJet11.actual direction).b (RootJet11.actual direction).R).fst ≠ 0
    rw [actualEval_fst row.factor direction]
    exact hden.2
  have hnormD : (evalMPolyOfTerms row.value.D z.x z.b z.R).fst ≠ 0 := by
    change (evalMPolyOfTerms row.value.D (RootJet11.actual direction).x
      (RootJet11.actual direction).b (RootJet11.actual direction).R).fst ≠ 0
    rw [actualEval_fst row.value.D direction]
    exact hden.1
  rcases rowArithmeticCheck_unwrap z traceW prior row htrace with
    ⟨raw,hraw,heq⟩
  have hrawD : (evalCoreTriple z raw).D.fst ≠ 0 := by
    rw [heq]
    simp only [TrivSqZeroExt.fst_mul]
    exact mul_ne_zero hfactor hnormD
  have hfields := rowRecipe_fields hmatch
  rcases row with ⟨op,inputs,value,factor,atomValue⟩
  rcases step with ⟨sop,sinputs,satom,satomTriple⟩
  have hop : op = sop := hfields.1
  have hin : inputs = sinputs := hfields.2
  subst sop
  subst sinputs
  have hrawRep : DiskCovering.QuadraticTraceCore.Represents
      (RootQuadraticScale11.Chart.extensionRoot z)
      (recipeStepValue z (env.map Prod.snd) ⟨op,inputs,satom,satomTriple⟩)
      (evalCoreTriple z raw) := by
    cases op with
    | atom =>
      cases inputs with
      | nil =>
        cases atomValue with
        | none =>
            simp [rawOfRow_atom] at hraw
        | some atomTriple =>
            cases satom with
            | none => simp [recipeStepWellFormed] at hwell
            | some a =>
                have hatom : tripleEq (recipeAtomTriple a) atomTriple = true := by
                  simpa [rowRecipeMatches] using hmatch
                have hpoly := tripleEq_sound hatom
                have heval := evalTripleJet_eq_of_mvEq z hpoly
                have hrawEq : raw = tripleMvPoly atomTriple := by
                  have he : some (tripleMvPoly atomTriple) = some raw := by
                    simpa [rawOfRow_atom] using hraw
                  injection he with heq
                  exact heq.symm
                have hrawEval : evalCoreTriple z raw =
                    evalTripleJet z (recipeAtomTriple a) := by
                  rw [hrawEq,evalCoreTriple_terms]
                  exact heval.symm
                rw [show recipeStepValue z (env.map Prod.snd)
                    ⟨.atom,[],some a,satomTriple⟩ = atomJetValue z a by rfl,
                  hrawEval]
                exact atomSemanticRepresents z hz a
      | cons i rest => simp [recipeStepWellFormed] at hwell
    | neg =>
      cases inputs with
      | nil => simp [recipeStepWellFormed] at hwell
      | cons i rest =>
        cases rest with
        | nil =>
          cases hp : prior[i]? with
          | none => simp [rawOfRow_neg,hp] at hraw
          | some previous =>
            obtain ⟨v,hv,hprev,hval⟩ := input_semantics z
              (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep i previous hp
            have hrawEq : raw = rawNeg (tripleMvPoly previous.value) := by
              have he : some (rawNeg (tripleMvPoly previous.value)) = some raw := by
                simpa [rawOfRow_neg,hp] using hraw
              injection he with heq
              exact heq.symm
            have hrawEval : evalCoreTriple z raw =
                DiskCovering.QuadraticTraceCore.negTriple (evalTripleJet z previous.value) := by
              rw [hrawEq,rawNeg,evalCoreTriple_neg,evalCoreTriple_terms]
            have hout : recipeStepValue z (env.map Prod.snd)
                ⟨.neg,[i],satom,satomTriple⟩ = -v := by
              simp [recipeStepValue,hval]
            rw [hout,hrawEval]
            exact DiskCovering.QuadraticTraceCore.represents_neg hprev
        | cons j rest => simp [recipeStepWellFormed] at hwell
    | add =>
      cases inputs with
      | nil => simp [recipeStepWellFormed] at hwell
      | cons i rest =>
        cases rest with
        | nil => simp [recipeStepWellFormed] at hwell
        | cons j rest =>
          cases rest with
          | nil =>
            cases hp : prior[i]? with
            | none => simp [rawOfRow_add,hp] at hraw
            | some previous =>
              cases hq : prior[j]? with
              | none => simp [rawOfRow_add,hp,hq] at hraw
              | some other =>
                obtain ⟨v,hv,hprev,hval⟩ := input_semantics z
                  (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep i previous hp
                obtain ⟨u,hu,hother,hvalOther⟩ := input_semantics z
                  (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep j other hq
                have hrawEq : raw = rawAdd (tripleMvPoly previous.value)
                    (tripleMvPoly other.value) := by
                  have he : some (rawAdd (tripleMvPoly previous.value)
                      (tripleMvPoly other.value)) = some raw := by
                    simpa [rawOfRow_add,hp,hq] using hraw
                  injection he with heq
                  exact heq.symm
                have hrawEval : evalCoreTriple z raw =
                    DiskCovering.QuadraticTraceCore.addTriple
                      (evalTripleJet z previous.value) (evalTripleJet z other.value) := by
                  rw [hrawEq,rawAdd,evalCoreTriple_add,evalCoreTriple_terms,evalCoreTriple_terms]
                have hout : recipeStepValue z (env.map Prod.snd)
                    ⟨.add,[i,j],satom,satomTriple⟩ = v+u := by
                  simp [recipeStepValue,hval,hvalOther]
                rw [hout,hrawEval]
                exact DiskCovering.QuadraticTraceCore.represents_add hprev hother
          | cons k rest => simp [recipeStepWellFormed] at hwell
    | mul =>
      cases inputs with
      | nil => simp [recipeStepWellFormed] at hwell
      | cons i rest =>
        cases rest with
        | nil => simp [recipeStepWellFormed] at hwell
        | cons j rest =>
          cases rest with
          | nil =>
            cases hp : prior[i]? with
            | none => simp [rawOfRow_mul,hp] at hraw
            | some previous =>
              cases hq : prior[j]? with
              | none => simp [rawOfRow_mul,hp,hq] at hraw
              | some other =>
                obtain ⟨v,hv,hprev,hval⟩ := input_semantics z
                  (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep i previous hp
                obtain ⟨u,hu,hother,hvalOther⟩ := input_semantics z
                  (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep j other hq
                have hrawEq : raw = rawMul (polyMvPoly traceW)
                    (tripleMvPoly previous.value) (tripleMvPoly other.value) := by
                  have he : some (rawMul (polyMvPoly traceW)
                      (tripleMvPoly previous.value) (tripleMvPoly other.value)) = some raw := by
                    simpa [rawOfRow_mul,hp,hq] using hraw
                  injection he with heq
                  exact heq.symm
                have hrawEval : evalCoreTriple z raw =
                    DiskCovering.QuadraticTraceCore.mulTriple
                      (evalMPoly (polyMvPoly traceW) z.x z.b z.R)
                      (evalTripleJet z previous.value) (evalTripleJet z other.value) := by
                  rw [hrawEq,rawMul,evalCoreTriple_mul,evalCoreTriple_terms,evalCoreTriple_terms]
                have hout : recipeStepValue z (env.map Prod.snd)
                    ⟨.mul,[i,j],satom,satomTriple⟩ = v*u := by
                  simp [recipeStepValue,hval,hvalOther]
                rw [hout,hrawEval]
                exact DiskCovering.QuadraticTraceCore.represents_mul hw hprev hother
          | cons k rest => simp [recipeStepWellFormed] at hwell
    | inverse =>
      cases inputs with
      | nil => simp [recipeStepWellFormed] at hwell
      | cons i rest =>
        cases rest with
        | nil =>
          cases hp : prior[i]? with
          | none => simp [rawOfRow_inverse,hp] at hraw
          | some previous =>
            obtain ⟨v,hv,hprev,hval⟩ := input_semantics z
              (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep i previous hp
            have hrawEq : raw = rawInverse (polyMvPoly traceW)
                (tripleMvPoly previous.value) := by
              have he : some (rawInverse (polyMvPoly traceW)
                  (tripleMvPoly previous.value)) = some raw := by
                simpa [rawOfRow_inverse,hp] using hraw
              injection he with heq
              exact heq.symm
            have hrawEval : evalCoreTriple z raw =
                DiskCovering.QuadraticTraceCore.inverseTriple
                  (evalMPoly (polyMvPoly traceW) z.x z.b z.R)
                  (evalTripleJet z previous.value) := by
              rw [hrawEq,rawInverse,evalCoreTriple_inverse,evalCoreTriple_terms]
            have hn :
                (DiskCovering.QuadraticTraceCore.inverseTriple
                  (evalMPoly (polyMvPoly traceW) z.x z.b z.R)
                  (evalTripleJet z previous.value)).D.fst ≠ 0 := by
              rw [← hrawEval]
              exact hrawD
            have hout : recipeStepValue z (env.map Prod.snd)
                ⟨.inverse,[i],satom,satomTriple⟩ = v⁻¹ := by
              simp [recipeStepValue,hval]
            rw [hout,hrawEval]
            exact DiskCovering.QuadraticTraceCore.represents_inverse_dual hw hprev hn
        | cons j rest => simp [recipeStepWellFormed] at hwell
  have hA := congrArg
    (fun t : DiskCovering.QuadraticTraceCore.Triple Jet => t.A) heq
  have hC := congrArg
    (fun t : DiskCovering.QuadraticTraceCore.Triple Jet => t.C) heq
  have hD := congrArg
    (fun t : DiskCovering.QuadraticTraceCore.Triple Jet => t.D) heq
  exact DiskCovering.QuadraticTraceCore.represents_cancel_dual hrawRep hA hC hD hfactor

theorem rows_represent_aux (direction : Fin 2) :
    ∀ (rows : List Row) (steps : List RecipeStep) (prior : List Row)
      (env : List (Row × Jet)),
      traceCheckAux traceW rows prior = true →
      recipeCheckAux rows steps = true →
      steps.all recipeStepWellFormed = true →
      (∀ row, row ∈ rows → row ∈ actualRows) →
      prior = env.map Prod.fst →
      PrefixRepresents (RootJet11.actual direction)
        (RootQuadraticScale11.Chart.extensionRoot (RootJet11.actual direction)) env →
      PrefixRepresents (RootJet11.actual direction)
        (RootQuadraticScale11.Chart.extensionRoot (RootJet11.actual direction))
        (runRows (RootJet11.actual direction) rows steps env) := by
  intro rows
  induction rows with
  | nil =>
      intro steps prior env htrace hrecipe hwell hsub hprefix hrep
      cases steps with
      | nil => simpa [runRows] using hrep
      | cons step steps => simp [recipeCheckAux] at hrecipe
  | cons row rows ih =>
      intro steps prior env htrace hrecipe hwell hsub hprefix hrep
      cases steps with
      | nil => simp [recipeCheckAux] at hrecipe
      | cons step steps =>
        have htraceParts : rowArithmeticCheck traceW prior row = true ∧
            traceCheckAux traceW rows (prior ++ [row]) = true := by
          simpa only [traceCheckAux,Bool.and_eq_true_eq_eq_true_and_eq_true] using htrace
        have hrecipeParts : rowRecipeMatches row step = true ∧
            recipeCheckAux rows steps = true := by
          simpa only [recipeCheckAux,Bool.and_eq_true_eq_eq_true_and_eq_true] using hrecipe
        have hwellParts : recipeStepWellFormed step = true ∧
            steps.all recipeStepWellFormed = true := by
          change (recipeStepWellFormed step && steps.all recipeStepWellFormed) = true at hwell
          simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using hwell
        have hstepWell : recipeStepWellFormed step = true := hwellParts.1
        have hsubTail : ∀ r, r ∈ rows → r ∈ actualRows := by
          intro r hr
          exact hsub r (List.mem_cons_of_mem row hr)
        have hprefixRow : row ∈ actualRows := hsub row (by simp)
        let value := recipeStepValue (RootJet11.actual direction)
          (env.map Prod.snd) step
        have hrowRep := actual_semantic_row direction row step prior env
          hprefixRow hstepWell hrecipeParts.1 htraceParts.1 hprefix hrep
        have hrep' : PrefixRepresents (RootJet11.actual direction)
            (RootQuadraticScale11.Chart.extensionRoot (RootJet11.actual direction))
            (env ++ [(row,value)]) := by
          intro entry he
          rcases List.mem_append.mp he with hold | hnew
          · exact hrep entry hold
          · have heq : entry = (row,value) := List.mem_singleton.mp hnew
            subst entry
            exact hrowRep
        have hprefix' : prior ++ [row] = (env ++ [(row,value)]).map Prod.fst := by
          rw [List.map_append,hprefix]
          simp
        exact ih steps (prior ++ [row]) (env ++ [(row,value)])
          htraceParts.2 hrecipeParts.2
          hwellParts.2
          hsubTail hprefix' hrep'

theorem actual_rows_represent (direction : Fin 2) :
    PrefixRepresents (RootJet11.actual direction)
      (RootQuadraticScale11.Chart.extensionRoot (RootJet11.actual direction))
      (runRows (RootJet11.actual direction) actualRows expectedRecipe.toList []) := by
  let z := RootJet11.actual direction
  have hz : z.Regular := RootJet11.actual_regularity direction
  have hw : RootQuadraticScale11.Chart.extensionRoot z ^ 2 =
      evalMPoly (polyMvPoly traceW) z.x z.b z.R := by
    calc
      _ = RootQuadraticScale11.Chart.extensionSquare z :=
        RootQuadraticScale11.Chart.extensionRoot_sq z hz
      _ = evalMPolyOfTerms traceW z.x z.b z.R := (traceW_eval_extension z).symm
      _ = evalMPoly (polyMvPoly traceW) z.x z.b z.R := rfl
  have htr := actual_trace_and_recipe
  have hprefix : ([] : List Row) = ([] : List (Row × Jet)).map Prod.fst := rfl
  have hrep : PrefixRepresents z (RootQuadraticScale11.Chart.extensionRoot z) [] := by
    intro entry hempty
    simp at hempty
  have h := rows_represent_aux direction actualRows expectedRecipe.toList [] []
    htr.1
    htr.2
    expectedRecipe_wellFormed
    (by intro row hrow; exact hrow)
    hprefix hrep
  exact h


/-- Retrieve a pair using only its two projected lookups. Instantiating this
lemma does not unfold the concrete 104-row environment. -/
theorem get?_pair_of_maps {α β : Type*} {env : List (α × β)} {i : ℕ}
    {a : α} {b : β} (ha : (env.map Prod.fst)[i]? = some a)
    (hb : (env.map Prod.snd)[i]? = some b) : env[i]? = some (a,b) := by
  rw [get?_map] at ha hb
  cases he : env[i]? with
  | none => simp [he] at ha
  | some entry =>
      have hfst : entry.1 = a := by simpa only [he, Option.map_some, Option.some.injEq] using ha
      have hsnd : entry.2 = b := by simpa only [he, Option.map_some, Option.some.injEq] using hb
      rw [← hfst, ← hsnd]

theorem actual_final_pair_mem (direction : Fin 2) :
    ∃ row, row ∈ actualRows ∧ row.value = finalTriple ∧
      (row,recipeResult (RootJet11.actual direction)) ∈
        runRows (RootJet11.actual direction) actualRows expectedRecipe.toList [] := by
  rcases actual_final_row_get with ⟨row,hrow,hrowValue⟩
  let z := RootJet11.actual direction
  rcases recipeResult_get z with ⟨value,hvalue,hresult⟩
  have hlen : actualRows.length = expectedRecipe.toList.length := by
    rw [actualRows_length,expectedRecipe_length]
  let env := runRows (RootJet11.actual direction) actualRows expectedRecipe.toList []
  have hfst : env.map Prod.fst = actualRows :=
    runRows_fst_eq (RootJet11.actual direction) actualRows expectedRecipe.toList [] hlen
  have hsnd : env.map Prod.snd = recipeValues z :=
    runRows_snd_eq (RootJet11.actual direction) actualRows expectedRecipe.toList [] hlen
  have hfstGet : (env.map Prod.fst)[expectedFinalIndex]? = some row := by
    rw [hfst]
    exact hrow
  have hsndGet : (env.map Prod.snd)[expectedFinalIndex]? = some (recipeResult z) := by
    rw [hsnd,hvalue,hresult]
  have hentry : env[expectedFinalIndex]? = some (row,recipeResult z) :=
    get?_pair_of_maps hfstGet hsndGet
  exact ⟨row, memOfGetSome hrow, hrowValue, memOfGetSome hentry⟩
end DiskCovering.N11.RootDualClosureActual11
