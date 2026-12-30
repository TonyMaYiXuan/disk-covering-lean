module

public import DiskCovering.N11.Root.QuadraticTraceFiniteBase
meta import DiskCovering.N11.Root.QuadraticTraceFiniteBase
public import DiskCovering.N11.Root.QuadraticTraceGateBundle
meta import DiskCovering.N11.Root.QuadraticTraceGateBundle

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.Root.RootDualClosureActual11
open Geometry.Basic (length)
open Geometry.Circle (otherCirclePoint)


open DiskCovering.N11.Root.RootQuadraticTrace11 QuadraticTraceData.RootQuadraticTrace11
open Lower.Exact.QuadraticNorm
open Lower.Exact.QuadraticTraceCore
open Lower.Exact.DualNormClosure
open DiskCovering.N11.Root.RootQuadraticScale11
open Exact.Interval
open Exact.Root.BoundedPolynomialCircuit

theorem source_polynomial_binding :
    polyMvPoly normFamilySource = polyMvPoly normFamilyFromGroups := by
  exact polyEq_sound actual_finite_check_parts.2.2.2.2.1

theorem actual_norm_identity :
    (polyMvPoly finalTriple.A)^2 - polyMvPoly traceW*(polyMvPoly finalTriple.C)^2 =
      polyMvPoly normExtra6 * polyMvPoly normExtra22 * polyMvPoly normFamilyFromGroups := by
  have hc : cPolyEq
      (cPolySub (cPolyMul (polyCPoly finalTriple.A) (polyCPoly finalTriple.A))
        (cPolyMul (polyCPoly traceW)
          (cPolyMul (polyCPoly finalTriple.C) (polyCPoly finalTriple.C))))
      (cPolyMul (cPolyMul (polyCPoly normExtra6) (polyCPoly normExtra22))
        (polyCPoly normFamilyFromGroups)) = true := by
    simpa only [normPolynomialCheck] using actual_finite_check_parts.2.2.2.2.2
  have hm := cPolyEq_toMv hc
  simpa [polyCPoly_toMv,pow_two] using hm

theorem actual_trace_and_recipe :
    traceCheck traceW actualRows = true ∧ recipeCheck actualRows = true := by
  exact ⟨actual_finite_check_parts.1,actual_finite_check_parts.2.1⟩

theorem actual_trace_formula :
    polyMvPoly traceY = expectedY ∧ polyMvPoly traceW = expectedW := by
  have hc : cPolyEq (polyCPoly traceY) expectedYC = true ∧
      cPolyEq (polyCPoly traceW) expectedWC = true := by
    simpa only [traceFormulaCheck,Bool.and_eq_true_eq_eq_true_and_eq_true]
      using actual_finite_check_parts.2.2.1
  constructor
  · have hm := cPolyEq_toMv hc.1
    simpa only [polyCPoly_toMv,expectedYC_toMv] using hm
  · have hm := cPolyEq_toMv hc.2
    simpa only [polyCPoly_toMv,expectedWC_toMv] using hm

theorem actual_jet_norm_factor_zero (direction : Fin 2) :
    (evalMPolyOfTerms finalTriple.A (DiskCovering.N11.Root.RootJet11.actual direction).x
      (DiskCovering.N11.Root.RootJet11.actual direction).b (DiskCovering.N11.Root.RootJet11.actual direction).R)^2 -
      evalMPolyOfTerms traceW (DiskCovering.N11.Root.RootJet11.actual direction).x
        (DiskCovering.N11.Root.RootJet11.actual direction).b (DiskCovering.N11.Root.RootJet11.actual direction).R *
        (evalMPolyOfTerms finalTriple.C (DiskCovering.N11.Root.RootJet11.actual direction).x
          (DiskCovering.N11.Root.RootJet11.actual direction).b (DiskCovering.N11.Root.RootJet11.actual direction).R)^2 = 0 := by
  have hn := actual_norm_identity
  let z := DiskCovering.N11.Root.RootJet11.actual direction
  have heval := congrArg
    (fun p : MPoly => evalMPoly p z.x z.b z.R) hn
  have hfamily := evalMPoly_groups_eq_family
    DiskCovering.N11.Root.RootSubstitution11.actualGroups z.x z.b z.R
  have hfamilyZero :
      DiskCovering.N11.Root.RootSubstitution11.familyValue 0 z.x z.b z.R
        DiskCovering.N11.Root.RootSubstitution11.actualGroups = 0 := by
    simpa [z] using actualFamilyJetZero direction
  rw [hfamilyZero] at hfamily
  have hzeroTerms : evalMPolyOfTerms normFamilyFromGroups z.x z.b z.R = 0 := by
    simpa [normFamilyFromGroups] using hfamily
  have hzero : evalMPolyHom z.x z.b z.R
      (polyMvPoly normFamilyFromGroups) = 0 := by
    simpa [evalMPolyOfTerms,evalMPoly] using hzeroTerms
  simp only [evalMPoly,RingHom.map_sub,RingHom.map_mul,
    RingHom.map_pow] at heval
  rw [hzero] at heval
  simp only [mul_zero] at heval
  exact heval

theorem traceW_eval_extension (z : DiskCovering.N11.Root.RootJet11.Chart) :
    evalMPolyOfTerms traceW z.x z.b z.R =
      RootQuadraticScale11.Chart.extensionSquare z := by
  have hw := actual_trace_formula.2
  change evalMPoly (polyMvPoly traceW) z.x z.b z.R = _
  rw [hw]
  simp [evalMPoly,evalMPolyHom,expectedW,mvX,mvB,mvR,
    RootQuadraticScale11.Chart.extensionSquare]

abbrev JPoint := DiskCovering.N11.Root.RootJet11.JPoint

noncomputable def atomJetValue (z : DiskCovering.N11.Root.RootJet11.Chart) : Atom → Jet
  | .one => 1
  | .two => 2
  | .radius => z.R
  | .radiusSq => z.R^2
  | .ySq => 1-z.x^2
  | .x => z.x
  | .b => z.b
  | .q0x => z.q0.1
  | .fOverY => z.y⁻¹*z.f

theorem atomSemanticRepresents (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular) (a : Atom) :
    Lower.Exact.QuadraticTraceCore.Represents
      (RootQuadraticScale11.Chart.extensionRoot z) (atomJetValue z a)
      (evalTripleJet z (recipeAtomTriple a)) := by
  cases a with
  | one => simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
      recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
      evalPolyK,termValueK,atomPoly]
  | two => simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
      recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
      evalPolyK,termValueK,atomPoly]
  | radius => simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
      recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
      evalPolyK,termValueK,atomPoly]
  | radiusSq => simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
      recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
      evalPolyK,termValueK,atomPoly]
  | ySq => simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
      recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
      evalPolyK,termValueK,atomPoly,addPoly,negPoly,subPoly,sub_eq_add_neg]
  | x => simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
      recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
      evalPolyK,termValueK,atomPoly]
  | b => simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
      recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
      evalPolyK,termValueK,atomPoly]
  | q0x =>
      have h := RootQuadraticScale11.Chart.q0_horizontal_atom z hz
      convert h using 1; simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
        recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
        evalPolyK,termValueK,atomPoly,addPoly,negPoly,subPoly]; ring_nf
  | fOverY =>
      have h := RootQuadraticScale11.Chart.q0_vertical_atom z hz
      convert h using 1; simp [Lower.Exact.QuadraticTraceCore.Represents,atomJetValue,
        recipeAtomTriple,evalTripleJet,evalMPolyOfTerms_eq_evalPolyK,
        evalPolyK,termValueK,atomPoly,mulPoly,addPoly,negPoly,subPoly,
        DiskCovering.N11.Root.RootQuadraticScale11.toScaled,RootJet11.Chart.q0]; ring_nf

def PrefixRepresents (z : DiskCovering.N11.Root.RootJet11.Chart) (w : Jet)
    (env : List (Row × Jet)) : Prop :=
  ∀ entry ∈ env,
    Lower.Exact.QuadraticTraceCore.Represents w entry.2
      (evalTripleJet z entry.1.value)

theorem get?_map {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) :
    (xs.map f)[i]? = (xs[i]?).map f := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i <;> simp [ih]

theorem evalCoreTriple_neg (z : DiskCovering.N11.Root.RootJet11.Chart)
    (t : Lower.Exact.QuadraticTraceCore.Triple MPoly) :
    evalCoreTriple z (Lower.Exact.QuadraticTraceCore.negTriple t) =
      Lower.Exact.QuadraticTraceCore.negTriple (evalCoreTriple z t) := by
  cases t
  simp [evalCoreTriple,Lower.Exact.QuadraticTraceCore.negTriple,evalMPoly,evalMPolyHom]

theorem evalCoreTriple_add (z : DiskCovering.N11.Root.RootJet11.Chart)
    (t u : Lower.Exact.QuadraticTraceCore.Triple MPoly) :
    evalCoreTriple z (Lower.Exact.QuadraticTraceCore.addTriple t u) =
      Lower.Exact.QuadraticTraceCore.addTriple (evalCoreTriple z t) (evalCoreTriple z u) := by
  cases t; cases u
  simp [evalCoreTriple,Lower.Exact.QuadraticTraceCore.addTriple,evalMPoly,evalMPolyHom]

theorem evalCoreTriple_mul (z : DiskCovering.N11.Root.RootJet11.Chart) (W : MPoly)
    (t u : Lower.Exact.QuadraticTraceCore.Triple MPoly) :
    evalCoreTriple z (Lower.Exact.QuadraticTraceCore.mulTriple W t u) =
      Lower.Exact.QuadraticTraceCore.mulTriple (evalMPoly W z.x z.b z.R)
        (evalCoreTriple z t) (evalCoreTriple z u) := by
  cases t; cases u
  simp [evalCoreTriple,Lower.Exact.QuadraticTraceCore.mulTriple,evalMPoly,evalMPolyHom]

theorem evalCoreTriple_inverse (z : DiskCovering.N11.Root.RootJet11.Chart) (W : MPoly)
    (t : Lower.Exact.QuadraticTraceCore.Triple MPoly) :
    evalCoreTriple z (Lower.Exact.QuadraticTraceCore.inverseTriple W t) =
      Lower.Exact.QuadraticTraceCore.inverseTriple (evalMPoly W z.x z.b z.R)
        (evalCoreTriple z t) := by
  cases t
  simp [evalCoreTriple,Lower.Exact.QuadraticTraceCore.inverseTriple,evalMPoly,evalMPolyHom]

theorem tripleEq_sound {p q : Triple} (h : tripleEq p q = true) :
    tripleMvPoly p = tripleMvPoly q := by
  exact DiskCovering.N11.Root.RootQuadraticTrace11.tripleEq_sound h

theorem evalTripleJet_eq_of_mvEq (z : DiskCovering.N11.Root.RootJet11.Chart) {p q : Triple}
    (h : tripleMvPoly p = tripleMvPoly q) :
    evalTripleJet z p = evalTripleJet z q := by
  have hA := congrArg (fun t : Lower.Exact.QuadraticTraceCore.Triple MPoly => t.A) h
  have hC := congrArg (fun t : Lower.Exact.QuadraticTraceCore.Triple MPoly => t.C) h
  have hD := congrArg (fun t : Lower.Exact.QuadraticTraceCore.Triple MPoly => t.D) h
  cases p with
  | mk pA pC pD =>
    cases q with
    | mk qA qC qD =>
      simp only [tripleMvPoly] at hA hC hD
      simp [evalTripleJet, evalMPolyOfTerms, evalMPoly, evalMPolyHom, hA, hC, hD]

theorem evalCoreTriple_terms (z : DiskCovering.N11.Root.RootJet11.Chart) (p : Triple) :
    evalCoreTriple z (tripleMvPoly p) = evalTripleJet z p := rfl

theorem actualEval_fst (p : Poly) (direction : Fin 2) :
    (evalMPolyOfTerms p (DiskCovering.N11.Root.RootJet11.actual direction).x
      (DiskCovering.N11.Root.RootJet11.actual direction).b (DiskCovering.N11.Root.RootJet11.actual direction).R).fst =
      evalReal p candidateParameters.x candidateParameters.b candidateParameters.R := by
  rw [evalMPolyOfTerms_fst]
  simp [DiskCovering.N11.Root.RootJet11.actual, Lower.Exact.DualNormClosure.seed]

theorem evalCoreTriple_factor (z : DiskCovering.N11.Root.RootJet11.Chart) (g : Poly) (t : Triple) :
    evalCoreTriple z (multiplyFactor g t) =
      ⟨evalMPolyOfTerms g z.x z.b z.R * evalMPolyOfTerms t.A z.x z.b z.R,
        evalMPolyOfTerms g z.x z.b z.R * evalMPolyOfTerms t.C z.x z.b z.R,
        evalMPolyOfTerms g z.x z.b z.R * evalMPolyOfTerms t.D z.x z.b z.R⟩ := by
  simp [evalCoreTriple,multiplyFactor,evalMPolyOfTerms,evalMPoly,evalMPolyHom]

theorem rowArithmeticCheck_unwrap (z : DiskCovering.N11.Root.RootJet11.Chart) (W : Poly)
    (prior : List Row) (row : Row)
    (h : rowArithmeticCheck W prior row = true) :
    ∃ raw, rawOfRow W prior row = some raw ∧
      evalCoreTriple z raw =
        ⟨evalMPolyOfTerms row.factor z.x z.b z.R * (evalTripleJet z row.value).A,
          evalMPolyOfTerms row.factor z.x z.b z.R * (evalTripleJet z row.value).C,
          evalMPolyOfTerms row.factor z.x z.b z.R * (evalTripleJet z row.value).D⟩ := by
  unfold rowArithmeticCheck at h
  cases hc : rawOfRowC W prior row with
  | none => simp [hc] at h
  | some rawC =>
      have heqC : cTripleEq rawC (multiplyFactorC row.factor row.value) = true := by
        simpa [hc] using h
      let raw := cTripleToMv rawC
      have hm : raw = multiplyFactor row.factor row.value := by
        have hmap := cTripleEq_toMv heqC
        simpa [raw,cTripleToMv_multiplyFactor] using hmap
      have hr : rawOfRow W prior row = some raw := by
        have hbridge := rawOfRowC_toMv W prior row
        rw [hc] at hbridge
        simpa [raw] using hbridge.symm
      refine ⟨raw,hr,?_⟩
      rw [hm]
      exact evalCoreTriple_factor z row.factor row.value

theorem rowRecipe_fields {row : Row} {step : RecipeStep}
    (h : rowRecipeMatches row step = true) : row.op = step.op ∧ row.inputs = step.inputs := by
  unfold rowRecipeMatches at h
  simp only [Bool.and_eq_true_eq_eq_true_and_eq_true,and_assoc,
    decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1⟩

theorem getEntryOfFst {env : List (Row × Jet)} {i : ℕ} {r : Row}
    (h : (env.map Prod.fst)[i]? = some r) :
    ∃ v, env[i]? = some (r,v) := by
  rw [get?_map] at h
  cases he : env[i]? with
  | none => simp [he] at h
  | some e =>
      cases e with
      | mk a v =>
          simp [he] at h
          subst a
          exact ⟨v,rfl⟩

theorem memOfGetSome {α : Type*} {xs : List α} {i : ℕ} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      cases i with
      | zero => simp at h; subst a; simp
      | succ i =>
          have h' : xs[i]? = some a := by simpa using h
          exact List.mem_cons_of_mem _ (ih h')

theorem get?_some_of_lt {α : Type*} {xs : List α} {i : ℕ}
    (h : i < xs.length) : ∃ a, xs[i]? = some a := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      cases i with
      | zero => exact ⟨x,by simp⟩
      | succ i =>
          have hi : i < xs.length := by simpa using h
          obtain ⟨a,ha⟩ := ih hi
          exact ⟨a,by simpa using ha⟩

theorem actualRows_length : actualRows.length = 104 := by
  native_decide


theorem expectedRecipe_length : expectedRecipe.toList.length = 104 := by
  native_decide


theorem expectedFinalIndex_eq_103 : expectedFinalIndex = 103 := by
  native_decide


theorem actual_final_row_get :
    ∃ row, actualRows[expectedFinalIndex]? = some row ∧ row.value = finalTriple := by
  have hindex : expectedFinalIndex < actualRows.length := by
    rw [expectedFinalIndex_eq_103,actualRows_length]
    decide
  obtain ⟨row,hrow⟩ := get?_some_of_lt hindex
  have hrow103 : actualRows[103]? = some row := by
    simpa only [expectedFinalIndex_eq_103] using hrow
  refine ⟨row, by simpa only [expectedFinalIndex_eq_103] using hrow, ?_⟩
  change row.value = ((actualRows[103]?).map Row.value).getD ⟨[],[],[]⟩
  simp [hrow103]

theorem input_semantics (z : DiskCovering.N11.Root.RootJet11.Chart) (w : Jet)
    (prior : List Row) (env : List (Row × Jet))
    (hprefix : prior = env.map Prod.fst)
    (hrep : PrefixRepresents z w env) (i : ℕ) (row : Row)
    (hrow : prior[i]? = some row) :
    ∃ value, env[i]? = some (row,value) ∧
      Lower.Exact.QuadraticTraceCore.Represents w value (evalTripleJet z row.value) ∧
      (env.map Prod.snd)[i]? = some value := by
  have hfst : (env.map Prod.fst)[i]? = some row := by
    rw [← hprefix]
    exact hrow
  obtain ⟨value,hentry⟩ := getEntryOfFst hfst
  refine ⟨value,hentry,?_,?_⟩
  · exact hrep (row,value) (memOfGetSome hentry)
  · rw [get?_map,hentry]
    rfl

noncomputable def recipeStepValue (z : DiskCovering.N11.Root.RootJet11.Chart) (values : List Jet)
    (s : RecipeStep) : Jet :=
  let get (i : ℕ) := (values[i]?).getD 0
  match s.op, s.atom, s.inputs with
  | .atom, some a, [] => atomJetValue z a
  | .neg, _, [i] => -(get i)
  | .add, _, [i,j] => get i + get j
  | .mul, _, [i,j] => get i * get j
  | .inverse, _, [i] => (get i)⁻¹
  | _, _, _ => 0

noncomputable def runRecipeSteps (z : DiskCovering.N11.Root.RootJet11.Chart) : List RecipeStep → List Jet → List Jet
  | [], values => values
  | step :: rest, values =>
      runRecipeSteps z rest (values ++ [recipeStepValue z values step])

noncomputable def runRows (z : DiskCovering.N11.Root.RootJet11.Chart) : List Row → List RecipeStep →
    List (Row × Jet) → List (Row × Jet)
  | [], [], env => env
  | row :: rows, step :: steps, env =>
      runRows z rows steps (env ++ [(row,recipeStepValue z (env.map Prod.snd) step)])
  | _, _, env => env

theorem runRows_fst_eq (z : DiskCovering.N11.Root.RootJet11.Chart) :
    ∀ (rows : List Row) (steps : List RecipeStep) (env : List (Row × Jet)),
      rows.length = steps.length →
      (runRows z rows steps env).map Prod.fst = env.map Prod.fst ++ rows := by
  intro rows
  induction rows with
  | nil =>
      intro steps env h
      cases steps <;> simp [runRows] at h ⊢
  | cons row rows ih =>
      intro steps env h
      cases steps with
      | nil => simp at h
      | cons step steps =>
          have ht : rows.length = steps.length := Nat.succ.inj h
          simp only [runRows]
          rw [ih steps (env ++ [(row,recipeStepValue z (env.map Prod.snd) step)]) ht]
          simp [List.map_append,List.append_assoc]

theorem runRows_snd_eq (z : DiskCovering.N11.Root.RootJet11.Chart) :
    ∀ (rows : List Row) (steps : List RecipeStep) (env : List (Row × Jet)),
      rows.length = steps.length →
      (runRows z rows steps env).map Prod.snd =
        runRecipeSteps z steps (env.map Prod.snd) := by
  intro rows
  induction rows with
  | nil =>
      intro steps env h
      cases steps <;> simp [runRows,runRecipeSteps] at h ⊢
  | cons row rows ih =>
      intro steps env h
      cases steps with
      | nil => simp at h
      | cons step steps =>
          have ht : rows.length = steps.length := Nat.succ.inj h
          simp only [runRows]
          rw [ih steps (env ++ [(row,recipeStepValue z (env.map Prod.snd) step)]) ht]
          simp [runRecipeSteps,List.map_append]

theorem runRecipeSteps_length (z : DiskCovering.N11.Root.RootJet11.Chart) :
    ∀ (steps : List RecipeStep) (values : List Jet),
      (runRecipeSteps z steps values).length = values.length + steps.length := by
  intro steps
  induction steps with
  | nil => intro values; simp [runRecipeSteps]
  | cons step steps ih =>
      intro values
      rw [runRecipeSteps,ih (values ++ [recipeStepValue z values step])]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

noncomputable def recipeValues (z : DiskCovering.N11.Root.RootJet11.Chart) : List Jet :=
  runRecipeSteps z expectedRecipe.toList []

noncomputable def recipeResult (z : DiskCovering.N11.Root.RootJet11.Chart) : Jet :=
  (recipeValues z)[expectedFinalIndex]?.getD 0

/-- The 104 recipe steps with `atomTriple` erased.  Only `op`, `inputs` and
`atom` affect `recipeStepValue`; materializing them keeps the evaluation from
unfolding the `RecipeM`/`StateM` builder in the closure proof. -/
def expectedRecipeOps : Array RecipeStep :=
#[
  ⟨.atom, [], some .one, none⟩,
  ⟨.atom, [], some .two, none⟩,
  ⟨.atom, [], some .radius, none⟩,
  ⟨.atom, [], some .radiusSq, none⟩,
  ⟨.atom, [], some .ySq, none⟩,
  ⟨.atom, [], some .x, none⟩,
  ⟨.atom, [], some .q0x, none⟩,
  ⟨.atom, [], some .fOverY, none⟩,
  ⟨.neg, [0], none, none⟩,
  ⟨.neg, [5], none, none⟩,
  ⟨.add, [6, 9], none, none⟩,
  ⟨.neg, [8], none, none⟩,
  ⟨.add, [7, 11], none, none⟩,
  ⟨.neg, [5], none, none⟩,
  ⟨.add, [6, 13], none, none⟩,
  ⟨.neg, [8], none, none⟩,
  ⟨.add, [7, 15], none, none⟩,
  ⟨.add, [3, 0], none, none⟩,
  ⟨.mul, [6, 5], none, none⟩,
  ⟨.mul, [7, 8], none, none⟩,
  ⟨.mul, [4, 19], none, none⟩,
  ⟨.add, [18, 20], none, none⟩,
  ⟨.mul, [1, 21], none, none⟩,
  ⟨.neg, [22], none, none⟩,
  ⟨.add, [17, 23], none, none⟩,
  ⟨.neg, [0], none, none⟩,
  ⟨.add, [3, 25], none, none⟩,
  ⟨.inverse, [24], none, none⟩,
  ⟨.mul, [26, 27], none, none⟩,
  ⟨.mul, [28, 14], none, none⟩,
  ⟨.neg, [5], none, none⟩,
  ⟨.add, [29, 30], none, none⟩,
  ⟨.mul, [28, 16], none, none⟩,
  ⟨.neg, [8], none, none⟩,
  ⟨.add, [32, 33], none, none⟩,
  ⟨.neg, [31], none, none⟩,
  ⟨.add, [10, 35], none, none⟩,
  ⟨.neg, [34], none, none⟩,
  ⟨.add, [12, 37], none, none⟩,
  ⟨.neg, [38], none, none⟩,
  ⟨.neg, [5], none, none⟩,
  ⟨.add, [31, 40], none, none⟩,
  ⟨.neg, [0], none, none⟩,
  ⟨.add, [34, 42], none, none⟩,
  ⟨.add, [3, 0], none, none⟩,
  ⟨.mul, [31, 5], none, none⟩,
  ⟨.mul, [34, 0], none, none⟩,
  ⟨.mul, [4, 46], none, none⟩,
  ⟨.add, [45, 47], none, none⟩,
  ⟨.mul, [1, 48], none, none⟩,
  ⟨.neg, [49], none, none⟩,
  ⟨.add, [44, 50], none, none⟩,
  ⟨.neg, [0], none, none⟩,
  ⟨.add, [3, 52], none, none⟩,
  ⟨.inverse, [51], none, none⟩,
  ⟨.mul, [53, 54], none, none⟩,
  ⟨.mul, [55, 41], none, none⟩,
  ⟨.neg, [5], none, none⟩,
  ⟨.add, [56, 57], none, none⟩,
  ⟨.mul, [55, 43], none, none⟩,
  ⟨.neg, [0], none, none⟩,
  ⟨.add, [59, 60], none, none⟩,
  ⟨.neg, [36], none, none⟩,
  ⟨.add, [58, 62], none, none⟩,
  ⟨.neg, [39], none, none⟩,
  ⟨.add, [61, 64], none, none⟩,
  ⟨.add, [3, 0], none, none⟩,
  ⟨.mul, [58, 36], none, none⟩,
  ⟨.mul, [61, 39], none, none⟩,
  ⟨.mul, [4, 68], none, none⟩,
  ⟨.add, [67, 69], none, none⟩,
  ⟨.mul, [1, 70], none, none⟩,
  ⟨.neg, [71], none, none⟩,
  ⟨.add, [66, 72], none, none⟩,
  ⟨.neg, [0], none, none⟩,
  ⟨.add, [3, 74], none, none⟩,
  ⟨.inverse, [73], none, none⟩,
  ⟨.mul, [75, 76], none, none⟩,
  ⟨.mul, [77, 63], none, none⟩,
  ⟨.neg, [36], none, none⟩,
  ⟨.add, [78, 79], none, none⟩,
  ⟨.mul, [77, 65], none, none⟩,
  ⟨.neg, [39], none, none⟩,
  ⟨.add, [81, 82], none, none⟩,
  ⟨.atom, [], some .b, none⟩,
  ⟨.mul, [1, 5], none, none⟩,
  ⟨.neg, [85], none, none⟩,
  ⟨.add, [84, 86], none, none⟩,
  ⟨.mul, [1, 36], none, none⟩,
  ⟨.neg, [88], none, none⟩,
  ⟨.add, [87, 89], none, none⟩,
  ⟨.neg, [0], none, none⟩,
  ⟨.add, [90, 91], none, none⟩,
  ⟨.mul, [2, 92], none, none⟩,
  ⟨.neg, [93], none, none⟩,
  ⟨.add, [0, 94], none, none⟩,
  ⟨.mul, [1, 95], none, none⟩,
  ⟨.mul, [96, 80], none, none⟩,
  ⟨.mul, [92, 92], none, none⟩,
  ⟨.add, [98, 3], none, none⟩,
  ⟨.neg, [1], none, none⟩,
  ⟨.add, [99, 100], none, none⟩,
  ⟨.mul, [2, 101], none, none⟩,
  ⟨.add, [97, 102], none, none⟩
]

theorem expectedRecipeOps_eq :
    expectedRecipe.map (fun s => { s with atomTriple := none }) = expectedRecipeOps := by
  native_decide

theorem runRecipeSteps_atomTriple_irrel (z : DiskCovering.N11.Root.RootJet11.Chart) :
    ∀ (steps : List RecipeStep) (values : List Jet),
      runRecipeSteps z (steps.map (fun s => { s with atomTriple := none })) values =
        runRecipeSteps z steps values := by
  intro steps
  induction steps with
  | nil => intro values; rfl
  | cons s ss ih =>
      intro values
      simp [runRecipeSteps, recipeStepValue, ih]

theorem recipeValues_eq_ops (z : DiskCovering.N11.Root.RootJet11.Chart) :
    recipeValues z = runRecipeSteps z expectedRecipeOps.toList [] := by
  unfold recipeValues
  have hmap : expectedRecipe.toList.map (fun s => { s with atomTriple := none }) =
      expectedRecipeOps.toList := by
    rw [← Array.toList_map, expectedRecipeOps_eq]
  rw [← hmap]
  exact runRecipeSteps_atomTriple_irrel z expectedRecipe.toList []

theorem recipeValues_length (z : DiskCovering.N11.Root.RootJet11.Chart) :
    (recipeValues z).length = expectedRecipe.toList.length := by
  simp [recipeValues,runRecipeSteps_length]

theorem recipeResult_get (z : DiskCovering.N11.Root.RootJet11.Chart) :
    ∃ value, (recipeValues z)[expectedFinalIndex]? = some value ∧
      recipeResult z = value := by
  have hindex : expectedFinalIndex < (recipeValues z).length := by
    rw [recipeValues_length,expectedRecipe_length,expectedFinalIndex_eq_103]
    decide
  obtain ⟨value,hvalue⟩ := get?_some_of_lt hindex
  exact ⟨value,hvalue,by simp [recipeResult,hvalue]⟩

def scaledSub (p q : JPoint) : JPoint :=
  (p.1-q.1,p.2-q.2)

def scaledDot (Y : Jet) (p q : JPoint) : Jet := p.1*q.1+Y*(p.2*q.2)

noncomputable def scaledReflect (z : DiskCovering.N11.Root.RootJet11.Chart) (p u : JPoint) : JPoint :=
  let k := (z.R^2-1)*(z.R^2+1-2*scaledDot (1-z.x^2) p u)⁻¹
  (k*(p.1-u.1)-u.1,k*(p.2-u.2)-u.2)

noncomputable def scaledQ0 (z : DiskCovering.N11.Root.RootJet11.Chart) : JPoint := (z.q0.1,z.y⁻¹*z.f)
def scaledDown (z : DiskCovering.N11.Root.RootJet11.Chart) : JPoint := (z.x,-1)
def scaledUp (z : DiskCovering.N11.Root.RootJet11.Chart) : JPoint := (z.x,1)
noncomputable def scaledC3 (z : DiskCovering.N11.Root.RootJet11.Chart) : JPoint := scaledSub (scaledQ0 z) (scaledDown z)
noncomputable def scaledQ1 (z : DiskCovering.N11.Root.RootJet11.Chart) : JPoint := scaledReflect z (scaledQ0 z) (scaledDown z)
noncomputable def scaledH (z : DiskCovering.N11.Root.RootJet11.Chart) : Jet := (scaledC3 z).1-(scaledQ1 z).1
noncomputable def scaledD (z : DiskCovering.N11.Root.RootJet11.Chart) : Jet := (scaledQ1 z).2-(scaledC3 z).2
noncomputable def scaledULast (z : DiskCovering.N11.Root.RootJet11.Chart) : JPoint := (scaledH z,scaledD z)
noncomputable def scaledQ2 (z : DiskCovering.N11.Root.RootJet11.Chart) : JPoint := scaledReflect z (scaledQ1 z) (scaledUp z)
noncomputable def scaledQ3 (z : DiskCovering.N11.Root.RootJet11.Chart) : JPoint := scaledReflect z (scaledQ2 z) (scaledULast z)
noncomputable def scaledLeft (z : DiskCovering.N11.Root.RootJet11.Chart) : Jet := z.b-2*z.x-2*scaledH z-1
noncomputable def scaledClosure (z : DiskCovering.N11.Root.RootJet11.Chart) : Jet :=
  2*(1-z.R*scaledLeft z)*(scaledQ3 z).1+
    z.R*((scaledLeft z)^2+z.R^2-2)

/-- A concrete value trace is checked one operation at a time. Arithmetic
values stay named while the list structure and indices are reduced. -/
def RecipeValuesMatch (z : DiskCovering.N11.Root.RootJet11.Chart) :
    List RecipeStep → List Jet → List Jet → Prop
  | [], _, [] => True
  | s :: ss, priorValues, v :: vs =>
      recipeStepValue z priorValues s = v ∧
        RecipeValuesMatch z ss (priorValues ++ [v]) vs
  | _, _, _ => False

theorem runRecipeSteps_of_match (z : DiskCovering.N11.Root.RootJet11.Chart) :
    ∀ (steps : List RecipeStep) (priorValues values : List Jet),
      RecipeValuesMatch z steps priorValues values →
        runRecipeSteps z steps priorValues = priorValues ++ values := by
  intro steps
  induction steps with
  | nil =>
      intro priorValues values h
      cases values with
      | nil => simp [runRecipeSteps]
      | cons v vs => simp [RecipeValuesMatch] at h
  | cons s ss ih =>
      intro priorValues values h
      cases values with
      | nil => simp [RecipeValuesMatch] at h
      | cons v vs =>
          obtain ⟨hv, ht⟩ := h
          rw [runRecipeSteps, hv, ih (priorValues ++ [v]) vs ht]
          simp only [List.append_assoc, List.cons_append, List.nil_append]

noncomputable def scaledReflectFactor (z : DiskCovering.N11.Root.RootJet11.Chart) (p u : JPoint) : Jet :=
  (z.R^2-1)*(z.R^2+1-2*scaledDot (1-z.x^2) p u)⁻¹

/-- The same 104 register values, retaining the geometric subexpressions. -/
noncomputable def scaledRecipeValues (z : DiskCovering.N11.Root.RootJet11.Chart) : List Jet :=
  [
    1,
    2,
    z.R,
    z.R^2,
    1-z.x^2,
    z.x,
    (scaledQ0 z).1,
    (scaledQ0 z).2,
    -1,
    -(z.x),
    (scaledC3 z).1,
    1,
    (scaledC3 z).2,
    -(z.x),
    (scaledC3 z).1,
    1,
    (scaledC3 z).2,
    (z.R^2)+(1),
    ((scaledQ0 z).1)*(z.x),
    ((scaledQ0 z).2)*(-1),
    (1-z.x^2)*(((scaledQ0 z).2)*(-1)),
    scaledDot (1-z.x^2) (scaledQ0 z) (scaledDown z),
    (2)*(scaledDot (1-z.x^2) (scaledQ0 z) (scaledDown z)),
    -((2)*(scaledDot (1-z.x^2) (scaledQ0 z) (scaledDown z))),
    z.R^2+1-2*scaledDot (1-z.x^2) (scaledQ0 z) (scaledDown z),
    -(1),
    z.R^2-1,
    (z.R^2+1-2*scaledDot (1-z.x^2) (scaledQ0 z) (scaledDown z))⁻¹,
    scaledReflectFactor z (scaledQ0 z) (scaledDown z),
    (scaledReflectFactor z (scaledQ0 z) (scaledDown z))*((scaledC3 z).1),
    -(z.x),
    (scaledQ1 z).1,
    (scaledReflectFactor z (scaledQ0 z) (scaledDown z))*((scaledC3 z).2),
    -(-1),
    (scaledQ1 z).2,
    -((scaledQ1 z).1),
    scaledH z,
    -((scaledQ1 z).2),
    ((scaledC3 z).2)+(-((scaledQ1 z).2)),
    scaledD z,
    -(z.x),
    (scaledQ1 z).1-z.x,
    -(1),
    (scaledQ1 z).2-1,
    (z.R^2)+(1),
    ((scaledQ1 z).1)*(z.x),
    ((scaledQ1 z).2)*(1),
    (1-z.x^2)*(((scaledQ1 z).2)*(1)),
    scaledDot (1-z.x^2) (scaledQ1 z) (scaledUp z),
    (2)*(scaledDot (1-z.x^2) (scaledQ1 z) (scaledUp z)),
    -((2)*(scaledDot (1-z.x^2) (scaledQ1 z) (scaledUp z))),
    z.R^2+1-2*scaledDot (1-z.x^2) (scaledQ1 z) (scaledUp z),
    -(1),
    z.R^2-1,
    (z.R^2+1-2*scaledDot (1-z.x^2) (scaledQ1 z) (scaledUp z))⁻¹,
    scaledReflectFactor z (scaledQ1 z) (scaledUp z),
    (scaledReflectFactor z (scaledQ1 z) (scaledUp z))*((scaledQ1 z).1-z.x),
    -(z.x),
    (scaledQ2 z).1,
    (scaledReflectFactor z (scaledQ1 z) (scaledUp z))*((scaledQ1 z).2-1),
    -(1),
    (scaledQ2 z).2,
    -(scaledH z),
    (scaledQ2 z).1-scaledH z,
    -(scaledD z),
    (scaledQ2 z).2-scaledD z,
    (z.R^2)+(1),
    ((scaledQ2 z).1)*(scaledH z),
    ((scaledQ2 z).2)*(scaledD z),
    (1-z.x^2)*(((scaledQ2 z).2)*(scaledD z)),
    scaledDot (1-z.x^2) (scaledQ2 z) (scaledULast z),
    (2)*(scaledDot (1-z.x^2) (scaledQ2 z) (scaledULast z)),
    -((2)*(scaledDot (1-z.x^2) (scaledQ2 z) (scaledULast z))),
    z.R^2+1-2*scaledDot (1-z.x^2) (scaledQ2 z) (scaledULast z),
    -(1),
    z.R^2-1,
    (z.R^2+1-2*scaledDot (1-z.x^2) (scaledQ2 z) (scaledULast z))⁻¹,
    scaledReflectFactor z (scaledQ2 z) (scaledULast z),
    (scaledReflectFactor z (scaledQ2 z) (scaledULast z))*((scaledQ2 z).1-scaledH z),
    -(scaledH z),
    (scaledQ3 z).1,
    (scaledReflectFactor z (scaledQ2 z) (scaledULast z))*((scaledQ2 z).2-scaledD z),
    -(scaledD z),
    (scaledQ3 z).2,
    z.b,
    (2)*(z.x),
    -((2)*(z.x)),
    z.b-2*z.x,
    (2)*(scaledH z),
    -((2)*(scaledH z)),
    z.b-2*z.x-2*scaledH z,
    -(1),
    scaledLeft z,
    (z.R)*(scaledLeft z),
    -((z.R)*(scaledLeft z)),
    1-z.R*scaledLeft z,
    (2)*(1-z.R*scaledLeft z),
    ((2)*(1-z.R*scaledLeft z))*((scaledQ3 z).1),
    (scaledLeft z)^2,
    ((scaledLeft z)^2)+(z.R^2),
    -(2),
    (scaledLeft z)^2+z.R^2-2,
    (z.R)*((scaledLeft z)^2+z.R^2-2),
    scaledClosure z]

theorem scaledRecipeValues_match (z : DiskCovering.N11.Root.RootJet11.Chart) :
    RecipeValuesMatch z expectedRecipeOps.toList [] (scaledRecipeValues z) := by
  dsimp only [expectedRecipeOps, scaledRecipeValues, RecipeValuesMatch,
    recipeStepValue, atomJetValue, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · rfl -- register 0
  · rfl -- register 1
  · rfl -- register 2
  · rfl -- register 3
  · rfl -- register 4
  · rfl -- register 5
  · simp only [scaledQ0] -- register 6
  · simp only [scaledQ0] -- register 7
  · rfl -- register 8
  · rfl -- register 9
  · simp only [scaledC3, scaledSub, scaledDown, sub_eq_add_neg] -- register 10
  · simp only [neg_neg] -- register 11
  · simp only [scaledC3, scaledSub, scaledDown, sub_eq_add_neg, neg_neg] -- register 12
  · rfl -- register 13
  · simp only [scaledC3, scaledSub, scaledDown, sub_eq_add_neg] -- register 14
  · simp only [neg_neg] -- register 15
  · simp only [scaledC3, scaledSub, scaledDown, sub_eq_add_neg, neg_neg] -- register 16
  · rfl -- register 17
  · rfl -- register 18
  · rfl -- register 19
  · rfl -- register 20
  · simp only [scaledDot, scaledDown] -- register 21
  · rfl -- register 22
  · rfl -- register 23
  · simp only [sub_eq_add_neg] -- register 24
  · rfl -- register 25
  · simp only [sub_eq_add_neg] -- register 26
  · rfl -- register 27
  · simp only [scaledReflectFactor, sub_eq_add_neg] -- register 28
  · rfl -- register 29
  · rfl -- register 30
  · simp only [scaledQ1, scaledReflect, scaledReflectFactor, scaledC3, scaledSub, scaledDown, sub_eq_add_neg] -- register 31
  · rfl -- register 32
  · rfl -- register 33
  · simp only [scaledQ1, scaledReflect, scaledReflectFactor, scaledC3, scaledSub, scaledDown, sub_eq_add_neg, neg_neg] -- register 34
  · rfl -- register 35
  · simp only [scaledH, sub_eq_add_neg] -- register 36
  · rfl -- register 37
  · rfl -- register 38
  · simp only [scaledD, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] -- register 39
  · rfl -- register 40
  · simp only [sub_eq_add_neg] -- register 41
  · rfl -- register 42
  · simp only [sub_eq_add_neg] -- register 43
  · rfl -- register 44
  · rfl -- register 45
  · rfl -- register 46
  · rfl -- register 47
  · simp only [scaledDot, scaledUp] -- register 48
  · rfl -- register 49
  · rfl -- register 50
  · simp only [sub_eq_add_neg] -- register 51
  · rfl -- register 52
  · simp only [sub_eq_add_neg] -- register 53
  · rfl -- register 54
  · simp only [scaledReflectFactor, sub_eq_add_neg] -- register 55
  · rfl -- register 56
  · rfl -- register 57
  · simp only [scaledQ2, scaledReflect, scaledReflectFactor, scaledUp, sub_eq_add_neg] -- register 58
  · rfl -- register 59
  · rfl -- register 60
  · simp only [scaledQ2, scaledReflect, scaledReflectFactor, scaledUp, sub_eq_add_neg] -- register 61
  · rfl -- register 62
  · simp only [sub_eq_add_neg] -- register 63
  · rfl -- register 64
  · simp only [sub_eq_add_neg] -- register 65
  · rfl -- register 66
  · rfl -- register 67
  · rfl -- register 68
  · rfl -- register 69
  · simp only [scaledDot, scaledULast] -- register 70
  · rfl -- register 71
  · rfl -- register 72
  · simp only [sub_eq_add_neg] -- register 73
  · rfl -- register 74
  · simp only [sub_eq_add_neg] -- register 75
  · rfl -- register 76
  · simp only [scaledReflectFactor, sub_eq_add_neg] -- register 77
  · rfl -- register 78
  · rfl -- register 79
  · simp only [scaledQ3, scaledReflect, scaledReflectFactor, scaledULast, sub_eq_add_neg] -- register 80
  · rfl -- register 81
  · rfl -- register 82
  · simp only [scaledQ3, scaledReflect, scaledReflectFactor, scaledULast, sub_eq_add_neg] -- register 83
  · rfl -- register 84
  · rfl -- register 85
  · rfl -- register 86
  · simp only [sub_eq_add_neg] -- register 87
  · rfl -- register 88
  · rfl -- register 89
  · simp only [sub_eq_add_neg] -- register 90
  · rfl -- register 91
  · simp only [scaledLeft, sub_eq_add_neg] -- register 92
  · rfl -- register 93
  · rfl -- register 94
  · simp only [sub_eq_add_neg] -- register 95
  · rfl -- register 96
  · rfl -- register 97
  · simp only [pow_two] -- register 98
  · rfl -- register 99
  · rfl -- register 100
  · simp only [sub_eq_add_neg] -- register 101
  · rfl -- register 102
  · simp only [scaledClosure, sub_eq_add_neg] -- register 103

theorem recipeValues_eq_scaledRecipeValues (z : DiskCovering.N11.Root.RootJet11.Chart) :
    recipeValues z = scaledRecipeValues z := by
  rw [recipeValues_eq_ops]
  simpa only [List.nil_append] using
    runRecipeSteps_of_match z expectedRecipeOps.toList [] (scaledRecipeValues z)
      (scaledRecipeValues_match z)

theorem recipeResult_eq_scaledClosure (z : DiskCovering.N11.Root.RootJet11.Chart) :
    recipeResult z = scaledClosure z := by
  rw [recipeResult, recipeValues_eq_scaledRecipeValues, expectedFinalIndex_eq_103]
  rfl

theorem scaledClosure_eq_chartClosure (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular) :
    scaledClosure z = z.closure := by
  have hQ0 : scaledQ0 z = toScaled z.y⁻¹ z.q0 := by
    apply Prod.ext <;> rfl
  have hDown : scaledDown z = toScaled z.y⁻¹ z.uMinus := by
    simpa [scaledDown] using (RootQuadraticScale11.Chart.up_down_atoms z hz).1.symm
  have hUp : scaledUp z = toScaled z.y⁻¹ z.uPlus := by
    simpa [scaledUp] using (RootQuadraticScale11.Chart.up_down_atoms z hz).2.symm
  have hC3 : scaledC3 z = toScaled z.y⁻¹ z.c3 := by
    rw [scaledC3,hQ0,hDown]
    change Lower.Exact.QuadraticContact.sub (toScaled z.y⁻¹ z.q0)
      (toScaled z.y⁻¹ z.uMinus) = _
    rw [← DiskCovering.N11.Root.RootQuadraticScale11.toScaled_sub]
    rfl
  have hQ1 : scaledQ1 z = toScaled z.y⁻¹ z.q1 := by
    have hr := RootQuadraticScale11.Chart.reflected_point_binding z hz z.q0 z.uMinus
    have hrEq : toScaled z.y⁻¹ z.q1 =
        scaledReflect z (toScaled z.y⁻¹ z.q0) (toScaled z.y⁻¹ z.uMinus) := by
      simpa [RootJet11.Chart.q1,DiskCovering.N11.Root.RootJet11.otherCirclePoint,scaledReflect,scaledDot,
        DiskCovering.N11.Root.RootQuadraticScale11.weightedDot,Lower.Exact.QuadraticContact.sub,Lower.Exact.QuadraticContact.scale,mul_assoc] using hr
    calc
      scaledQ1 z = scaledReflect z (scaledQ0 z) (scaledDown z) := rfl
      _ = toScaled z.y⁻¹ z.q1 := by rw [hQ0,hDown]; exact hrEq.symm
  have hH : scaledH z = z.h := by
    simp [scaledH,hC3,hQ1,DiskCovering.N11.Root.RootQuadraticScale11.toScaled,RootJet11.Chart.h]
  have hD : scaledD z = z.y⁻¹*z.d := by
    simp [scaledD,hC3,hQ1,DiskCovering.N11.Root.RootQuadraticScale11.toScaled,RootJet11.Chart.d]
    ring
  have hULast : scaledULast z = toScaled z.y⁻¹ z.uLast := by
    rw [scaledULast,hH,hD]
    rfl
  have hQ2 : scaledQ2 z = toScaled z.y⁻¹ z.q2 := by
    have hr := RootQuadraticScale11.Chart.reflected_point_binding z hz z.q1 z.uPlus
    have hrEq : toScaled z.y⁻¹ z.q2 =
        scaledReflect z (toScaled z.y⁻¹ z.q1) (toScaled z.y⁻¹ z.uPlus) := by
      simpa [RootJet11.Chart.q2,DiskCovering.N11.Root.RootJet11.otherCirclePoint,scaledReflect,scaledDot,
        DiskCovering.N11.Root.RootQuadraticScale11.weightedDot,Lower.Exact.QuadraticContact.sub,Lower.Exact.QuadraticContact.scale,mul_assoc] using hr
    calc
      scaledQ2 z = scaledReflect z (scaledQ1 z) (scaledUp z) := rfl
      _ = toScaled z.y⁻¹ z.q2 := by rw [hQ1,hUp]; exact hrEq.symm
  have hQ3 : scaledQ3 z = toScaled z.y⁻¹ z.q3 := by
    have hr := RootQuadraticScale11.Chart.reflected_point_binding z hz z.q2 z.uLast
    have hrEq : toScaled z.y⁻¹ z.q3 =
        scaledReflect z (toScaled z.y⁻¹ z.q2) (toScaled z.y⁻¹ z.uLast) := by
      simpa [RootJet11.Chart.q3,DiskCovering.N11.Root.RootJet11.otherCirclePoint,scaledReflect,scaledDot,
        DiskCovering.N11.Root.RootQuadraticScale11.weightedDot,Lower.Exact.QuadraticContact.sub,Lower.Exact.QuadraticContact.scale,mul_assoc] using hr
    calc
      scaledQ3 z = scaledReflect z (scaledQ2 z) (scaledULast z) := rfl
      _ = toScaled z.y⁻¹ z.q3 := by rw [hQ2,hULast]; exact hrEq.symm
  have hLeft : scaledLeft z = z.left := by
    simp [scaledLeft,hH,RootJet11.Chart.left,RootJet11.Chart.c,RootJet11.Chart.a]
  have hQ3x : (scaledQ3 z).1 = z.q3.1 := by
    rw [hQ3]
    rfl
  rw [scaledClosure,hLeft,hQ3x]
  rfl
end DiskCovering.N11.Root.RootDualClosureActual11
