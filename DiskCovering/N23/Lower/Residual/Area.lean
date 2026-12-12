module

public import DiskCovering.N23.Lower.Residual.Source
public import DiskCovering.N23.Lower.Geometry.AnchorArea
public import DiskCovering.N23.Lower.Energy.PatchSchurResponse
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.N23.Lower.Exact.NativeBridge

@[expose] public section

/-! A pure finite area gate for the original nonnegative rod coefficients.
The response is replayed in integer arithmetic, then a generated LDL factor
is checked as a Gram identity.  No dense response/factor is stored as input,
and no mathematical conclusion is assumed of the external JSON. -/

namespace DiskCovering.N23.Lower.Residual.Area
open Root (U U_pos areaLowerFloor gapCap upperRadiusQ)
open DiskCovering.Geometry.Basic (length sqNorm)

open scoped BigOperators
open DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Graph.RoundedSchur

def work : ℕ := 10^40

def scaledWeights (a : AreaData) : List ℕ :=
  a.rodUnits.map (fun x => x * (work / a.grid))

def cost (a : AreaData) : ℕ := (scaledWeights a).sum

def input (s : Source) (a : AreaData) : DiskCovering.Energy.Graph.RoundedSchur.Matrix s.nodeCount :=
  fun i j => if i = j then 0 else
    ((s.rods.zip (scaledWeights a)).map fun p =>
      if (p.1.1 = i.val ∧ p.1.2 = j.val) ∨
          (p.1.1 = j.val ∧ p.1.2 = i.val) then p.2 else 0).sum

def pivots (s : Source) : List ℕ :=
  (List.range s.nodeCount).reverse.filter (fun i => s.boundary ≤ i)

def responseTable (s : Source) (a : AreaData) : Option DiskCovering.Energy.Graph.RoundedSchur.Table :=
  DiskCovering.Energy.Graph.RoundedSchur.runIndicesTable (n := s.nodeCount) (pivots s)
    (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix (input s a))

def anchorIndex (s : Source) : Fin s.boundary ↪ Fin s.nodeCount where
  toFun i := ⟨i.val, i.isLt.trans_le (by unfold DiskCovering.N23.Lower.Residual.Source.nodeCount; omega)⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin s.nodeCount => k.val) h)

def next {b : ℕ} (i : Fin b) : Fin b :=
  ⟨(i.val + 1) % b, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def response (s : Source) (table : DiskCovering.Energy.Graph.RoundedSchur.Table) :
    Fin s.boundary → Fin s.boundary → ℚ :=
  fun i j => (DiskCovering.Energy.Graph.RoundedSchur.tableView (n := s.nodeCount) table
    (anchorIndex s i) (anchorIndex s j) : ℚ)

def prices (s : Source) (a : AreaData) : Fin s.boundary → ℚ :=
  fun i => (work : ℚ) * (a.anchorUnits.getD i.val 0 : ℚ) / a.grid

def matrix (s : Source) (a : AreaData) (table : DiskCovering.Energy.Graph.RoundedSchur.Table) :
    Fin (s.boundary + s.boundary) → Fin (s.boundary + s.boundary) → ℚ :=
  DiskCovering.Energy.Analytic.CircleAnchorArea.responseMatrix next work (response s table) (prices s a)

/-- The producer has no semantic privilege: every entry of its factor and
every nonnegative pivot is checked by `GramDomination.check`. -/
def gram (s : Source) (a : AreaData) (table : DiskCovering.Energy.Graph.RoundedSchur.Table) :
    DiskCovering.Energy.Graph.GramDomination.Certificate (s.boundary + s.boundary) (s.boundary + s.boundary) :=
  let state := Exact.Matrix.RationalLDL.finalCached (matrix s a table)
  ⟨fun k i => state.lower i k, state.pivots⟩

def inputCheck (s : Source) (a : AreaData) : Bool :=
  s.check && decide (0 < a.grid ∧ work % a.grid = 0 ∧
    a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary) &&
  decide (DiskCovering.Energy.Graph.RoundedSchur.WellFormed (input s a) ∧
    (∑ i, ∑ j, input s a i j) ≤ 2 * cost a ∧
    (∀ i j, input s a i j ≠ 0 →
      (i.val, j.val) ∈ s.rods ∨ (j.val, i.val) ∈ s.rods))

def terminalCheck (s : Source) (a : AreaData) (table : DiskCovering.Energy.Graph.RoundedSchur.Table) : Bool :=
  decide (∀ i j : Fin s.nodeCount,
    (s.boundary ≤ i.val ∨ s.boundary ≤ j.val) →
      DiskCovering.Energy.Graph.RoundedSchur.tableView table i j = 0) &&
  DiskCovering.Energy.Graph.GramDomination.check (matrix s a table) (gram s a table) &&
  decide (upperRadiusQ^2 * (cost a : ℚ) + ∑ i, prices s a i <
    (work : ℚ) * areaLowerFloor)

def check (s : Source) (a : AreaData) : Bool :=
  inputCheck s a &&
    match responseTable s a with
    | none => false
    | some table => terminalCheck s a table

@[no_expose]
def checkNative (s : Source) (a : AreaData) : Bool :=
  let metaOk := s.check && decide (0 < a.grid ∧ work % a.grid = 0 ∧
    a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary)
  if !metaOk then false else
  let n := s.nodeCount
  let wts := scaledWeights a
  let tbl0 := Lower.NativeKernel.buildInputTable n s.rods wts
  if !(Lower.NativeKernel.checkWellFormed n tbl0 &&
       decide (Lower.NativeKernel.tableSum n tbl0 ≤ 2 * cost a) &&
       Lower.NativeKernel.checkSupport n tbl0 s.rods) then false else
  match Lower.NativeKernel.runRoundedSchur n (pivots s) tbl0 with
  | none => false
  | some table =>
    if !Lower.NativeKernel.checkTerminalZero n s.boundary table then false else
    let pricesQ := Array.ofFn (n := s.boundary) fun i =>
      Lower.NativeKernel.Q.norm ((work : Int) * a.anchorUnits.getD i.val 0) a.grid
    let matQ := Lower.NativeKernel.buildResponseMatrixQ s.boundary work
      Lower.NativeKernel.Q.zero table pricesQ
    Lower.NativeKernel.gramCheck (s.boundary + s.boundary) matQ &&
      decide (upperRadiusQ^2 * (cost a : ℚ) + ∑ i, prices s a i <
        (work : ℚ) * areaLowerFloor)

@[csimp] theorem check_eq_native : @check = @checkNative := by
  funext s a
  unfold check checkNative
  set metaOk := s.check && decide (0 < a.grid ∧ work % a.grid = 0 ∧
    a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary)
  have hinput_def : inputCheck s a = (metaOk && decide (DiskCovering.Energy.Graph.RoundedSchur.WellFormed (input s a) ∧
      (∑ i, ∑ j, input s a i j) ≤ 2 * cost a ∧
      (∀ i j, input s a i j ≠ 0 →
        (i.val, j.val) ∈ s.rods ∨ (j.val, i.val) ∈ s.rods))) := rfl
  rw [hinput_def]
  cases hmeta : metaOk
  · simp
  · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hgrid : 0 < a.grid := by
      have hm := hmeta
      simp only [metaOk, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.2.1
    set tbl0 := Lower.NativeKernel.buildInputTable s.nodeCount s.rods (scaledWeights a)
    have hview0 : DiskCovering.Energy.Graph.RoundedSchur.tableView (n := s.nodeCount) tbl0 = input s a := by
      funext i j
      exact Lower.Exact.NativeBridge.buildInputTable_view s.nodeCount s.rods (scaledWeights a) i j
    have hwf : Lower.NativeKernel.checkWellFormed s.nodeCount tbl0 =
        decide (DiskCovering.Energy.Graph.RoundedSchur.WellFormed (input s a)) := by
      rw [Bool.eq_iff_iff, Lower.Exact.NativeBridge.checkWellFormed_iff, hview0, decide_eq_true_eq]
    have hsum : Lower.NativeKernel.tableSum s.nodeCount tbl0 =
        ∑ i, ∑ j, input s a i j := by
      rw [Lower.Exact.NativeBridge.tableSum_eq, hview0]
    have hsup : Lower.NativeKernel.checkSupport s.nodeCount tbl0 s.rods =
        decide (∀ i j : Fin s.nodeCount, input s a i j ≠ 0 →
          (i.val, j.val) ∈ s.rods ∨ (j.val, i.val) ∈ s.rods) := by
      rw [Bool.eq_iff_iff, Lower.Exact.NativeBridge.checkSupport_iff, hview0, decide_eq_true_eq]
    have hinp : decide (DiskCovering.Energy.Graph.RoundedSchur.WellFormed (input s a) ∧
          (∑ i, ∑ j, input s a i j) ≤ 2 * cost a ∧
          (∀ i j, input s a i j ≠ 0 →
            (i.val, j.val) ∈ s.rods ∨ (j.val, i.val) ∈ s.rods)) =
        (Lower.NativeKernel.checkWellFormed s.nodeCount tbl0 &&
          decide (Lower.NativeKernel.tableSum s.nodeCount tbl0 ≤ 2 * cost a) &&
          Lower.NativeKernel.checkSupport s.nodeCount tbl0 s.rods) := by
      rw [Bool.eq_iff_iff]
      simp only [hwf, hsum, hsup, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    rw [hinp]
    cases hok : (Lower.NativeKernel.checkWellFormed s.nodeCount tbl0 &&
        decide (Lower.NativeKernel.tableSum s.nodeCount tbl0 ≤ 2 * cost a) &&
        Lower.NativeKernel.checkSupport s.nodeCount tbl0 s.rods)
    · simp
    · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hrun1 := Lower.Exact.NativeBridge.runRoundedSchur_eq (n := s.nodeCount) (pivots s) tbl0
      have hrun2 := DiskCovering.Energy.Graph.RoundedSchur.runIndicesTable_binding (n := s.nodeCount) (pivots s)
        (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix (input s a))
      rw [hview0] at hrun1
      rw [DiskCovering.Energy.Graph.RoundedSchur.tableView_ofMatrix] at hrun2
      have hrun : (responseTable s a).map (DiskCovering.Energy.Graph.RoundedSchur.tableView (n := s.nodeCount)) =
          (Lower.NativeKernel.runRoundedSchur s.nodeCount (pivots s) tbl0).map
            (DiskCovering.Energy.Graph.RoundedSchur.tableView (n := s.nodeCount)) := by
        unfold responseTable
        rw [hrun2, hrun1]
      cases h1 : responseTable s a with
      | none =>
        cases h2 : Lower.NativeKernel.runRoundedSchur s.nodeCount (pivots s) tbl0 with
        | none => rfl
        | some t2 => simp [h1, h2] at hrun
      | some t1 =>
        cases h2 : Lower.NativeKernel.runRoundedSchur s.nodeCount (pivots s) tbl0 with
        | none => simp [h1, h2] at hrun
        | some t2 =>
          simp only [h1, h2, Option.map_some, Option.some.injEq] at hrun
          have hterm0 : Lower.NativeKernel.checkTerminalZero s.nodeCount s.boundary t2 =
              decide (∀ i j : Fin s.nodeCount,
                (s.boundary ≤ i.val ∨ s.boundary ≤ j.val) →
                  DiskCovering.Energy.Graph.RoundedSchur.tableView (n := s.nodeCount) t1 i j = 0) := by
            rw [Bool.eq_iff_iff, Lower.Exact.NativeBridge.checkTerminalZero_iff, ← hrun, decide_eq_true_eq]
          cases ht0 : Lower.NativeKernel.checkTerminalZero s.nodeCount s.boundary t2
          · simp [terminalCheck, ← hterm0, ht0]
          · simp only [terminalCheck, ← hterm0, ht0, Bool.true_and, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            congr 1
            let pricesQ := Array.ofFn (n := s.boundary) fun i =>
              Lower.NativeKernel.Q.norm ((work : Int) * a.anchorUnits.getD i.val 0) a.grid
            let matQ := Lower.NativeKernel.buildResponseMatrixQ s.boundary work
              Lower.NativeKernel.Q.zero t2 pricesQ
            have hpv : Lower.Exact.NativeBridge.qVecValid s.boundary pricesQ := by
              intro i
              simp only [pricesQ, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt,
                ↓reduceDIte, Option.getD_some]
              exact Lower.NativeKernel.Q.norm_valid _ _
            have hmv : Lower.Exact.NativeBridge.qTableValid (s.boundary + s.boundary) matQ :=
              Lower.Exact.NativeBridge.buildResponseMatrixQ_valid s.boundary work
                Lower.NativeKernel.Q.zero t2 pricesQ hpv
            have hpr : Lower.Exact.NativeBridge.qVecView s.boundary pricesQ = prices s a := by
              funext i
              simp only [Lower.Exact.NativeBridge.qVecView, pricesQ, prices, Array.getD_eq_getD_getElem?,
                Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
              rw [Lower.NativeKernel.Q.norm_toRat _ _ (Nat.ne_of_gt hgrid)]
              simp only [Int.cast_mul, Int.cast_natCast]
            have hresp : (fun i j : Fin s.boundary => ((t2.getD i.val #[]).getD j.val 0 : ℚ)) =
                response s t1 := by
              funext i j
              have hij := congrFun (congrFun hrun (anchorIndex s i)) (anchorIndex s j)
              unfold response
              rw [hij]
              rfl
            have hmat : Lower.Exact.NativeBridge.qTableView (s.boundary + s.boundary) matQ =
                matrix s a t1 := by
              rw [Lower.Exact.NativeBridge.buildResponseMatrixQ_view work
                Lower.NativeKernel.Q.zero_valid t2 pricesQ hpv,
                Lower.NativeKernel.Q.zero_toRat, hpr, hresp]
              have hdeb : DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.debitedResponse Lower.Exact.NativeBridge.nextFin 0
                  (response s t1) = response s t1 := by
                funext i j
                simp [DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.debitedResponse, DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.cycleConductance]
              unfold DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.responseMatrix matrix
              rw [hdeb]
              rfl
            rw [Lower.Exact.NativeBridge.gramCheck_eq matQ hmv, hmat]
            rfl

noncomputable section

private theorem supported_outside (s : Source) (table : DiskCovering.Energy.Graph.RoundedSchur.Table)
    (hsupport : ∀ i j : Fin s.nodeCount,
      (s.boundary ≤ i.val ∨ s.boundary ≤ j.val) →
        DiskCovering.Energy.Graph.RoundedSchur.tableView table i j = 0)
    (i j : Fin s.nodeCount)
    (h : i ∉ Set.range (anchorIndex s) ∨ j ∉ Set.range (anchorIndex s)) :
    (DiskCovering.Energy.Graph.RoundedSchur.tableView table i j : ℝ) = 0 := by
  have outside (v : Fin s.nodeCount) (hv : v ∉ Set.range (anchorIndex s)) :
      s.boundary ≤ v.val := by
    by_contra hn
    have hlt : v.val < s.boundary := lt_of_not_ge hn
    exact hv ⟨⟨v.val, hlt⟩, by apply Fin.ext; rfl⟩
  rw [hsupport i j (h.elim (fun hi => Or.inl (outside i hi))
    (fun hj => Or.inr (outside j hj)))]
  norm_num

/-- The checked area upper bound holds for the same original node positions.
The hypotheses are actual rod inequalities and unit-circle anchors. -/
theorem upper_of_checked (s : Source) (a : AreaData)
    (checked : check s a = true) (point : ℕ → Point) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U)
    (rods : ∀ e ∈ s.rods, sqDist (point e.1) (point e.2) ≤ r^2)
    (unit : ∀ i : Fin s.boundary, sqNorm (point i.val) = 1) :
    DiskCovering.Energy.Analytic.CircleAnchorArea.area next (fun i : Fin s.boundary => point i.val) <
      (areaLowerFloor : ℝ) := by
  have hparts : inputCheck s a = true ∧
      (match responseTable s a with
      | none => false
      | some table => terminalCheck s a table) = true := by
    exact Bool.and_eq_true_iff.mp checked
  have hinput : s.check = true ∧
      (0 < a.grid ∧ work % a.grid = 0 ∧
        a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary) ∧
      (DiskCovering.Energy.Graph.RoundedSchur.WellFormed (input s a) ∧
        (∑ i, ∑ j, input s a i j) ≤ 2 * cost a ∧
        (∀ i j, input s a i j ≠ 0 →
          (i.val, j.val) ∈ s.rods ∨ (j.val, i.val) ∈ s.rods)) := by
    simpa only [inputCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hparts.1
  cases hout : responseTable s a with
  | none => simp only [hout, Bool.false_eq_true, and_false] at hparts
  | some table =>
    have ht : terminalCheck s a table = true := by
      simpa only [hout] using hparts.2
    have hterminal :
        (∀ i j : Fin s.nodeCount,
          (s.boundary ≤ i.val ∨ s.boundary ≤ j.val) →
            DiskCovering.Energy.Graph.RoundedSchur.tableView table i j = 0) ∧
        DiskCovering.Energy.Graph.GramDomination.check (matrix s a table) (gram s a table) = true ∧
        upperRadiusQ^2 * (cost a : ℚ) + ∑ i, prices s a i <
          (work : ℚ) * areaLowerFloor := by
      simpa only [terminalCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using ht
    let z : Fin s.nodeCount → Point := fun i => point i.val
    have hW : DiskCovering.Energy.Graph.RoundedSchur.WellFormed (DiskCovering.Energy.Graph.RoundedSchur.tableView
        (n := s.nodeCount) (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix (input s a))) := by
      rw [DiskCovering.Energy.Graph.RoundedSchur.tableView_ofMatrix]
      exact hinput.2.2.1
    have hrun := DiskCovering.Energy.Graph.RoundedSchur.runIndicesTable_sound (pivots s)
      (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix (input s a)) table hW hout
    have henergy := hrun.2 z
    rw [DiskCovering.Energy.Graph.RoundedSchur.tableView_ofMatrix] at henergy
    have horiginal := DiskCovering.N23.Lower.Energy.PatchSchurResponse.input_energy_le (input s a) (cost a) z r
      hinput.2.2.2.1 (by
        intro i j hij
        rcases hinput.2.2.2.2 i j hij with forward | backward
        · exact rods _ forward
        · have hdist : sqDist (point i.val) (point j.val) =
              sqDist (point j.val) (point i.val) := by
            unfold sqDist
            ring
          rw [hdist]
          exact rods _ backward)
    have hrestrict := DiskCovering.Energy.Analytic.CircleAnchorArea.restrict_response (anchorIndex s)
      (DiskCovering.Energy.Graph.RoundedSchur.realMatrix (DiskCovering.Energy.Graph.RoundedSchur.tableView table)) z
      (supported_outside s table hterminal.1)
    have hresp : networkEnergy (fun i j => (response s table i j : ℝ))
        (fun i : Fin s.boundary => point i.val) ≤ (cost a : ℝ) * r^2 := by
      have hbound := henergy.trans horiginal
      have hanchors : z ∘ (anchorIndex s) = (fun i : Fin s.boundary => point i.val) := rfl
      rw [hrestrict, hanchors] at hbound
      simpa only [response, DiskCovering.Energy.Graph.RoundedSchur.realMatrix, Rat.cast_natCast] using hbound
    have hsym : ∀ i j, response s table i j = response s table j i := by
      intro i j
      exact congrArg ((↑) : ℕ → ℚ) (hrun.1.1 (anchorIndex s i) (anchorIndex s j))
    have harea := DiskCovering.Energy.Analytic.CircleAnchorArea.area_le_of_quad next (work : ℚ)
      (response s table) (prices s a) (fun i : Fin s.boundary => point i.val)
      hsym unit (DiskCovering.Energy.Graph.GramDomination.check_sound _ _ hterminal.2.1)
    have hbudget : U^2 * (cost a : ℝ) + ∑ i, (prices s a i : ℝ) <
        (work : ℝ) * (areaLowerFloor : ℝ) := by
      have hh := (Rat.cast_lt (K := ℝ)).mpr hterminal.2.2
      simpa only [U, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_sum, Rat.cast_natCast] using hh
    have hsquare : r^2 ≤ U^2 := by nlinarith [U_pos]
    have hcost := mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg (cost a))
    have hwork : (0 : ℝ) < work := by norm_num [work]
    have hscaled : (work : ℝ) * DiskCovering.Energy.Analytic.CircleAnchorArea.area next
        (fun i : Fin s.boundary => point i.val) < (work : ℝ) * (areaLowerFloor : ℝ) := by
      simp only [Rat.cast_natCast] at harea
      nlinarith
    exact (mul_lt_mul_iff_right₀ hwork).mp hscaled

/-- The lower and upper bounds refer to the same anchor coordinates. -/
theorem excludes (s : Source) (a : AreaData) (checked : check s a = true)
    (point : ℕ → Point) {r : ℝ} (hr : 0 ≤ r) (hrU : r ≤ U)
    (rods : ∀ e ∈ s.rods, sqDist (point e.1) (point e.2) ≤ r^2)
    (unit : ∀ i : Fin s.boundary, sqNorm (point i.val) = 1)
    (θ g : Fin s.boundary → ℝ)
    (anchors : ∀ i, point i.val = (Real.cos (θ i), Real.sin (θ i)))
    (angle : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (2 * Real.pi * g i))
    (gaps : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ))
    (total : ∑ i, g i = 1) : False := by
  have lo := DiskCovering.N23.Lower.Geometry.AnchorArea.area_lower next (fun i : Fin s.boundary => point i.val)
    θ g anchors angle gaps total
  have hi := upper_of_checked s a checked point hr hrU rods unit
  exact (not_lt_of_ge hi.le) lo

end
end DiskCovering.N23.Lower.Residual.Area
