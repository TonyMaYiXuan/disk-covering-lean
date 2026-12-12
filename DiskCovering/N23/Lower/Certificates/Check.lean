module

public import DiskCovering.N23.Lower.Certificates.Source
public import DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix
public import DiskCovering.N23.Lower.Energy.PatchSchurResponse
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.N23.Lower.Exact.NativeBridge

@[expose] public section

/-! A pure finite area gate for the original nonnegative rod coefficients.
The response is replayed in integer arithmetic, then a generated LDL factor
is checked as a Gram identity.  No dense response/factor is stored as input,
and no mathematical conclusion is assumed of the external JSON. -/

namespace DiskCovering.N23.Lower.Certificates.AreaCertificate
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (length)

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

def responseTable (s : Source) (a : AreaData) : Option DiskCovering.Energy.Graph.RoundedSchur.Table :=
  DiskCovering.Energy.Graph.RoundedSchur.runIndicesTable (n := s.nodeCount) a.pivots
    (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix (input s a))

def response (s : Source) (table : DiskCovering.Energy.Graph.RoundedSchur.Table) :
    Fin s.boundary → Fin s.boundary → ℚ :=
  fun i j => (DiskCovering.Energy.Graph.RoundedSchur.tableView (n := s.nodeCount) table
    (anchorIndex s i) (anchorIndex s j) : ℚ)

def prices (s : Source) (a : AreaData) : Fin s.boundary → ℚ :=
  fun i => (work : ℚ) * (a.anchorUnits.getD i.val 0 : ℚ) / a.grid

def matrix (s : Source) (a : AreaData) (table : DiskCovering.Energy.Graph.RoundedSchur.Table) :
    Fin (s.boundary + s.boundary) → Fin (s.boundary + s.boundary) → ℚ :=
  DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.responseMatrix next work
    ((work : ℚ) * a.chordPrice / 4) (response s table) (prices s a)

/-- The producer has no semantic privilege: every entry of its factor and
every nonnegative pivot is checked by `GramDomination.check`. -/
def gram (s : Source) (a : AreaData) (table : DiskCovering.Energy.Graph.RoundedSchur.Table) :
    DiskCovering.Energy.Graph.GramDomination.Certificate (s.boundary + s.boundary) (s.boundary + s.boundary) :=
  let state := Exact.Matrix.RationalLDL.finalCached (matrix s a table)
  ⟨fun k i => state.lower i k, state.pivots⟩

def inputCheck (s : Source) (a : AreaData) : Bool :=
  s.check && decide (0 < a.grid ∧ work % a.grid = 0 ∧
    a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary ∧
    (a.chordPrice = 0 ∨ (a.chordPrice = 14 / 25 ∧ s.boundary = 14))) &&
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
    (work : ℚ) * lowerBound a)

def areaCheck (s : Source) (a : AreaData) : Bool :=
  inputCheck s a &&
    match responseTable s a with
    | none => false
    | some table => terminalCheck s a table

@[no_expose]
def areaCheckNative (s : Source) (a : AreaData) : Bool :=
  let metaOk := s.check && decide (0 < a.grid ∧ work % a.grid = 0 ∧
    a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary ∧
    (a.chordPrice = 0 ∨ (a.chordPrice = 14 / 25 ∧ s.boundary = 14)))
  if !metaOk then false else
  let n := s.nodeCount
  let wts := scaledWeights a
  let tbl0 := Lower.NativeKernel.buildInputTable n s.rods wts
  if !(Lower.NativeKernel.checkWellFormed n tbl0 &&
       decide (Lower.NativeKernel.tableSum n tbl0 ≤ 2 * cost a) &&
       Lower.NativeKernel.checkSupport n tbl0 s.rods) then false else
  match Lower.NativeKernel.runRoundedSchur n a.pivots tbl0 with
  | none => false
  | some table =>
    if !Lower.NativeKernel.checkTerminalZero n s.boundary table then false else
    let debitQ := Lower.NativeKernel.Q.norm ((work : Int) * a.chordPrice.num) (4 * a.chordPrice.den)
    let pricesQ := Array.ofFn (n := s.boundary) fun i =>
      Lower.NativeKernel.Q.norm ((work : Int) * a.anchorUnits.getD i.val 0) a.grid
    let matQ := Lower.NativeKernel.buildResponseMatrixQ s.boundary work debitQ table pricesQ
    Lower.NativeKernel.gramCheck (s.boundary + s.boundary) matQ &&
      decide (upperRadiusQ^2 * (cost a : ℚ) + ∑ i, prices s a i <
        (work : ℚ) * lowerBound a)

@[csimp] theorem areaCheck_eq_native : @areaCheck = @areaCheckNative := by
  funext s a
  unfold areaCheck areaCheckNative
  set metaOk := s.check && decide (0 < a.grid ∧ work % a.grid = 0 ∧
    a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary ∧
    (a.chordPrice = 0 ∨ (a.chordPrice = 14 / 25 ∧ s.boundary = 14)))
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
      have hrun1 := Lower.Exact.NativeBridge.runRoundedSchur_eq (n := s.nodeCount) a.pivots tbl0
      have hrun2 := DiskCovering.Energy.Graph.RoundedSchur.runIndicesTable_binding (n := s.nodeCount) a.pivots
        (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix (input s a))
      rw [hview0] at hrun1
      rw [DiskCovering.Energy.Graph.RoundedSchur.tableView_ofMatrix] at hrun2
      have hrun : (responseTable s a).map (DiskCovering.Energy.Graph.RoundedSchur.tableView (n := s.nodeCount)) =
          (Lower.NativeKernel.runRoundedSchur s.nodeCount a.pivots tbl0).map
            (DiskCovering.Energy.Graph.RoundedSchur.tableView (n := s.nodeCount)) := by
        unfold responseTable
        rw [hrun2, hrun1]
      cases h1 : responseTable s a with
      | none =>
        cases h2 : Lower.NativeKernel.runRoundedSchur s.nodeCount a.pivots tbl0 with
        | none => rfl
        | some t2 => simp [h1, h2] at hrun
      | some t1 =>
        cases h2 : Lower.NativeKernel.runRoundedSchur s.nodeCount a.pivots tbl0 with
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
            let debitQ := Lower.NativeKernel.Q.norm ((work : Int) * a.chordPrice.num)
              (4 * a.chordPrice.den)
            let pricesQ := Array.ofFn (n := s.boundary) fun i =>
              Lower.NativeKernel.Q.norm ((work : Int) * a.anchorUnits.getD i.val 0) a.grid
            let matQ := Lower.NativeKernel.buildResponseMatrixQ s.boundary work debitQ t2 pricesQ
            have hdv : debitQ.valid := Lower.NativeKernel.Q.norm_valid _ _
            have hpv : Lower.Exact.NativeBridge.qVecValid s.boundary pricesQ := by
              intro i
              simp only [pricesQ, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt,
                ↓reduceDIte, Option.getD_some]
              exact Lower.NativeKernel.Q.norm_valid _ _
            have hmv : Lower.Exact.NativeBridge.qTableValid (s.boundary + s.boundary) matQ :=
              Lower.Exact.NativeBridge.buildResponseMatrixQ_valid s.boundary work debitQ t2 pricesQ hpv
            have hdr : debitQ.toRat = (work : ℚ) * a.chordPrice / 4 := by
              have hdne : 4 * a.chordPrice.den ≠ 0 :=
                Nat.mul_ne_zero (by decide) a.chordPrice.den_nz
              have hcp : a.chordPrice = (a.chordPrice.num : ℚ) / (a.chordPrice.den : ℚ) :=
                (Rat.num_div_den a.chordPrice).symm
              rw [Lower.NativeKernel.Q.norm_toRat _ _ hdne]
              conv_rhs => rw [hcp]
              simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
              ring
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
              rw [Lower.Exact.NativeBridge.buildResponseMatrixQ_view work hdv t2 pricesQ hpv,
                hdr, hpr, hresp]
              rfl
            rw [Lower.Exact.NativeBridge.gramCheck_eq matQ hmv, hmat]
            rfl

def check (record : Record) : Bool := areaCheck record.source record.area

def CertifiedSource (s : Source) : Prop :=
  ∃ record : Record, check record = true ∧ record.source = s

end DiskCovering.N23.Lower.Certificates.AreaCertificate
