module

public import DiskCovering.N29.Lower.Candidate.FlowIntegerRows
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Candidate.FlowIntegerRows
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

/-! Materialize the original packed coefficient table as one integer array.
The continuous proof attaches the scalar and colex identities in the consumer. -/
namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex

open DiskCovering.N29.Lower.NativeKernel

/-- Hoist `readPhases` and `errorWords.decode` out of the 9,452-mode loop. -/
def modeTuplesFast : Array (Array Nat × Array Int × Int) :=
  let polar := DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]
  let phases := DiskCovering.N29.Lower.Candidate.FlowBlock.readPhases
  let err := DiskCovering.N29.Lower.Candidate.FlowBlockData.errorWords.decode
  DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows.map fun (key, num) =>
    let frequency := DiskCovering.N29.Lower.Candidate.FlowBlock.groupedVector key
    let parts := (do
      let f ← DiskCovering.N29.Lower.Candidate.FlowBlock.unpackFrequency key
      let p ← phases
      let e ← err
      DiskCovering.N29.Lower.Candidate.FlowBlock.modeParts f num p e).getD default
    (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.codes frequency, (Array.range 43).map (parts.scalar polar),
      DiskCovering.N29.Lower.Candidate.FlowIntegerRows.packProjected frequency)

@[noinline] def cachedRowsNative : Array Int :=
  Flow.assembleModes modeTuplesFast 9452

private theorem binom_eq_choose (n k : Nat) : Flow.binom n k = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [Flow.binom, Nat.choose_succ_succ, ih]

private theorem choicesTable_eq : Flow.choicesTable = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.choices := by
  unfold Flow.choicesTable DiskCovering.N29.Lower.Candidate.FlowIntegerRows.choices
  congr 1; funext n
  congr 1; funext k
  exact binom_eq_choose n k

private theorem chooseFast_eq (n k : Nat) :
    Flow.chooseFast Flow.choicesTable n k = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.choose n k := by
  simp [Flow.chooseFast, DiskCovering.N29.Lower.Candidate.FlowIntegerRows.choose, choicesTable_eq]

private theorem digitAux_eq (count residual : Nat) (m best : Nat) :
    Flow.digitAux Flow.choicesTable count residual m best =
      (List.range m).foldl (fun b n => if DiskCovering.N29.Lower.Candidate.FlowIntegerRows.choose n count ≤ residual then n else b) best := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [Flow.digitAux, ih, chooseFast_eq]

private theorem digitFast_eq (last count residual : Nat) :
    Flow.digitFast Flow.choicesTable last count residual = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.digit last count residual :=
  digitAux_eq count residual (last + 1) 0

private theorem digitsFast_eq (k last residual : Nat) :
    Flow.digitsFast Flow.choicesTable k last residual = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.digits k last residual := by
  induction k generalizing last residual with
  | zero => rfl
  | succ k ih =>
    simp only [Flow.digitsFast, DiskCovering.N29.Lower.Candidate.FlowIntegerRows.digits, digitFast_eq, chooseFast_eq, ih]

private theorem rankAux_eq (row : List Nat) (i acc : Nat) :
    Flow.rankAux Flow.choicesTable row i acc =
      acc + ((row.zipIdx i).map fun (a, j) => DiskCovering.N29.Lower.Candidate.FlowIntegerRows.choose (a + j) (j + 1)).sum := by
  induction row generalizing i acc with
  | nil => simp [Flow.rankAux]
  | cons a rest ih =>
    simp only [Flow.rankAux, List.zipIdx_cons, List.map_cons, List.sum_cons, ih, chooseFast_eq]
    omega

private theorem rankFast_eq (row : List Nat) :
    Flow.rankFast Flow.choicesTable row = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.rank row := by
  simpa [Flow.rankFast, DiskCovering.N29.Lower.Candidate.FlowIntegerRows.rank] using rankAux_eq row 0 0

private theorem factorFast_eq (codes : Array Nat) (j : Nat) :
    Flow.factorFast codes j = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.factor codes j := by
  unfold Flow.factorFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.factor
  by_cases h : j = 0 <;> simp [h]

private theorem knotsFast_eq (codes : Array Nat) :
    Flow.knotsFast codes = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.knots codes := rfl

private theorem combinationsFast_eq (n : Nat) (xs : List Nat) :
    Flow.combinationsFast n xs = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.combinations n xs := by
  induction n generalizing xs with
  | zero => simp [Flow.combinationsFast, DiskCovering.N29.Lower.Candidate.FlowIntegerRows.combinations]
  | succ n ih =>
    induction xs with
    | nil => simp [Flow.combinationsFast, DiskCovering.N29.Lower.Candidate.FlowIntegerRows.combinations]
    | cons a rest ihr =>
      simp only [Flow.combinationsFast, DiskCovering.N29.Lower.Candidate.FlowIntegerRows.combinations, ih, ihr]

private theorem seedAddressesFast_eq (codes : Array Nat) :
    Flow.seedAddressesFast Flow.choicesTable codes = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seedAddresses codes := by
  unfold Flow.seedAddressesFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seedAddresses
  rw [knotsFast_eq, combinationsFast_eq]
  apply List.map_congr_left
  intro tuple _
  simp only [rankFast_eq]
  congr 1
  apply List.map_congr_left
  intro j _
  exact factorFast_eq codes j

private theorem multiplyPoly_eq (row : Array Int) (f : Flow.Factor) :
    Flow.multiplyPoly row f = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.multiply row f := by
  unfold Flow.multiplyPoly DiskCovering.N29.Lower.Candidate.FlowIntegerRows.multiply
  congr 1; funext a
  cases f.2 <;> rfl

private theorem onePoly_eq : Flow.onePoly = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.one := by
  unfold Flow.onePoly DiskCovering.N29.Lower.Candidate.FlowIntegerRows.one
  congr 1; funext a
  by_cases h : a.val = 0 <;> simp [h]

private theorem polynomialFast_eq (key : List Flow.Factor) :
    Flow.polynomialFast key = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial key := by
  unfold Flow.polynomialFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial
  rw [onePoly_eq]
  have hmul : Flow.multiplyPoly = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.multiply := by
    funext row f; exact multiplyPoly_eq row f
  rw [hmul]

private theorem dotPolyFwd_eq (p scalars : Array Int) (k : Nat) (hk : k ≤ 43) (acc : Int) :
    Flow.dotPolyFwd p scalars k acc =
      (((List.range' k (43 - k)).filterMap fun a =>
        let c := p.getD a 0
        if c = 0 then none else some (a, c)).foldl
        (fun s (a, c) => s + c * scalars.getD a 0) acc) := by
  unfold Flow.dotPolyFwd
  split
  · next hlt =>
    have hsub : 43 - k = (43 - (k + 1)) + 1 := by omega
    rw [hsub, List.range'_succ]
    dsimp only
    rw [dotPolyFwd_eq p scalars (k + 1) (by omega)]
    by_cases hc : p.getD k 0 = 0
    · simp only [hc, beq_self_eq_true, ↓reduceIte, List.filterMap_cons]
    · have hcf : (p.getD k 0 == 0) = false := beq_false_of_ne hc
      simp only [hc, hcf, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, List.foldl_cons]
  · next hge =>
    have hsub : 43 - k = 0 := by omega
    simp [hsub]
termination_by 43 - k

private theorem dotPoly_eq_value (m : DiskCovering.N29.Lower.Candidate.FlowIntegerRows.Mode) (p : Array Int) :
    Flow.dotPolyFwd p m.scalars 0 0 * m.packed = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.value m (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.terms p) := by
  rw [dotPolyFwd_eq p m.scalars 0 (Nat.zero_le 43) 0]
  unfold DiskCovering.N29.Lower.Candidate.FlowIntegerRows.value DiskCovering.N29.Lower.Candidate.FlowIntegerRows.terms
  congr 1

private theorem addSeedFast_eq (m : DiskCovering.N29.Lower.Candidate.FlowIntegerRows.Mode) (rows : Array Int)
    (entry : Nat × List Flow.Factor) :
    Flow.addSeedFast m.scalars m.packed rows entry = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addSeed m rows entry := by
  unfold Flow.addSeedFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addSeed
  rw [polynomialFast_eq]
  by_cases hc : (Flow.dotPolyFwd (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial entry.2) m.scalars 0 0 == 0) = true
  · have hc0 : Flow.dotPolyFwd (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial entry.2) m.scalars 0 0 = 0 := beq_iff_eq.mp hc
    have hv0 : DiskCovering.N29.Lower.Candidate.FlowIntegerRows.value m (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.terms (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial entry.2)) = 0 := by
      rw [← dotPoly_eq_value, hc0, Int.zero_mul]
    simp only [hc, ↓reduceIte, hv0, Int.add_zero]
    symm
    apply Array.ext'
    by_cases hlt : entry.1 < rows.size
    · simp [Array.modify, Array.modifyM, hlt]
    · simp [Array.modify, Array.modifyM, hlt]
  · have hcf : (Flow.dotPolyFwd (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.polynomial entry.2) m.scalars 0 0 == 0) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, dotPoly_eq_value]

private theorem modeTuplesFast_getD (i : Nat) :
    modeTuplesFast.getD i (#[], #[], 0) =
      let m := DiskCovering.N29.Lower.Candidate.FlowIntegerRows.modeRows.getD i default
      (m.codes, m.scalars, m.packed) := by
  unfold modeTuplesFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.modeRows
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases h : DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows[i]? with
  | none => rfl
  | some p =>
    rcases p with ⟨key, num⟩
    rfl

private theorem addModeFast_eq (rows : Array Int) (i : Nat) :
    Flow.addModeFast Flow.choicesTable modeTuplesFast rows i = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addMode rows i := by
  unfold Flow.addModeFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addMode DiskCovering.N29.Lower.Candidate.FlowIntegerRows.mode
  rw [modeTuplesFast_getD]
  dsimp only
  rw [seedAddressesFast_eq]
  have hfn : Flow.addSeedFast (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.modeRows.getD (i + 1) default).scalars
      (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.modeRows.getD (i + 1) default).packed =
      DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addSeed (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.modeRows.getD (i + 1) default) := by
    funext r e; exact addSeedFast_eq _ r e
  rw [hfn]

private theorem seedFastLoop_eq (i stop : Nat) (hi : i ≤ stop) (rows : Array Int) :
    Flow.seedFastLoop Flow.choicesTable modeTuplesFast i stop rows =
      (List.range' i (stop - i)).foldl DiskCovering.N29.Lower.Candidate.FlowIntegerRows.addMode rows := by
  unfold Flow.seedFastLoop
  split
  · next hlt =>
    have hsub : stop - i = (stop - (i + 1)) + 1 := by omega
    rw [hsub, List.range'_succ, List.foldl_cons, addModeFast_eq]
    exact seedFastLoop_eq (i + 1) stop (by omega) _
  · next hge =>
    have hsub : stop - i = 0 := by omega
    simp [hsub]
termination_by stop - i

private theorem seedFast_eq (count : Nat) :
    Flow.seedFast Flow.choicesTable modeTuplesFast count = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seed (List.range count) := by
  unfold Flow.seedFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.seed
  rw [seedFastLoop_eq 0 count (Nat.zero_le count)]
  simp [List.range_eq_range']

private theorem countVal_eq (anchors : Array Nat) (j : Nat) :
    Flow.countVal anchors j = anchors.foldl (fun c a => if a = j then c + 1 else c) 0 := by
  unfold Flow.countVal
  congr 1; funext c a
  by_cases h : a = j <;> simp [h]

private theorem restoreTermsFast_eq (anchors : Array Nat) (j : Nat) :
    Flow.restoreTermsFast Flow.choicesTable anchors j = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreTerms anchors j := by
  unfold Flow.restoreTermsFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreTerms
  rw [countVal_eq]
  by_cases hc : anchors.foldl (fun c a => if a = j then c + 1 else c) 0 = 0
  · simp [hc]
  · have hcf : (anchors.foldl (fun c a => if a = j then c + 1 else c) 0 == 0) = false :=
      beq_false_of_ne hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    apply List.map_congr_left
    intro k _
    simp only [rankFast_eq, chooseFast_eq]

private theorem restoreRowFast_eq (anchors : Array Nat) (rows : Array Int) (j s : Nat) :
    Flow.restoreRowFast Flow.choicesTable anchors rows j s = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreRow anchors rows j s := by
  unfold Flow.restoreRowFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreRow
  rw [← restoreTermsFast_eq]
  by_cases hc : Flow.countVal anchors j = 0
  · have hnil : Flow.restoreTermsFast Flow.choicesTable anchors j = [] := by
      simp [Flow.restoreTermsFast, hc]
    simp [hc, hnil]
  · have hcf : (Flow.countVal anchors j == 0) = false := beq_false_of_ne hc
    simp [hcf]

private theorem anchorRows_eq :
    (Array.ofFn fun s : Fin 74613 => (Flow.digitsFast Flow.choicesTable 6 21 s.val).toArray) =
      DiskCovering.N29.Lower.Candidate.FlowIntegerRows.anchorRows := by
  unfold DiskCovering.N29.Lower.Candidate.FlowIntegerRows.anchorRows
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn, Array.getElem_map, Array.getElem_range]
    rw [digitsFast_eq]

private theorem restoreStageFast_eq (rows : Array Int) (j : Nat) :
    Flow.restoreStageFast Flow.choicesTable DiskCovering.N29.Lower.Candidate.FlowIntegerRows.anchorRows rows j =
      DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restore rows j := by
  unfold Flow.restoreStageFast DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restore
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn, Array.getElem_map, Array.getElem_range]
    exact restoreRowFast_eq _ rows j i

private theorem restoreStagesFast_eq (initial : Array Int) (k : Nat) :
    Flow.restoreStagesFast Flow.choicesTable DiskCovering.N29.Lower.Candidate.FlowIntegerRows.anchorRows initial k =
      DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreStages initial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Flow.restoreStagesFast, DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreStages, ih]
    split
    · exact restoreStageFast_eq _ (k + 1)
    · rfl

theorem cachedRowsNative_eq : cachedRowsNative = DiskCovering.N29.Lower.Candidate.FlowIntegerRows.assemble (List.range 9452) := by
  unfold cachedRowsNative Flow.assembleModes DiskCovering.N29.Lower.Candidate.FlowIntegerRows.assemble
  dsimp only
  rw [anchorRows_eq, seedFast_eq, restoreStagesFast_eq]

@[noinline] def cachedRows : Array Int :=
  DiskCovering.N29.Lower.Candidate.FlowIntegerRows.assemble (List.range 9452)

theorem cachedRowsNative_eq_cachedRows : cachedRowsNative = cachedRows := cachedRowsNative_eq

def checkCachedRows : Bool :=
  let rows := cachedRows
  let limit : Int := 2 ^ (160 * 136)
  rows.size == 74613 && rows.all (fun row => decide (-limit < row ∧ row < limit))

private theorem checkRowBounds_eq : Flow.checkRowBounds cachedRowsNative = checkCachedRows := by
  unfold Flow.checkRowBounds checkCachedRows
  rw [cachedRowsNative_eq_cachedRows]

set_option maxHeartbeats 0 in
private theorem cachedRows_checked_native : Flow.checkRowBounds cachedRowsNative = true := by
  native_decide

/-- Replay the entire integer array and check its dimensions and packed widths. -/
theorem cachedRows_checked : checkCachedRows = true :=
  checkRowBounds_eq.symm.trans cachedRows_checked_native

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex
