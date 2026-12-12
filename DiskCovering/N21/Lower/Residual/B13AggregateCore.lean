module

public import DiskCovering.N21.Lower.Residual.B13Common
meta import DiskCovering.N21.Lower.Residual.B13Common
public import DiskCovering.N21.Lower.Residual.IntegerResponse
meta import DiskCovering.N21.Lower.Residual.IntegerResponse

@[expose] public section

/-! Linear arithmetic shared by the two B13 consumers.  The circuit is
checked on the 78 unit vectors once.  Its interpretation commutes with
every additive homomorphism, so this check identifies the whole linear
map, for arbitrary actual conductances, including zeros and merged pins.
No matrix for an individual original key is stored in the circuit. -/
namespace DiskCovering.N21.Lower.Residual.B13Aggregate
open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B13SeparatorData

def coefficient (k : Fin 78) (i j : Fin 13) : ℤ :=
  (coefficientTable.getD (distance k - 1) #[]).getD (flag k i + flag k j) 0

/-- Three products per chord suffice: the constant, one interval flag,
and the product of its two flags.  This array is shared by every key. -/
def coefficientBasis : Array (Array ℤ) := coefficientTable.map fun row =>
  let a := row.getD 0 0
  let b := row.getD 1 0
  let c := row.getD 2 0
  #[a, b-a, c-2*b+a]

def scalar (p : Fin 78) (d : Fin 3) : ℤ :=
  (coefficientBasis.getD (distance p - 1) #[]).getD d.val 0

inductive Op where
  | term (p : Fin 78) (d : Fin 3)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  deriving DecidableEq

def Op.value {A : Type*} [AddCommGroup A] (input : Fin 78 → A)
    (values : Array A) : Op → A
  | .term p d => scalar p d • input p
  | .add a b => values.getD a 0 + values.getD b 0
  | .sub a b => values.getD a 0 - values.getD b 0

def runFrom {A : Type*} [AddCommGroup A] (input : Fin 78 → A)
    (nodes : List Op) (initial : Array A) : Array A :=
  nodes.foldl (fun values op => values.push (op.value input values)) initial

def run {A : Type*} [AddCommGroup A] (input : Fin 78 → A)
    (nodes : List Op) : Array A := runFrom input nodes #[]

private theorem getD_map_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (values : Array A) (q : ℕ) :
    (values.map f).getD q 0 = f (values.getD q 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases values[q]? <;> simp

private theorem value_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (input : Fin 78 → A) (values : Array A) (op : Op) :
    op.value (fun p => f (input p)) (values.map f) = f (op.value input values) := by
  cases op <;> simp only [Op.value, getD_map_hom, map_zsmul, map_add, map_sub]

theorem runFrom_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (input : Fin 78 → A) (nodes : List Op) (values : Array A) :
    runFrom (fun p => f (input p)) nodes (values.map f) =
      (runFrom input nodes values).map f := by
  induction nodes generalizing values with
  | nil => rfl
  | cons op rest ih =>
      simp only [runFrom, List.foldl_cons]
      rw [value_map, ← Array.map_push]
      change runFrom (fun p => f (input p)) rest
        ((values.push (op.value input values)).map f) = _
      exact ih _

theorem run_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (input : Fin 78 → A) (nodes : List Op) :
    run (fun p => f (input p)) nodes = (run input nodes).map f := by
  simpa only [run, Array.map_empty] using runFrom_map f input nodes #[]

def unitInput (p q : Fin 78) : ℤ := if p = q then 1 else 0

private def pairing (nums : Fin 78 → ℤ) : (Fin 78 → ℤ) →+ ℤ where
  toFun v := ∑ p, nums p * v p
  map_zero' := by simp
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]

private def projection (p : Fin 78) : (Fin 78 → ℤ) →+ ℤ where
  toFun v := v p
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A single basis check proves the circuit for every actual input.
Default reads are included in this statement; a separate structure gate
rejects forward and out-of-range references in the actual program. -/
theorem run_linear (nodes : List Op) (nums : Fin 78 → ℤ) (q : ℕ) :
    (run nums nodes).getD q 0 =
      ∑ p, nums p * (run (unitInput p) nodes).getD q 0 := by
  let input : Fin 78 → (Fin 78 → ℤ) := fun k p => unitInput p k
  have hinput : (fun k => pairing nums (input k)) = nums := by
    funext k
    simp [pairing, input, unitInput, mul_ite]
  have hmain := congrArg (fun a : Array ℤ => a.getD q 0)
    (run_map (pairing nums) input nodes)
  rw [hinput, getD_map_hom] at hmain
  rw [hmain]
  change (∑ p, nums p * (run input nodes).getD q 0 p) = _
  apply Finset.sum_congr rfl
  intro p _
  have hp := congrArg (fun a : Array ℤ => a.getD q 0)
    (run_map (projection p) input nodes)
  rw [getD_map_hom] at hp
  change (run (unitInput p) nodes).getD q 0 = (run input nodes).getD q 0 p at hp
  rw [hp]

/-- The unordered physical chord, with a collapsed pin pair omitted.
The bounds guard makes this total without reducing a bad index modulo 78. -/
def chordIndex (a b : Fin 13) : Option (Fin 78) :=
  if a = b then none else
    let lo := min a.val b.val
    let hi := max a.val b.val
    let q := lo * (25-lo) / 2 + (hi-lo-1)
    if h : q < 78 then some ⟨q,h⟩ else none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chordIndex_basis : ∀ a b : Fin 13, ∀ p : Fin 78,
    (if chordIndex a b = some p then (1 : ℕ) else 0) =
      if a ≠ b then
        (if a = (pairs p).1 ∧ b = (pairs p).2 then 1 else 0) +
        (if a = (pairs p).2 ∧ b = (pairs p).1 then 1 else 0)
      else 0 := by
  native_decide

private theorem chordIndex_weight (a b : Fin 13) (p : Fin 78) (w : ℕ) :
    (if chordIndex a b = some p then w else 0) =
      if a ≠ b then
        (if a = (pairs p).1 ∧ b = (pairs p).2 then w else 0) +
        (if a = (pairs p).2 ∧ b = (pairs p).1 then w else 0)
      else 0 := by
  calc
    _ = w * (if chordIndex a b = some p then 1 else 0) := by
      split_ifs <;> simp
    _ = w * (if a ≠ b then
        (if a = (pairs p).1 ∧ b = (pairs p).2 then 1 else 0) +
        (if a = (pairs p).2 ∧ b = (pairs p).1 then 1 else 0)
      else 0) := by rw [chordIndex_basis]
    _ = _ := by split_ifs <;> simp [Nat.mul_two]

def scatterStep {e : ℕ} (choose : Fin e → Option (Fin 78))
    (weights : Fin e → ℕ) (values : Array ℕ) (k : Fin e) : Array ℕ :=
  match choose k with
  | none => values
  | some p => values.modify p.val (fun old => old + weights k)

private theorem scatterStep_size {e : ℕ} (choose : Fin e → Option (Fin 78))
    (weights : Fin e → ℕ) (values : Array ℕ) (k : Fin e) :
    (scatterStep choose weights values k).size = values.size := by
  unfold scatterStep
  cases choose k <;> simp

private theorem modify_read (values : Array ℕ) (hs : values.size = 78)
    (p i : Fin 78) (w : ℕ) :
    (values.modify p.val (fun old => old+w)).getD i.val 0 =
      values.getD i.val 0 + if p = i then w else 0 := by
  have hi : i.val < values.size := by simpa only [hs] using i.isLt
  have hm : i.val < (values.modify p.val (fun old => old+w)).size := by
    simpa only [Array.size_modify] using hi
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    getElem?_pos (values.modify p.val (fun old => old+w)) i.val hm,
    getElem?_pos values i.val hi]
  simp only [Option.getD_some, Array.getElem_modify hm]
  by_cases h : p = i
  · subst p
    simp
  · have hv : p.val ≠ i.val := fun hval => h (Fin.ext hval)
    simp [h,hv]

private theorem scatterStep_read {e : ℕ} (choose : Fin e → Option (Fin 78))
    (weights : Fin e → ℕ) (values : Array ℕ) (hs : values.size = 78)
    (k : Fin e) (i : Fin 78) :
    (scatterStep choose weights values k).getD i.val 0 =
      values.getD i.val 0 + if choose k = some i then weights k else 0 := by
  unfold scatterStep
  cases h : choose k with
  | none => simp
  | some p => simpa using modify_read values hs p i (weights k)

def scatterList {e : ℕ} (choose : Fin e → Option (Fin 78))
    (weights : Fin e → ℕ) : List (Fin e) → Array ℕ → Array ℕ
  | [],values => values
  | k::rest,values => scatterList choose weights rest (scatterStep choose weights values k)

private theorem scatterList_read {e : ℕ} (choose : Fin e → Option (Fin 78))
    (weights : Fin e → ℕ) (keys : List (Fin e)) (values : Array ℕ)
    (hs : values.size = 78) (i : Fin 78) :
    (scatterList choose weights keys values).getD i.val 0 =
      values.getD i.val 0 + (keys.map
        (fun k => if choose k = some i then weights k else 0)).sum := by
  induction keys generalizing values with
  | nil => simp [scatterList]
  | cons k rest ih =>
      rw [scatterList, ih _ ((scatterStep_size choose weights values k).trans hs),
        scatterStep_read choose weights values hs]
      simp [Nat.add_assoc]

/-- One pass over the role edges; repeated physical anchors add to the
same chord, and coincident endpoints contribute zero. -/
def pushResponse {e : ℕ} (edges : Fin e → Fin 13 × Fin 13)
    (weights : Fin e → ℕ) : Array ℕ :=
  scatterList (fun k => chordIndex (edges k).1 (edges k).2) weights
    (List.finRange e) (Array.replicate 78 0)

theorem pushResponse_read {e : ℕ} (edges : Fin e → Fin 13 × Fin 13)
    (weights : Fin e → ℕ) (p : Fin 78) :
    (pushResponse edges weights).getD p.val 0 =
      DiskCovering.N21.Lower.Residual.IntegerResponse.natEdgeMatrix edges weights (pairs p).1 (pairs p).2 := by
  rw [pushResponse, scatterList_read _ _ _ _ (by simp)]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
    p.isLt, ite_true, Option.getD_some, zero_add]
  rw [← Fin.sum_univ_def]
  unfold DiskCovering.N21.Lower.Residual.IntegerResponse.natEdgeMatrix
  apply Finset.sum_congr rfl
  intro k _
  exact chordIndex_weight (edges k).1 (edges k).2 p (weights k)

/-- Materialize the pins and the role conductances before traversing the edges. -/
def anchorResponse {a e : ℕ} (sourceAnchorIndex : Fin a → Fin 13) (edges : Fin e → Fin a × Fin a)
    (weights : Fin e → ℕ) : Array ℕ :=
  let sourceAnchorIndices := Array.ofFn sourceAnchorIndex
  let conductance := Array.ofFn weights
  pushResponse (fun k => (sourceAnchorIndices.getD (edges k).1.val 0, sourceAnchorIndices.getD (edges k).2.val 0))
    (fun k => conductance.getD k.val 0)

theorem anchorResponse_read {a e : ℕ} (sourceAnchorIndex : Fin a → Fin 13)
    (edges : Fin e → Fin a × Fin a) (weights : Fin e → ℕ) (p : Fin 78) :
    (anchorResponse sourceAnchorIndex edges weights).getD p.val 0 =
      DiskCovering.N21.Lower.Residual.IntegerResponse.natEdgeMatrix (fun k => (sourceAnchorIndex (edges k).1, sourceAnchorIndex (edges k).2))
        weights (pairs p).1 (pairs p).2 := by
  have hanchors : (fun i : Fin a => (Array.ofFn sourceAnchorIndex).getD i.val 0) = sourceAnchorIndex := by
    funext i
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt,
      dite_eq_left, Option.getD_some]
  have hweights : (fun k : Fin e => (Array.ofFn weights).getD k.val 0) = weights := by
    funext k
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, k.isLt,
      dite_eq_left, Option.getD_some]
  unfold anchorResponse
  change (pushResponse
    (fun k => ((fun i : Fin a => (Array.ofFn sourceAnchorIndex).getD i.val 0) (edges k).1,
      (fun i : Fin a => (Array.ofFn sourceAnchorIndex).getD i.val 0) (edges k).2))
    (fun k : Fin e => (Array.ofFn weights).getD k.val 0)).getD p.val 0 = _
  rw [hanchors, hweights, pushResponse_read]

end DiskCovering.N21.Lower.Residual.B13Aggregate
