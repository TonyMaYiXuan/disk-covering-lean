module

public import DiskCovering.N25.Lower.Candidate.SixthSchema
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-! Sparse integer accumulation is only an execution change. A proved
pointwise equality sends its cached matrices to the original dense matrix
specification, and every sixth-order index still reaches rational LDL. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth

open scoped BigOperators

abbrev Event := Mode × (Fin 15 × Fin 15)

def allEvents : List Event :=
  List.finRange 7381 ×ˢ (List.finRange 15 ×ˢ List.finRange 15)

def supported (f : FourierCertificate) (e : Event) : Prop :=
  frequency f e.1 e.2.1.succ ≠ 0 ∧ frequency f e.1 e.2.2.succ ≠ 0

instance (f : FourierCertificate) (e : Event) : Decidable (supported f e) := by
  unfold supported
  infer_instance

def sparseEvents (f : FourierCertificate) : List Event :=
  allEvents.filter (fun e => decide (supported f e))

def entryIndex (i j : Fin 15) : Fin 225 := ⟨i.val*15+j.val,by omega⟩

theorem entryIndex_eq_iff (i j p q : Fin 15) :
    entryIndex i j = entryIndex p q ↔ i=p ∧ j=q := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    have hp := p.isLt
    have hq := q.isLt
    constructor <;> apply Fin.ext <;> simp only [entryIndex] at hv ⊢ <;> omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem allEvents_nodup : allEvents.Nodup :=
  (List.nodup_finRange 7381).product
    ((List.nodup_finRange 15).product (List.nodup_finRange 15))

theorem allEvents_complete : allEvents.toFinset = Finset.univ := by
  ext e
  rcases e with ⟨m, i, j⟩
  simp [allEvents,List.mem_product]

/-- The complete coefficient vector is evaluated once for a matrix. -/
def cachedCoefficients (c : Certificate) (t : Index) : Mode → ℤ :=
  fun m => coefficientNumerator c m t

theorem cachedCoefficients_eq (c : Certificate) (t : Index) :
    cachedCoefficients c t = fun m => coefficientNumerator c m t := rfl

def eventValue (q : Mode → ℤ) (f : FourierCertificate) (e : Event) : ℤ :=
  q e.1 * frequency f e.1 e.2.1.succ * frequency f e.1 e.2.2.succ

def accumulatedEntries (rows : List Event) (q : Mode → ℤ) (f : FourierCertificate) : Array ℤ :=
  DiskCovering.N25.Lower.Candidate.FiniteSums.accumulate rows (fun e => entryIndex e.2.1 e.2.2) (eventValue q f)

theorem accumulatedEntries_spec (c : Certificate) (f : FourierCertificate)
    (t : Index) (i j : Fin 15) :
    (accumulatedEntries (sparseEvents f) (cachedCoefficients c t) f)[(entryIndex i j).val]! =
      matrixNumerator c f t i j := by
  rw [cachedCoefficients_eq]
  unfold accumulatedEntries sparseEvents
  rw [DiskCovering.N25.Lower.Candidate.FiniteSums.accumulate_filter_get allEvents (supported f) _ _ (by
    intro e he
    unfold supported at he
    by_cases hi : frequency f e.1 e.2.1.succ = 0
    · simp [eventValue,hi]
    · have hj : frequency f e.1 e.2.2.succ = 0 := by tauto
      simp [eventValue,hj])]
  rw [DiskCovering.N25.Lower.Candidate.FiniteSums.accumulate_finite allEvents allEvents_nodup allEvents_complete]
  simp only [Fintype.sum_prod_type,entryIndex_eq_iff,eventValue,matrixNumerator]
  simp [ite_and]

def cachedMatrix (rows : List Event) (c : Certificate) (f : FourierCertificate)
    (t : Index) : Matrix (Fin 15) (Fin 15) ℚ :=
  let q := cachedCoefficients c t
  let a := accumulatedEntries rows q f
  fun i j => (a[(entryIndex i j).val]! : ℚ)/(matrixScale : ℚ)

theorem cachedMatrix_eq (c : Certificate) (f : FourierCertificate) (t : Index) :
    cachedMatrix (sparseEvents f) c f t = coefficientMatrix c f t := by
  ext i j
  change ((accumulatedEntries (sparseEvents f) (cachedCoefficients c t) f)[
    (entryIndex i j).val]! : ℚ)/(matrixScale : ℚ) = _
  rw [accumulatedEntries_spec]
  rfl

/-- One support list is shared by all 54,264 matrices; each matrix has an
eager integer array and is then checked by the maintained rational LDL. -/
def checkMatricesFast (c : Certificate) (f : FourierCertificate) : Bool :=
  let rows := sparseEvents f
  checkIndices fun t => Exact.Matrix.RationalLDL.check
    (cachedMatrix rows c f t-(gamma+eta) • (1 : Matrix (Fin 15) (Fin 15) ℚ))

theorem checkMatricesFast_eq (c : Certificate) (f : FourierCertificate) :
    checkMatricesFast c f = checkMatrices c f := by
  simp only [checkMatricesFast, checkMatrices, cachedMatrix_eq]

/-- This partition is computational only. Every multiset belongs to exactly
one block; no symmetry or representative-only positivity is inferred. -/
def matrixShard (t : Index) : Fin 16 :=
  ⟨(t.1.val.map Fin.val).sum % 16, Nat.mod_lt _ (by decide)⟩

def checkMatricesShard (c : Certificate) (f : FourierCertificate) (k : Fin 16) : Bool :=
  let rows := sparseEvents f
  checkIndices fun t =>
    if matrixShard t = k then
      Exact.Matrix.RationalLDL.check (cachedMatrix rows c f t-(gamma+eta) • (1 : Matrix (Fin 15) (Fin 15) ℚ))
    else true

theorem checkMatricesFast_of_shards (c : Certificate) (f : FourierCertificate)
    (h : ∀ k : Fin 16, checkMatricesShard c f k = true) :
    checkMatricesFast c f = true := by
  simp only [checkMatricesFast, checkIndices_eq_true]
  intro t
  have ht := h (matrixShard t)
  simp only [checkMatricesShard, checkIndices_eq_true] at ht
  simpa only [ite_eq_left rfl, ite_true] using ht t

end DiskCovering.N25.Lower.Candidate.Sixth
