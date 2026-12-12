module

public import DiskCovering.N25.Lower.Candidate.SixthMatrix

@[expose] public section

/-! Shared 49-entry mode kernels and one sparse scatter per matrix.
The complete 7,381-by-49 integer kernel is prepared once, before the
representative loop. No matrix entry rescans the Fourier dictionary. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth

open scoped BigOperators

private theorem card_filter_le_card {α : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p] : (s.filter p).card ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : p a <;> simp [ha] at * <;> omega

theorem positiveCount_le (c : Certificate) (m : Mode) (t : Index) :
    positiveCount c m t ≤ 6 := by
  have hc : t.1.val.card = 6 := t.1.property
  exact (card_filter_le_card t.1.val (fun i => sign c m i = 1)).trans_eq hc

theorem negativeCount_le (c : Certificate) (m : Mode) (t : Index) :
    negativeCount c m t ≤ 6 := by
  have hc : t.1.val.card = 6 := t.1.property
  exact (card_filter_le_card t.1.val (fun i => sign c m i = -1)).trans_eq hc

def countPair (c : Certificate) (m : Mode) (t : Index) : Fin 49 :=
  ⟨positiveCount c m t*7+negativeCount c m t,
    by have := positiveCount_le c m t; have := negativeCount_le c m t; omega⟩

def compiledRow (c : Certificate) (m : Mode) : Fin 49 → ℤ :=
  fun k : Fin 49 =>
    roundedCos c m*(table c (radiusClass c m) (k.val/7) (k.val%7)).1 +
    roundedSin c m*(table c (radiusClass c m) (k.val/7) (k.val%7)).2 -
    remainder c m*tableScale

def compiledTables (c : Certificate) : Mode → Fin 49 → ℤ :=
  compiledRow c

def preparedCoefficients (kernels : Mode → Fin 49 → ℤ) (c : Certificate)
    (t : Index) : Mode → ℤ :=
  fun m => kernels m (countPair c m t)

theorem preparedCoefficients_eq (c : Certificate) (t : Index) :
    preparedCoefficients (compiledTables c) c t = cachedCoefficients c t := by
  rw [cachedCoefficients_eq]
  funext m
  have hp := positiveCount_le c m t
  have hn := negativeCount_le c m t
  have hd : (positiveCount c m t*7+negativeCount c m t)/7 = positiveCount c m t := by omega
  have hm : (positiveCount c m t*7+negativeCount c m t)%7 = negativeCount c m t := by omega
  simp only [preparedCoefficients,compiledTables,compiledRow,countPair,
    coefficientNumerator,hd,hm]

def preparedMatrix (rows : List Event) (kernels : Mode → Fin 49 → ℤ)
    (c : Certificate) (f : FourierCertificate) (t : Index) :
    Matrix (Fin 15) (Fin 15) ℚ :=
  let q := preparedCoefficients kernels c t
  let a := accumulatedEntries rows q f
  fun i j => (a[(entryIndex i j).val]! : ℚ)/(matrixScale : ℚ)

theorem preparedMatrix_eq (c : Certificate) (f : FourierCertificate) (t : Index) :
    preparedMatrix (sparseEvents f) (compiledTables c) c f t = coefficientMatrix c f t := by
  unfold preparedMatrix
  rw [preparedCoefficients_eq]
  exact cachedMatrix_eq c f t

end DiskCovering.N25.Lower.Candidate.Sixth
