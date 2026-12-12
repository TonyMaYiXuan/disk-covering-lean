module

public import DiskCovering.N25.Lower.Candidate.SymmetrySound
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! Materialized array execution and sorted-tuple orbit coverage for the
unchanged D8 candidate certificate gates. Every replacement is connected to
its specification by a full kernel function equality (`@[csimp]`). -/
namespace DiskCovering.N25.Lower.Candidate.Sixth

open scoped BigOperators

@[noinline] def materializeVec {α : Type*} {n : ℕ} (f : Fin n → α) : Vector α n :=
  Vector.ofFn f

theorem materializeVec_get {α : Type*} {n : ℕ} (f : Fin n → α) :
    (materializeVec f).get = f :=
  Exact.Certificate.FiniteTable.vector_get_ofFn f

private def maxCosCached (c : Certificate) (mc : Vector ℕ 3) (r : ℕ) : ℕ :=
  if h : r < 3 then mc.get ⟨r, h⟩ else maxCos c r

private def maxSinCached (c : Certificate) (ms : Vector ℕ 3) (r : ℕ) : ℕ :=
  if h : r < 3 then ms.get ⟨r, h⟩ else maxSin c r

private theorem maxCosCached_eq (c : Certificate) (r : ℕ) :
    maxCosCached c (materializeVec (fun k : Fin 3 => maxCos c k.val)) r = maxCos c r := by
  unfold maxCosCached
  split_ifs with h
  · exact congrFun (materializeVec_get (fun k : Fin 3 => maxCos c k.val)) ⟨r, h⟩
  · rfl

private theorem maxSinCached_eq (c : Certificate) (r : ℕ) :
    maxSinCached c (materializeVec (fun k : Fin 3 => maxSin c k.val)) r = maxSin c r := by
  unfold maxSinCached
  split_ifs with h
  · exact congrFun (materializeVec_get (fun k : Fin 3 => maxSin c k.val)) ⟨r, h⟩
  · rfl

@[no_expose] def checkBudgetFast (c : Certificate) (f : FourierCertificate) : Bool :=
  let mc := materializeVec (fun k : Fin 3 => maxCos c k.val)
  let ms := materializeVec (fun k : Fin 3 => maxSin c k.val)
  decide ((∑ m : Mode,
    (2 * ((maxCosCached c mc (radiusClass c m) : ℚ) + maxSinCached c ms (radiusClass c m) + 4 +
      (roundedCos c m).natAbs + (roundedSin c m).natAbs) / (matrixScale : ℚ)) *
    ∑ i : Fin 15, ((frequency f m i.succ : ℤ) : ℚ) ^ 2) ≤ eta) &&
  decide (∀ m : Mode, ∀ p n : Fin 7,
    (table c (radiusClass c m) p.val n.val).1.natAbs ≤ maxCosCached c mc (radiusClass c m) ∧
    (table c (radiusClass c m) p.val n.val).2.natAbs ≤ maxSinCached c ms (radiusClass c m))

@[csimp] theorem checkBudget_eq_fast : @checkBudget = @checkBudgetFast := by
  funext c f
  unfold checkBudget checkBudgetFast
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [maxCosCached_eq, maxSinCached_eq, roundingError]

end DiskCovering.N25.Lower.Candidate.Sixth

namespace DiskCovering.N25.Lower.Candidate.Sixth.Dihedral
open Geometry.Basic (length)

open scoped BigOperators

private def coverAt (s : Certificate) (t : Index) : Prop :=
  representativeNumber s t < 3504 ∧
    indexAction (witnessAction t) (representativeIndex s (representativeOf s t)) = t

private instance (s : Certificate) (t : Index) : Decidable (coverAt s t) := by
  unfold coverAt; infer_instance

@[no_expose] def checkCoverFast (s : Certificate) : Bool :=
  decide (s.keys.size = 3504 ∧ s.representatives.size = 3504 * 6 ∧
    ∀ j : Fin (3504 * 6), s.representatives[j.val]?.getD 16 < 16) &&
  decide (∀ a0 a1 a2 a3 a4 a5 : Anchor,
    a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    coverAt s (tupleIndex ![a0, a1, a2, a3, a4, a5]))

@[csimp] theorem checkCover_eq_fast : @checkCover = @checkCoverFast := by
  funext s
  unfold checkCover checkCoverFast
  apply congrArg (decide (s.keys.size = 3504 ∧ s.representatives.size = 3504 * 6 ∧
    ∀ j : Fin (3504 * 6), s.representatives[j.val]?.getD 16 < 16) && ·)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact Energy.Simplex.SimplexBernstein.forall_simplexIndex_six_iff (P := coverAt s)

private def hitPos (pm nm : ℕ) (a : Anchor) : ℕ :=
  if pm.testBit a.val && !nm.testBit a.val then 1 else 0

private def hitNeg (pm nm : ℕ) (a : Anchor) : ℕ :=
  if !pm.testBit a.val && nm.testBit a.val then 1 else 0

private theorem hitPos_le (pm nm : ℕ) (a : Anchor) : hitPos pm nm a ≤ 1 := by
  unfold hitPos; split_ifs <;> omega

private theorem hitNeg_le (pm nm : ℕ) (a : Anchor) : hitNeg pm nm a ≤ 1 := by
  unfold hitNeg; split_ifs <;> omega

private theorem hitPos_eq_sign (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (m : Mode) (a : Anchor) :
    hitPos (positiveMask c m) (negativeMask c m) a = if sign c m a = 1 then 1 else 0 := by
  unfold hitPos sign
  cases (positiveMask c m).testBit a.val <;> cases (negativeMask c m).testBit a.val <;> decide

private theorem hitNeg_eq_sign (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (m : Mode) (a : Anchor) :
    hitNeg (positiveMask c m) (negativeMask c m) a = if sign c m a = -1 then 1 else 0 := by
  unfold hitNeg sign
  cases (positiveMask c m).testBit a.val <;> cases (negativeMask c m).testBit a.val <;> decide

private theorem length_filter_eq_sum (xs : List Anchor) (p : Anchor → Prop) [DecidablePred p] :
    (xs.filter (fun a => decide (p a))).length =
      (xs.map (fun a => if p a then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : p a <;> simp [ha, ih, Nat.add_comm]

private def fastCountPair (posM negM : Vector ℕ 7381)
    (a0 a1 a2 a3 a4 a5 : Anchor) (m : Mode) : Fin 49 :=
  let pm := posM.get m
  let nm := negM.get m
  let p := hitPos pm nm a0 + hitPos pm nm a1 + hitPos pm nm a2 +
    hitPos pm nm a3 + hitPos pm nm a4 + hitPos pm nm a5
  let n := hitNeg pm nm a0 + hitNeg pm nm a1 + hitNeg pm nm a2 +
    hitNeg pm nm a3 + hitNeg pm nm a4 + hitNeg pm nm a5
  ⟨p * 7 + n, by
    have := hitPos_le pm nm a0; have := hitPos_le pm nm a1; have := hitPos_le pm nm a2
    have := hitPos_le pm nm a3; have := hitPos_le pm nm a4; have := hitPos_le pm nm a5
    have := hitNeg_le pm nm a0; have := hitNeg_le pm nm a1; have := hitNeg_le pm nm a2
    have := hitNeg_le pm nm a3; have := hitNeg_le pm nm a4; have := hitNeg_le pm nm a5
    omega⟩

private theorem fastCountPair_eq (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (tup : Fin 6 → Anchor) (m : Mode) :
    fastCountPair (materializeVec (positiveMask c)) (materializeVec (negativeMask c))
      (tup 0) (tup 1) (tup 2) (tup 3) (tup 4) (tup 5) m =
      countPair c m (tupleIndex tup) := by
  apply Fin.ext
  have hpm : (materializeVec (positiveMask c)).get m = positiveMask c m :=
    congrFun (materializeVec_get (positiveMask c)) m
  have hnm : (materializeVec (negativeMask c)).get m = negativeMask c m :=
    congrFun (materializeVec_get (negativeMask c)) m
  have hlist : List.ofFn tup = [tup 0, tup 1, tup 2, tup 3, tup 4, tup 5] := by
    simp [List.ofFn_succ, List.ofFn_zero]
  have hp : positiveCount c m (tupleIndex tup) =
      hitPos (positiveMask c m) (negativeMask c m) (tup 0) +
      hitPos (positiveMask c m) (negativeMask c m) (tup 1) +
      hitPos (positiveMask c m) (negativeMask c m) (tup 2) +
      hitPos (positiveMask c m) (negativeMask c m) (tup 3) +
      hitPos (positiveMask c m) (negativeMask c m) (tup 4) +
      hitPos (positiveMask c m) (negativeMask c m) (tup 5) := by
    change ((List.ofFn tup : Multiset Anchor).filter (fun i => sign c m i = 1)).card = _
    rw [hlist, Multiset.filter_coe, Multiset.coe_card, length_filter_eq_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ← hitPos_eq_sign]
    omega
  have hn : negativeCount c m (tupleIndex tup) =
      hitNeg (positiveMask c m) (negativeMask c m) (tup 0) +
      hitNeg (positiveMask c m) (negativeMask c m) (tup 1) +
      hitNeg (positiveMask c m) (negativeMask c m) (tup 2) +
      hitNeg (positiveMask c m) (negativeMask c m) (tup 3) +
      hitNeg (positiveMask c m) (negativeMask c m) (tup 4) +
      hitNeg (positiveMask c m) (negativeMask c m) (tup 5) := by
    change ((List.ofFn tup : Multiset Anchor).filter (fun i => sign c m i = -1)).card = _
    rw [hlist, Multiset.filter_coe, Multiset.coe_card, length_filter_eq_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ← hitNeg_eq_sign]
    omega
  simp only [fastCountPair, countPair, hpm, hnm, hp, hn]

@[noinline] private def precomputedEvents (rows : List Event) (f : FourierCertificate) :
    List (Mode × Fin 225 × ℤ) :=
  rows.map (fun e =>
    (e.1, entryIndex e.2.1 e.2.2, frequency f e.1 e.2.1.succ * frequency f e.1 e.2.2.succ))

@[noinline] private def accumulatePrecomputed
    (evs : List (Mode × Fin 225 × ℤ)) (qVec : Vector ℤ 7381) : Array ℤ :=
  DiskCovering.N25.Lower.Candidate.FiniteSums.accumulate evs (fun x => x.2.1) (fun x => qVec.get x.1 * x.2.2)

private theorem accumulatePrecomputed_eq (rows : List Event) (f : FourierCertificate)
    (qVec : Vector ℤ 7381) :
    accumulatePrecomputed (precomputedEvents rows f) qVec =
      accumulatedEntries rows qVec.get f := by
  unfold accumulatePrecomputed precomputedEvents accumulatedEntries DiskCovering.N25.Lower.Candidate.FiniteSums.accumulate eventValue
  rw [List.foldl_map]
  simp only [mul_assoc]

private def asMatrix {n : ℕ} (M : Fin n → Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := M

@[noinline] private def checkOneRepresentative
    (evs : List (Mode × Fin 225 × ℤ))
    (ker : Exact.Certificate.FiniteTable.FiniteMatrix ℤ 7381 49)
    (posM negM : Vector ℕ 7381)
    (s : Certificate) (r : Representative) : Bool :=
  let a0 := representativeTuple s r 0
  let a1 := representativeTuple s r 1
  let a2 := representativeTuple s r 2
  let a3 := representativeTuple s r 3
  let a4 := representativeTuple s r 4
  let a5 := representativeTuple s r 5
  let qVec := materializeVec (fun m : Mode =>
    ker.get m (fastCountPair posM negM a0 a1 a2 a3 a4 a5 m))
  let acc := accumulatePrecomputed evs qVec
  let mat := Exact.Certificate.FiniteTable.materialize (fun i j : Fin 15 =>
    (acc[(entryIndex i j).val]! : ℚ) / (matrixScale : ℚ) -
      if i = j then delta else 0)
  Exact.Matrix.RationalLDL.check (asMatrix mat.get)

private theorem checkOneRepresentative_eq
    (rows : List Event) (kernels : Mode → Fin 49 → ℤ)
    (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate)
    (r : Representative) :
    checkOneRepresentative (precomputedEvents rows f)
      (Exact.Certificate.FiniteTable.materialize kernels)
      (materializeVec (positiveMask c))
      (materializeVec (negativeMask c)) s r =
    Exact.Matrix.RationalLDL.check (preparedMatrix rows kernels c f
      (representativeIndex s r) - delta • (1 : Matrix (Fin 15) (Fin 15) ℚ)) := by
  unfold checkOneRepresentative
  dsimp only
  apply congrArg Exact.Matrix.RationalLDL.check
  have hmat := Exact.Certificate.FiniteTable.materialize_get (fun i j : Fin 15 =>
    ((accumulatePrecomputed (precomputedEvents rows f)
      (materializeVec (fun m : Mode =>
        (Exact.Certificate.FiniteTable.materialize kernels).get m
          (fastCountPair (materializeVec (positiveMask c)) (materializeVec (negativeMask c))
            (representativeTuple s r 0) (representativeTuple s r 1)
            (representativeTuple s r 2) (representativeTuple s r 3)
            (representativeTuple s r 4) (representativeTuple s r 5) m))))[(entryIndex i j).val]! : ℚ) /
      (matrixScale : ℚ) - if i = j then delta else 0)
  have hq : (materializeVec (fun m : Mode =>
      (Exact.Certificate.FiniteTable.materialize kernels).get m
        (fastCountPair (materializeVec (positiveMask c)) (materializeVec (negativeMask c))
          (representativeTuple s r 0) (representativeTuple s r 1)
          (representativeTuple s r 2) (representativeTuple s r 3)
          (representativeTuple s r 4) (representativeTuple s r 5) m))).get =
      preparedCoefficients kernels c (representativeIndex s r) := by
    rw [materializeVec_get, Exact.Certificate.FiniteTable.materialize_get]
    funext m
    rw [fastCountPair_eq c (representativeTuple s r) m]
    simp only [preparedCoefficients, representativeIndex]
  ext i j
  have hij_val := congrFun (congrFun hmat i) j
  dsimp only [asMatrix]
  rw [hij_val, accumulatePrecomputed_eq, hq]
  change _ = preparedMatrix rows kernels c f (representativeIndex s r) i j -
      delta * (1 : Matrix (Fin 15) (Fin 15) ℚ) i j
  by_cases hij : i = j <;>
    simp [preparedMatrix, Matrix.one_apply, hij]

@[no_expose] def checkRepresentativesFast (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate)
    (s : Certificate) : Bool :=
  let rows := sparseEvents f
  let evs := precomputedEvents rows f
  let ker := Exact.Certificate.FiniteTable.materialize (compiledTables c)
  let posM := materializeVec (positiveMask c)
  let negM := materializeVec (negativeMask c)
  checkIndices fun r : Representative => checkOneRepresentative evs ker posM negM s r

@[csimp] theorem checkRepresentatives_eq_fast :
    @checkRepresentatives = @checkRepresentativesFast := by
  funext c f s
  unfold checkRepresentatives checkRepresentativesFast
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [checkIndices_eq_true, checkOneRepresentative_eq]

end DiskCovering.N25.Lower.Candidate.Sixth.Dihedral
