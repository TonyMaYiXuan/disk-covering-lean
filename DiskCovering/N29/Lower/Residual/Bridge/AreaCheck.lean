module

public import DiskCovering.N29.Lower.Residual.Bridge.AreaCells
public import DiskCovering.N29.Lower.Residual.Bridge.RealBank

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
open DiskCovering.N29.Lower.Residual.Receiver (edges outer shell)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open scoped Classical Fin.NatCast
noncomputable section
abbrev Id := Fin 281
def ids := (Exact.Certificate.PackedData.decode srcIds).getD #[]
def src (i : Id) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id := (((ids.getD i.val 0).toNat:ℕ):DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id)
def blocks := costBlocks.map (fun b => (Exact.Certificate.PackedData.decode b).getD #[])
def coin (i : Id) (e : Tag) : ℤ :=
  let a := 347*i.val+e.val
  (blocks.getD (a/2048) #[]).getD (a%2048) 0
def check (i : Id) :=
  let g := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt (src i)
  let b := row g
  decide (triangleRows g) && (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric (coin i) b && Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.pd (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined chargeQ (coin i) b))
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

theorem excluded (i : Id) (verified : check i=true) (R : Physical D x g) (T : Remaining D Q hb x)
    (f : Bool) (hits : sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt (src i)) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : False := by
  unfold check at verified
  dsimp only at verified
  obtain ⟨tri,rest⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨sum,pd⟩ := Bool.and_eq_true_iff.mp rest
  have rows : triangleRows (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt (src i)) := of_decide_eq_true tri
  obtain ⟨z,obj,actual⟩ := realization R T f ok A M W hu hn P hs (hits.symm ▸ rows)
  rw [hits] at actual
  exact Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.expense z M.covering.1 hu actual sum pd obj

end

section FastCertificate
open scoped BigOperators Matrix Fin.NatCast
open Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form (Atom Terms)

/-! ### Exact rational LDL soundness from strict rational positive definiteness -/

private theorem ldl_check_of_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hSym : ∀ i j, A i j = A j i)
    (hPD : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * A i j * x j) :
    Exact.Matrix.RationalLDL.check A = true := by
  let Inv (k : ℕ) (s : Exact.Matrix.RationalLDL.State n) : Prop :=
    Exact.Matrix.FiniteMatrixCertificate.UnitLower s.lower ∧
    (∀ i j : Fin n, k ≤ j.val → s.lower i j = if i = j then 1 else 0) ∧
    (∀ j : Fin n, j.val < k → 0 < s.pivots j) ∧
    (∀ i j : Fin n, j.val < k →
      A i j = ∑ t : Fin n, if t.val < k then s.lower i t * s.pivots t * s.lower j t else 0)
  have hInv : ∀ k, k ≤ n → Inv k (Exact.Matrix.RationalLDL.run A k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨fun i => by simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial],
        fun i j hij => by simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial, ne_of_lt hij]⟩,
        fun i j _ => by simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial, Matrix.one_apply],
        fun j hj => by omega,
        fun i j hj => by omega⟩
    | succ k ih =>
      intro hkn
      have hk : k < n := by omega
      obtain ⟨hUnit, hTail, hPos, hFact⟩ := ih (by omega)
      let s := Exact.Matrix.RationalLDL.run A k
      let k' : Fin n := ⟨k, hk⟩
      have hk'val : k'.val = k := rfl
      have hStepEq : Exact.Matrix.RationalLDL.run A (k + 1) = Exact.Matrix.RationalLDL.step A s k' := by
        simp [Exact.Matrix.RationalLDL.run, hk, s, k']
      rw [hStepEq]
      let piv : ℚ := A k' k' - ∑ j : Fin n, if j.val < k then s.lower k' j * s.lower k' j * s.pivots j else 0
      -- Prove 0 < piv using x = (s.lowerᵀ)⁻¹ * e_{k'}
      have hUnitL : IsUnit s.lower := Exact.Matrix.RationalLDL.unitLower_isUnit s.lower hUnit
      have hUnitLT : IsUnit s.lower.transpose := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hUnitL
      let x : Fin n → ℚ := s.lower.transpose⁻¹.mulVec (Pi.single k' (1 : ℚ))
      have hLTx : s.lower.transpose.mulVec x = Pi.single k' (1 : ℚ) := by
        simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnitLT),
          Matrix.one_mulVec]
      have hx_ne : x ≠ 0 := by
        intro hx0
        have h0 : (s.lower.transpose.mulVec x) k' = 0 := by simp [hx0]
        rw [hLTx] at h0
        simp at h0
      have hx_tail : ∀ j : Fin n, k ≤ j.val → x j = if j = k' then 1 else 0 := by
        intro j hj
        have h1 := congrFun hLTx j
        have h2 : (s.lower.transpose.mulVec x) j = x j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Finset.sum_eq_single j]
          · rw [hTail j j hj, ite_eq_left rfl, one_mul]
          · intro b _ hbj
            rw [hTail b j hj, ite_eq_right hbj, zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ j)).elim
        rw [h2] at h1
        simpa [Pi.single_apply, eq_comm] using h1
      have hxk : x k' = 1 := by simpa using hx_tail k' (le_refl k)
      have hx_lt_zero : ∀ t : Fin n, t.val < k → ∑ i : Fin n, s.lower i t * x i = 0 := by
        intro t ht
        have h1 := congrFun hLTx t
        have hne : t ≠ k' := fun h => by subst h; omega
        rw [Pi.single_eq_of_ne hne] at h1
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h1
      have hQuadEq : ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j = piv := by
        have hTerm (i j : Fin n) :
            x i * A i j * x j =
              (if i = k' ∧ j = k' then A k' k' - ∑ t : Fin n, if t.val < k then s.lower k' t * s.pivots t * s.lower k' t else 0 else 0) +
              ∑ t : Fin n, if t.val < k then (s.lower i t * x i) * s.pivots t * (s.lower j t * x j) else 0 := by
          by_cases hik : k < i.val
          · have hxi : x i = 0 := by
              have h := hx_tail i (by omega)
              have hne : i ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
              rwa [ite_eq_right hne] at h
            have hne : ¬(i = k' ∧ j = k') := fun h => by have := congrArg Fin.val h.1; omega
            simp [hxi, hne]
          · by_cases hjk : k < j.val
            · have hxj : x j = 0 := by
                have h := hx_tail j (by omega)
                have hne : j ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
                rwa [ite_eq_right hne] at h
              have hne : ¬(i = k' ∧ j = k') := fun h => by have := congrArg Fin.val h.2; omega
              simp [hxj, hne]
            · by_cases hboth : i = k' ∧ j = k'
              · rcases hboth with ⟨rfl, rfl⟩
                simp only [and_self, ite_true, hxk, one_mul, mul_one, sub_add_cancel]
              · have hAij : A i j = ∑ t : Fin n, if t.val < k then s.lower i t * s.pivots t * s.lower j t else 0 := by
                  by_cases hjlt : j.val < k
                  · exact hFact i j hjlt
                  · have hj_eq : j = k' := Fin.ext (by omega)
                    have hilt : i.val < k := by
                      by_contra h
                      exact hboth ⟨Fin.ext (by omega), hj_eq⟩
                    rw [hSym i j, hFact j i hilt]
                    refine Finset.sum_congr rfl fun t _ => ?_
                    split_ifs <;> ring
                rw [ite_eq_right hboth, zero_add, hAij, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                split_ifs <;> ring
        calc ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j
            = ∑ i : Fin n, ∑ j : Fin n,
                ((if i = k' ∧ j = k' then A k' k' - ∑ t : Fin n, if t.val < k then s.lower k' t * s.pivots t * s.lower k' t else 0 else 0) +
                 ∑ t : Fin n, if t.val < k then (s.lower i t * x i) * s.pivots t * (s.lower j t * x j) else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hTerm i j
          _ = (∑ i : Fin n, ∑ j : Fin n, if i = k' ∧ j = k' then A k' k' - ∑ t : Fin n, if t.val < k then s.lower k' t * s.pivots t * s.lower k' t else 0 else 0) +
              (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, if t.val < k then (s.lower i t * x i) * s.pivots t * (s.lower j t * x j) else 0) := by
              simp only [Finset.sum_add_distrib]
          _ = piv + 0 := by
              congr 1
              · rw [Finset.sum_eq_single k']
                · rw [Finset.sum_eq_single k']
                  · simp only [and_self, ite_true, piv]
                    congr 1
                    refine Finset.sum_congr rfl fun t _ => ?_
                    split_ifs <;> ring
                  · intro j _ hjk; simp [hjk]
                  · intro hmem; exact (hmem (Finset.mem_univ k')).elim
                · intro i _ hik; simp [hik]
                · intro hmem; exact (hmem (Finset.mem_univ k')).elim
              · have hSwap : (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
                    if t.val < k then (s.lower i t * x i) * s.pivots t * (s.lower j t * x j) else 0) =
                    ∑ t : Fin n, if t.val < k then
                      (∑ i : Fin n, s.lower i t * x i) * s.pivots t * (∑ j : Fin n, s.lower j t * x j) else 0 := by
                  rw [Finset.sum_comm]
                  conv_lhs =>
                    arg 2; ext j
                    rw [Finset.sum_comm]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  by_cases ht : t.val < k
                  · simp only [ht, ite_true, Finset.sum_mul, Finset.mul_sum]
                  · simp [ht]
                rw [hSwap]
                refine Finset.sum_eq_zero fun t _ => ?_
                by_cases ht : t.val < k
                · simp [ht, hx_lt_zero t ht]
                · simp [ht]
          _ = piv := add_zero piv
      have hPivPos : 0 < piv := hQuadEq ▸ hPD x hx_ne
      have hPivNe : piv ≠ 0 := ne_of_gt hPivPos
      have hPivFin : (A k' k' - ∑ x : Fin n, if x < k' then s.lower k' x * s.lower k' x * s.pivots x else 0) = piv := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · dsimp only [Exact.Matrix.RationalLDL.step]
          by_cases hik : i = k'
          · simp [hik]
          · simp only [hik, ite_false]; exact hUnit.1 i
        · dsimp only [Exact.Matrix.RationalLDL.step]
          by_cases hjk : j = k'
          · subst hjk
            have hne : i ≠ k' := ne_of_lt hij
            have hnot : ¬k' < i := not_lt_of_gt hij
            simp [hne, hnot]
          · simp only [hjk, ite_false]; exact hUnit.2 i j hij
      · intro i j hj
        have hjk : j ≠ k' := fun h => by have := congrArg Fin.val h; omega
        simp only [Exact.Matrix.RationalLDL.step, hjk, ite_false]
        exact hTail i j (by omega)
      · intro j hj
        dsimp only [Exact.Matrix.RationalLDL.step]
        by_cases hjk : j = k'
        · subst hjk
          rw [Function.update_self]
          exact hPivPos
        · rw [Function.update_of_ne hjk]
          have hjlt : j.val < k := by
            have hne : j.val ≠ k := fun h => hjk (Fin.ext (by omega))
            omega
          exact hPos j hjlt
      · intro i j hj
        by_cases hjk : j = k'
        · subst hjk
          have hSumSplit : (∑ t : Fin n, if t.val < k + 1 then
              (Exact.Matrix.RationalLDL.step A s k').lower i t * (Exact.Matrix.RationalLDL.step A s k').pivots t * (Exact.Matrix.RationalLDL.step A s k').lower k' t else 0) =
              (∑ t : Fin n, if t.val < k then s.lower i t * s.pivots t * s.lower k' t else 0) +
              (Exact.Matrix.RationalLDL.step A s k').lower i k' * piv * 1 := by
            have hEach (t : Fin n) :
                (if t.val < k + 1 then
                  (Exact.Matrix.RationalLDL.step A s k').lower i t * (Exact.Matrix.RationalLDL.step A s k').pivots t * (Exact.Matrix.RationalLDL.step A s k').lower k' t else 0) =
                (if t.val < k then s.lower i t * s.pivots t * s.lower k' t else 0) +
                (if t = k' then (Exact.Matrix.RationalLDL.step A s k').lower i k' * piv * 1 else 0) := by
              by_cases htk' : t = k'
              · subst htk'
                have hlt : k'.val < k + 1 := by omega
                have hnot : ¬k'.val < k := by omega
                have hLkk : (Exact.Matrix.RationalLDL.step A s k').lower k' k' = 1 := by simp [Exact.Matrix.RationalLDL.step]
                have hPkk : (Exact.Matrix.RationalLDL.step A s k').pivots k' = piv := by simp [Exact.Matrix.RationalLDL.step, hPivFin]
                rw [ite_eq_left hlt, ite_eq_right hnot, ite_eq_left rfl, zero_add, hLkk, hPkk]
              · have hlt_iff : t.val < k + 1 ↔ t.val < k := by
                  have hne : t.val ≠ k := fun h => htk' (Fin.ext (by omega))
                  omega
                by_cases htk : t.val < k
                · have htk1 : t.val < k + 1 := hlt_iff.mpr htk
                  simp [Exact.Matrix.RationalLDL.step, htk', htk, htk1]
                · have htk1 : ¬t.val < k + 1 := fun h => htk (hlt_iff.mp h)
                  simp [htk', htk, htk1]
            simp_rw [hEach, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [hSumSplit]
          by_cases hij : i = k'
          · subst hij
            have hLii : (Exact.Matrix.RationalLDL.step A s k').lower k' k' = 1 := by simp [Exact.Matrix.RationalLDL.step]
            rw [hLii]
            dsimp only [piv]
            have hOrd : (∑ t : Fin n, if t.val < k then s.lower k' t * s.lower k' t * s.pivots t else 0) =
                (∑ t : Fin n, if t.val < k then s.lower k' t * s.pivots t * s.lower k' t else 0) := by
              refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
            rw [hOrd]; ring
          · by_cases hlt : k' < i
            · have hLij : (Exact.Matrix.RationalLDL.step A s k').lower i k' =
                  (A i k' - ∑ t : Fin n, if t.val < k then s.lower i t * s.lower k' t * s.pivots t else 0) / piv := by
                simp only [Exact.Matrix.RationalLDL.step, ite_true, hij, ite_false, hlt]
                rfl
              rw [hLij, mul_one, div_mul_cancel₀ _ hPivNe]
              have hOrd : (∑ t : Fin n, if t.val < k then s.lower i t * s.lower k' t * s.pivots t else 0) =
                  (∑ t : Fin n, if t.val < k then s.lower i t * s.pivots t * s.lower k' t else 0) := by
                refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
              rw [hOrd]; ring
            · have hil : i.val < k := by
                have hle : i.val ≤ k'.val := Nat.le_of_not_lt hlt
                have hne : i.val ≠ k'.val := fun h => hij (Fin.ext h)
                omega
              have hLij : (Exact.Matrix.RationalLDL.step A s k').lower i k' = 0 := by
                simp [Exact.Matrix.RationalLDL.step, hij, hlt]
              rw [hLij, zero_mul, zero_mul, add_zero, hSym i k', hFact k' i hil]
              refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
        · have hjlt : j.val < k := by
            have hne : j.val ≠ k := fun h => hjk (Fin.ext (by omega))
            omega
          rw [hFact i j hjlt]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases htk' : t = k'
          · subst htk'
            have hnot : ¬k'.val < k := by omega
            have hlt1 : k'.val < k + 1 := by omega
            have hLjk : (Exact.Matrix.RationalLDL.step A s k').lower j k' = 0 := by
              have hnotlt : ¬k' < j := by show ¬k < j.val; omega
              simp [Exact.Matrix.RationalLDL.step, hjk, hnotlt]
            rw [ite_eq_right hnot, ite_eq_left hlt1, hLjk, mul_zero]
          · have hlt_iff : t.val < k + 1 ↔ t.val < k := by
              have hne : t.val ≠ k := fun h => htk' (Fin.ext (by omega))
              omega
            by_cases htk : t.val < k
            · have htk1 : t.val < k + 1 := hlt_iff.mpr htk
              simp only [Exact.Matrix.RationalLDL.step, htk', htk, htk1, ite_true, ite_false]
              rw [Function.update_of_ne htk']
            · have htk1 : ¬t.val < k + 1 := fun h => htk (hlt_iff.mp h)
              simp [htk, htk1]
  obtain ⟨hUnit, _, hPos, hFact⟩ := hInv n (le_refl n)
  unfold Exact.Matrix.RationalLDL.check Exact.Matrix.RationalLDL.final
  simp only [Bool.and_eq_true]
  refine ⟨⟨(Exact.Matrix.FiniteMatrixCertificate.unitLowerCheck_eq_true_iff _).mpr hUnit,
    (Exact.Matrix.FiniteMatrixCertificate.matrixEqb_eq_true_iff _ _).mpr ?_⟩,
    (Exact.Matrix.FiniteMatrixCertificate.allFin_eq_true_iff _).mpr fun i => hPos i i.isLt⟩
  ext i j
  rw [hFact i j j.isLt]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [t.isLt]

/-! ### Cached row builder and fast numeric / triangle checks -/

private def swPhasesArr : Array ℤ := (Exact.Certificate.PackedData.decode sourcePhases).getD #[]

private def swVec : Vector Phase 8 := Vector.ofFn fun k =>
  let x := fun j => swPhasesArr.getD (7 * k.val + j) 0
  ⟨(x 0 : ℚ) / 10 ^ 9, (x 1 : ℚ) / 10 ^ 9, x 2, x 3,
    (x 4 : ℚ) / 10 ^ 12, (x 5 : ℚ) / 10 ^ 12, (x 6 : ℚ) / 10 ^ 12⟩

private theorem swVec_get (k : Fin 8) : swVec.get k = sourceWindow k := by
  simp only [swVec, swPhasesArr, sourceWindow]
  exact congrFun (Exact.Certificate.FiniteTable.vector_get_ofFn _) k

private def swInterceptInt : Vector ℤ 8 := Vector.ofFn fun k =>
  -(swPhasesArr.getD (7 * k.val + 6) 0) + swPhasesArr.getD (7 * k.val + 4) 0 + swPhasesArr.getD (7 * k.val + 5) 0

private theorem swInterceptInt_get (k : Fin 8) :
    ((swInterceptInt.get k : ℤ) : ℚ) / 10 ^ 12 = (sourceWindow k).intercept := by
  have h := congrFun (Exact.Certificate.FiniteTable.vector_get_ofFn (fun k : Fin 8 =>
    -(swPhasesArr.getD (7 * k.val + 6) 0) + swPhasesArr.getD (7 * k.val + 4) 0 + swPhasesArr.getD (7 * k.val + 5) 0)) k
  dsimp only [swInterceptInt]
  rw [h]
  unfold sourceWindow Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase.intercept swPhasesArr
  dsimp only
  push_cast
  ring

private def tripsVec (g : Run → ℕ) : Vector T 28 :=
  let a := (trips g).toArray
  Vector.ofFn fun j => a.getD j.val (0, 0, 0)

private theorem tripsVec_get (g : Run → ℕ) (j : F) : (tripsVec g).get j = face g j := by
  have h := congrFun (Exact.Certificate.FiniteTable.vector_get_ofFn (fun j : F => (trips g).toArray.getD j.val (0, 0, 0))) j
  dsimp only [tripsVec]
  rw [h]
  unfold face Array.getD
  simp only [List.size_toArray]
  by_cases hj : j.val < (trips g).length
  · simp [hj]
  · simp [hj]

private def triFast (g : Run → ℕ) (tr : Vector T 28) : Bool :=
  let F := centers g
  (List.finRange 28).all fun j => decide (siteSet (tr.get j) ∈ F)

private theorem triFast_sound (g : Run → ℕ) (h : triFast g (tripsVec g) = true) :
    decide (triangleRows g) = true := by
  apply decide_eq_true
  intro j
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  rw [tripsVec_get] at hj
  exact of_decide_eq_true hj

private def edgesCached (tr : Vector T 28) (j : F) (k : Fin 3) :=
  Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.atom (.sq (w j) (node (atSite (tr.get j) k)))

private def rowCached (tr : Vector T 28) (sw : Vector Phase 8) (e : Tag) : Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.CellN 72 :=
  let a := e.val
  if a < 34 then
    let i : Slot := ((a / 2 : ℕ) : Slot)
    ⟨Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.atom (.sq (q i) (o (if a % 2 = 0 then i else i + 1))), 1, 0, false⟩
  else if a < 118 then
    let j : F := (((a - 34) / 3 : ℕ) : F)
    let k : Fin 3 := ((a - 34 : ℕ) : Fin 3)
    ⟨edgesCached tr j k, 1, 0, false⟩
  else if a < 121 then
    if a = 118 then ⟨poly o, 39 * (13 / 10), 0, false⟩
    else ⟨poly (fun j => s (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)), 11 * (13 / 10), 0, false⟩
  else if a < 257 then
    let i : Slot := (((a - 121) / 8 : ℕ) : Slot)
    let k : Fin 8 := ((a - 121 : ℕ) : Fin 8)
    let j := i + ((k.val + 1 : ℕ) : Slot)
    let p := sw.get k
    ⟨Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-p.c) (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.atom (.scalar (q i) (q j))) ++
      Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-p.s) (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.atom (.determinant (q i) (q j))), 0, p.intercept, false⟩
  else if a < 313 then
    let j : F := (((a - 257) / 2 : ℕ) : F)
    let k : Fin 2 := ((a - 257 : ℕ) : Fin 2)
    ⟨edgesCached tr j k.succ ++ Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-1) (edgesCached tr j 0), 0, 0, true⟩
  else if a < 330 then
    let i : Slot := ((a - 313 : ℕ) : Slot)
    ⟨Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.atom (.sq (q i) (o i)) ++ Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-1) (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.atom (.sq (q i) (o (i + 1)))), 0, 0, true⟩
  else
    let i : Slot := ((a - 330 : ℕ) : Slot)
    ⟨Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.atom (.scalar (q i) (q i)), 0, 1, true⟩

private theorem rowCached_eq (g : Run → ℕ) : rowCached (tripsVec g) swVec = row g := by
  funext e
  have htr : ∀ j, (tripsVec g).get j = face g j := tripsVec_get g
  have hsw : ∀ k, swVec.get k = sourceWindow k := swVec_get
  unfold rowCached row edgesCached edges
  simp only [htr, hsw]

private def numericFast (i : Id) : Bool :=
  let c := coin i
  let nonneg := (List.finRange 347).all fun e => if e.val < 257 then decide (0 ≤ c e) else true
  let rate10 : ℤ :=
    (List.finRange 347).foldl (fun acc e =>
      let a := e.val
      if a < 118 then acc + 10 * c e
      else if a = 118 then acc + 507 * c e
      else if a < 121 then acc + 143 * c e
      else acc) 0
  let fee12 : ℤ :=
    (List.finRange 347).foldl (fun acc e =>
      let a := e.val
      if 121 ≤ a && a < 257 then
        let k : Fin 8 := ⟨(a - 121) % 8, Nat.mod_lt _ (by decide)⟩
        acc + c e * swInterceptInt.get k
      else if 330 ≤ a then acc + 1000000000000 * c e
      else acc) 0
  let rateQ : ℚ := (rate10 : ℚ) / 10
  let feeQ : ℚ := (fee12 : ℚ) / 10 ^ 12
  nonneg && decide (0 ≤ rate10) && decide (rateQ * Root.cap ^ 2 + feeQ < Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D * floorCharge)

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (acc : ℤ) :
    l.foldl (fun s x => s + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private theorem foldl_finRange_eq_sum {m : ℕ} (f : Fin m → ℤ) :
    (List.finRange m).foldl (fun s x => s + f x) 0 = ∑ x : Fin m, f x := by
  rw [foldl_add_eq_sum, zero_add, Fin.sum_univ_def]

private theorem foldl_congr {α β : Type*} (l : List α) (f g : β → α → β) (h : ∀ b a, f b a = g b a) (init : β) :
    l.foldl f init = l.foldl g init := by
  have hfg : f = g := funext fun b => funext fun a => h b a
  rw [hfg]

private theorem numericFast_sound (i : Id) (g : Run → ℕ) (h : numericFast i = true) :
    Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric (coin i) (row g) = true := by
  unfold numericFast at h
  dsimp only at h
  obtain ⟨hLeft, hStrict⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hNonneg, hRatePos⟩ := Bool.and_eq_true_iff.mp hLeft
  have hNonneg' : ∀ e : Tag, (row g e).signed = false → 0 ≤ coin i e := by
    intro e hs
    have hlt : e.val < 257 := by
      unfold row at hs
      dsimp only at hs
      split_ifs at hs <;> omega
    have he := List.all_eq_true.mp hNonneg e (List.mem_finRange e)
    simp only [hlt, ite_true, decide_eq_true_eq] at he
    exact he
  let fr : Tag → ℤ := fun e =>
    if e.val < 118 then 10 * coin i e
    else if e.val = 118 then 507 * coin i e
    else if e.val < 121 then 143 * coin i e
    else 0
  have hFoldR : (List.finRange 347).foldl (fun acc e =>
      let a := e.val
      if a < 118 then acc + 10 * coin i e
      else if a = 118 then acc + 507 * coin i e
      else if a < 121 then acc + 143 * coin i e
      else acc) 0 = ∑ e : Tag, fr e := by
    rw [← foldl_finRange_eq_sum fr]
    exact foldl_congr _ _ _ (fun acc e => by dsimp only [fr]; split_ifs <;> ring) 0
  have hRateEq : Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate (coin i) (row g) = ((∑ e : Tag, fr e : ℤ) : ℚ) / 10 := by
    unfold Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold row
    dsimp only [fr]
    split_ifs <;> first | omega | (push_cast; ring)
  let ff : Tag → ℤ := fun e =>
    if 121 ≤ e.val ∧ e.val < 257 then
      coin i e * swInterceptInt.get ⟨(e.val - 121) % 8, Nat.mod_lt _ (by decide)⟩
    else if 330 ≤ e.val then 1000000000000 * coin i e
    else 0
  have hFoldF : (List.finRange 347).foldl (fun acc e =>
      let a := e.val
      if 121 ≤ a && a < 257 then
        let k : Fin 8 := ⟨(a - 121) % 8, Nat.mod_lt _ (by decide)⟩
        acc + coin i e * swInterceptInt.get k
      else if 330 ≤ a then acc + 1000000000000 * coin i e
      else acc) 0 = ∑ e : Tag, ff e := by
    rw [← foldl_finRange_eq_sum ff]
    refine foldl_congr _ _ _ (fun acc e => ?_) 0
    dsimp only [ff]
    by_cases h1 : 121 ≤ e.val ∧ e.val < 257
    · simp [h1.1, h1.2]
    · have hb : (decide (121 ≤ e.val) && decide (e.val < 257)) = false := by
        cases h121 : decide (121 ≤ e.val)
        · rfl
        · cases h257 : decide (e.val < 257)
          · rfl
          · exact (h1 ⟨of_decide_eq_true h121, of_decide_eq_true h257⟩).elim
      simp only [hb, Bool.false_eq_true, ite_false, h1]
      split_ifs <;> ring
  have hFeeEq : Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee (coin i) (row g) = ((∑ e : Tag, ff e : ℤ) : ℚ) / 10 ^ 12 := by
    unfold Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold row
    dsimp only [ff]
    by_cases h34 : e.val < 34
    · have h1 : ¬(121 ≤ e.val ∧ e.val < 257) := by omega
      have h2 : ¬330 ≤ e.val := by omega
      rw [ite_eq_left h34, ite_eq_right h1, ite_eq_right h2]
      change (coin i e : ℚ) * (0 : ℚ) = ((0 : ℤ) : ℚ) / 10 ^ 12
      norm_num
    · by_cases h118 : e.val < 118
      · have h1 : ¬(121 ≤ e.val ∧ e.val < 257) := by omega
        have h2 : ¬330 ≤ e.val := by omega
        rw [ite_eq_right h34, ite_eq_left h118, ite_eq_right h1, ite_eq_right h2]
        change (coin i e : ℚ) * (0 : ℚ) = ((0 : ℤ) : ℚ) / 10 ^ 12
        norm_num
      · by_cases h121 : e.val < 121
        · have h1 : ¬(121 ≤ e.val ∧ e.val < 257) := by omega
          have h2 : ¬330 ≤ e.val := by omega
          rw [ite_eq_right h34, ite_eq_right h118, ite_eq_left h121, ite_eq_right h1, ite_eq_right h2]
          by_cases h118' : e.val = 118
          · rw [ite_eq_left h118']
            change (coin i e : ℚ) * (0 : ℚ) = ((0 : ℤ) : ℚ) / 10 ^ 12
            norm_num
          · rw [ite_eq_right h118']
            change (coin i e : ℚ) * (0 : ℚ) = ((0 : ℤ) : ℚ) / 10 ^ 12
            norm_num
        · by_cases h257 : e.val < 257
          · have h1 : 121 ≤ e.val ∧ e.val < 257 := by omega
            rw [ite_eq_right h34, ite_eq_right h118, ite_eq_right h121, ite_eq_left h257, ite_eq_left h1]
            change (coin i e : ℚ) * (sourceWindow (((e.val - 121 : ℕ) : Fin 8))).intercept = _
            have hk : (((e.val - 121 : ℕ) : Fin 8)) = ⟨(e.val - 121) % 8, Nat.mod_lt _ (by decide)⟩ :=
              Fin.ext rfl
            rw [hk, ← swInterceptInt_get]
            push_cast; ring
          · by_cases h313 : e.val < 313
            · have h1 : ¬(121 ≤ e.val ∧ e.val < 257) := by omega
              have h2 : ¬330 ≤ e.val := by omega
              rw [ite_eq_right h34, ite_eq_right h118, ite_eq_right h121, ite_eq_right h257,
                ite_eq_left h313, ite_eq_right h1, ite_eq_right h2]
              change (coin i e : ℚ) * (0 : ℚ) = ((0 : ℤ) : ℚ) / 10 ^ 12
              norm_num
            · by_cases h330 : e.val < 330
              · have h1 : ¬(121 ≤ e.val ∧ e.val < 257) := by omega
                have h2 : ¬330 ≤ e.val := by omega
                rw [ite_eq_right h34, ite_eq_right h118, ite_eq_right h121, ite_eq_right h257,
                  ite_eq_right h313, ite_eq_left h330, ite_eq_right h1, ite_eq_right h2]
                change (coin i e : ℚ) * (0 : ℚ) = ((0 : ℤ) : ℚ) / 10 ^ 12
                norm_num
              · have h1 : ¬(121 ≤ e.val ∧ e.val < 257) := by omega
                have h2 : 330 ≤ e.val := by omega
                rw [ite_eq_right h34, ite_eq_right h118, ite_eq_right h121, ite_eq_right h257,
                  ite_eq_right h313, ite_eq_right h330, ite_eq_right h1, ite_eq_left h2]
                change (coin i e : ℚ) * (1 : ℚ) = ((1000000000000 * coin i e : ℤ) : ℚ) / 10 ^ 12
                push_cast; ring
  unfold Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric
  apply decide_eq_true
  refine ⟨hNonneg', ?_, ?_⟩
  · rw [hRateEq]
    have h0 : (0 : ℤ) ≤ ∑ e : Tag, fr e := hFoldR ▸ of_decide_eq_true hRatePos
    exact div_nonneg (by exact_mod_cast h0) (by norm_num)
  · rw [hRateEq, hFeeEq]
    have hs := of_decide_eq_true hStrict
    change ((_ : ℤ) : ℚ) / 10 * Root.cap ^ 2 + ((_ : ℤ) : ℚ) / 10 ^ 12 < Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D * floorCharge at hs
    rwa [hFoldR, hFoldF] at hs

/-! ### Exact integer matrix accumulation from `Form.Terms 72` -/

private abbrev Mat144 := Vector (Vector ℤ 144) 144
private def Qden : ℤ := 2000000
private def halfQden : ℤ := 1000000

private def addMat (M : Mat144) (u v : Fin 144) (w : ℤ) : Mat144 :=
  M.set u.val ((M.get u).set v.val ((M.get u).get v + w) v.isLt) u.isLt

private theorem get_addMat (M : Mat144) (u v p q : Fin 144) (w : ℤ) :
    ((addMat M u v w).get p).get q = (M.get p).get q + (if p = u ∧ q = v then w else 0) := by
  change (addMat M u v w)[p.val][q.val] = M[p.val][q.val] + (if p = u ∧ q = v then w else 0)
  by_cases hp : p = u
  · subst hp
    by_cases hq : q = v
    · subst hq; simp [addMat]; rfl
    · have hq' : v.val ≠ q.val := fun eq => hq (Fin.ext eq.symm)
      simp [addMat, hq, hq']; rfl
  · have hp' : u.val ≠ p.val := fun eq => hp (Fin.ext eq.symm)
    simp [addMat, hp, hp']

private def addAtomInt (M : Mat144) (halfW : ℤ) (a : Atom 72) : Mat144 :=
  if halfW = 0 then M
  else match a with
  | .sq u v =>
    let ux : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix false u
    let vx : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix false v
    let uy : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix true u
    let vy : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix true v
    let w := 2 * halfW
    let M := addMat M ux ux w
    let M := addMat M vx vx w
    let M := addMat M ux vx (-w)
    let M := addMat M vx ux (-w)
    let M := addMat M uy uy w
    let M := addMat M vy vy w
    let M := addMat M uy vy (-w)
    addMat M vy uy (-w)
  | .scalar u v =>
    let ux : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix false u
    let vx : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix false v
    let uy : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix true u
    let vy : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix true v
    let M := addMat M ux vx halfW
    let M := addMat M vx ux halfW
    let M := addMat M uy vy halfW
    addMat M vy uy halfW
  | .determinant u v =>
    let ux : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix false u
    let vx : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix false v
    let uy : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix true u
    let vy : Fin 144 := Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix true v
    let M := addMat M ux vy halfW
    let M := addMat M vy ux halfW
    let M := addMat M uy vx (-halfW)
    addMat M vx uy (-halfW)

private theorem get_addAtomInt (M : Mat144) (c : ℚ) (hden : (c * (halfQden : ℚ)).den = 1)
    (a : Atom 72) (p q : Fin 144) :
    (((addAtomInt M (c * (halfQden : ℚ)).num a).get p).get q : ℚ) =
      ((M.get p).get q : ℚ) + (Qden : ℚ) * (c * a.mat p q) := by
  have hcEq : ((c * (halfQden : ℚ)).num : ℚ) = c * (halfQden : ℚ) := by
    have h1 := (Rat.num_div_den (c * (halfQden : ℚ))).symm
    rw [hden] at h1
    simpa using h1.symm
  have hQ : (Qden : ℚ) = 2 * (halfQden : ℚ) := by norm_num [Qden, halfQden]
  set hw : ℤ := (c * (halfQden : ℚ)).num
  by_cases h0 : hw = 0
  · have hc0 : c = 0 := by
      have h1 : c * (halfQden : ℚ) = 0 := by rw [← hcEq, h0]; simp
      exact (mul_eq_zero.mp h1).resolve_right (by norm_num [halfQden])
    simp [addAtomInt, h0, hc0]
  · simp only [addAtomInt, h0, ite_false]
    have hOne (x y : Fin 144) (v : ℚ) :
        (if p = x ∧ q = y then v else (0 : ℚ)) = v * ((if p = x then (1 : ℚ) else 0) * (if q = y then 1 else 0)) := by
      by_cases hp : p = x <;> by_cases hq : q = y <;> simp [hp, hq]
    cases a with
    | sq u v =>
      simp only [get_addMat, Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
        Int.cast_zero, hcEq]
      unfold Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat DiskCovering.Energy.Graph.JointQuadraticForm.outer Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis
      simp only [hOne]
      rw [hQ]; ring
    | scalar u v =>
      simp only [get_addMat, Int.cast_add, Int.cast_ite, Int.cast_zero, hcEq]
      unfold Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat DiskCovering.Energy.Graph.JointQuadraticForm.symOuter Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis
      simp only [hOne]
      rw [hQ]; ring
    | determinant u v =>
      simp only [get_addMat, Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero, hcEq]
      unfold Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat DiskCovering.Energy.Graph.JointQuadraticForm.symOuter Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis
      simp only [hOne]
      rw [hQ]; ring

private def matIntOfTermsAux (L : Terms 72) (M : Mat144) : Option Mat144 :=
  match L with
  | [] => some M
  | (c, a) :: rest =>
    let half := c * (halfQden : ℚ)
    if half.den = 1 then
      matIntOfTermsAux rest (addAtomInt M half.num a)
    else none

private def matIntOfTerms (L : Terms 72) : Option Mat144 :=
  matIntOfTermsAux L (Vector.replicate 144 (Vector.replicate 144 0))

private theorem matIntOfTermsAux_sound (L : Terms 72) (M B : Mat144)
    (h : matIntOfTermsAux L M = some B) (p q : Fin 144) :
    (((B.get p).get q : ℤ) : ℚ) =
      ((M.get p).get q : ℚ) + (Qden : ℚ) * Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L p q := by
  induction L generalizing M with
  | nil =>
    simp only [matIntOfTermsAux, Option.some.injEq] at h
    subst h
    simp [Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix]
  | cons hd tl ih =>
    rcases hd with ⟨c, a⟩
    simp only [matIntOfTermsAux] at h
    split_ifs at h with hden
    have hrec := ih _ h
    rw [hrec, get_addAtomInt M c hden a p q]
    simp only [Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix, List.map_cons, List.sum_cons]
    ring

private theorem matIntOfTerms_sound (L : Terms 72) (B : Mat144)
    (h : matIntOfTerms L = some B) (p q : Fin 144) :
    (((B.get p).get q : ℤ) : ℚ) = (Qden : ℚ) * Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L p q := by
  have h1 := matIntOfTermsAux_sound L _ B h p q
  have h0 : (((Vector.replicate 144 (Vector.replicate 144 (0 : ℤ))).get p).get q : ℤ) = 0 := by
    simp [Vector.get]
  rw [h0, Int.cast_zero, zero_add] at h1
  exact h1

/-! ### Pure integer Cholesky witness + exact integer Gershgorin certificate -/

private def Sscale : ℤ := 1024
private def Sscale2 : ℤ := 1048576

/-- Rounded signed integer division `round(num / den)` for `den > 0`. -/
@[inline] private def divRound (num den : ℤ) : ℤ :=
  if num ≥ 0 then (num + den / 2) / den else -((-num + den / 2) / den)

private def approxChol (B : Mat144) : Mat144 := Id.run do
  let n := 144
  let mut Ai : Array ℤ := Array.replicate (n * n) 0
  let mut minDiag : ℤ := 0
  let mut hasDiag := false
  for i in [0:n] do
    let ri := B[i]!
    for j in [0:i + 1] do
      let v := Sscale2 * (ri[j]!)
      Ai := Ai.set! (i * n + j) v
      if i == j then
        if !hasDiag || v < minDiag then
          minDiag := v
          hasDiag := true
  let tryChol (eps : ℤ) : Option (Array ℤ) := Id.run do
    let mut L : Array ℤ := Array.replicate (n * n) 0
    for i in [0:n] do
      let baseI := i * n
      for j in [0:i + 1] do
        let mut s := Ai[baseI + j]!
        if i == j then s := s - eps
        let baseJ := j * n
        for k in [0:j] do
          let lik := L[baseI + k]!
          if lik != 0 then
            let ljk := L[baseJ + k]!
            if ljk != 0 then
              s := s - lik * ljk
        if i == j then
          if s ≤ 0 then return none
          let d := Int.ofNat (Nat.sqrt s.toNat)
          if d ≤ 0 then return none
          L := L.set! (baseI + j) d
        else
          if s != 0 then
            L := L.set! (baseI + j) (divRound s L[baseJ + j]!)
    return some L
  let mut Li : Array ℤ := #[]
  let mut eps : ℤ := if minDiag > 0 then max 1 (minDiag / 10000) else 0
  let mut found := false
  for _ in [0:20] do
    match tryChol eps with
    | some L =>
      Li := L
      found := true
      break
    | none =>
      eps := eps / 4
  if !found then
    return Vector.replicate 144 (Vector.replicate 144 0)
  return Vector.ofFn fun i => Vector.ofFn fun j =>
    if j.val ≤ i.val then Li[i.val * n + j.val]! else 0

private def lowerEntry (M : Mat144) (i k : Fin 144) : ℤ :=
  if k.val ≤ i.val then (M.get i).get k else 0

private def dotRowsLoop (ri rj : Vector ℤ 144) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc =>
    let v := if h : k < 144 then
      let a := ri[k]
      if a == 0 then 0 else a * rj[k]
    else 0
    dotRowsLoop ri rj k (acc + v)

private theorem dotRowsLoop_eq (ri rj : Vector ℤ 144) (k : ℕ) (hk : k ≤ 144) (acc : ℤ) :
    dotRowsLoop ri rj k acc =
      acc + ∑ t ∈ Finset.range k, if h : t < 144 then ri[t] * rj[t] else 0 := by
  induction k generalizing acc with
  | zero => simp [dotRowsLoop]
  | succ k ih =>
    have hk' : k < 144 := by omega
    rw [dotRowsLoop, ih (by omega), Finset.sum_range_succ]
    simp only [hk', dite_true]
    have hmul : (if (ri[k] == 0) = true then (0 : ℤ) else ri[k] * rj[k]) = ri[k] * rj[k] := by
      by_cases h0 : ri[k] = 0 <;> simp [h0]
    rw [hmul]; ring

private def dotLower (M : Mat144) (i j : Fin 144) : ℤ :=
  dotRowsLoop (M.get i) (M.get j) (min i.val j.val + 1) 0

private theorem dotLower_eq (M : Mat144) (i j : Fin 144) :
    dotLower M i j = ∑ k : Fin 144, lowerEntry M i k * lowerEntry M j k := by
  unfold dotLower
  rw [dotRowsLoop_eq _ _ _ (by omega), zero_add]
  have h1 : (∑ k : Fin 144, lowerEntry M i k * lowerEntry M j k) =
      ∑ t ∈ Finset.range 144, if h : t < 144 then
        lowerEntry M i ⟨t, h⟩ * lowerEntry M j ⟨t, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => if h : t < 144 then
      lowerEntry M i ⟨t, h⟩ * lowerEntry M j ⟨t, h⟩ else 0) 144]
    refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
  rw [h1]
  have hsub : min i.val j.val + 1 ≤ 144 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hsub]
  have hzero : (∑ t ∈ Finset.Ico (min i.val j.val + 1) 144,
      if h : t < 144 then lowerEntry M i ⟨t, h⟩ * lowerEntry M j ⟨t, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hge : min i.val j.val + 1 ≤ t := (Finset.mem_Ico.mp ht).1
    split_ifs with hlt
    · unfold lowerEntry
      by_cases hi : t ≤ i.val
      · have hj : ¬t ≤ j.val := by omega
        simp [hi, hj]
      · simp [hi]
    · rfl
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hle : t ≤ min i.val j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hlt : t < 144 := by omega
  simp only [hlt, dite_true, lowerEntry, le_trans hle (min_le_left _ _),
    le_trans hle (min_le_right _ _), ite_true]
  rfl

private def addOffPair (off : Vector ℤ 144) (i j : Fin 144) (v : ℤ) : Vector ℤ 144 :=
  let off := off.set i.val (off.get i + v) i.isLt
  off.set j.val (off.get j + v) j.isLt

private theorem get_addOffPair (off : Vector ℤ 144) (i j r : Fin 144) (hij : j ≠ i) (v : ℤ) :
    (addOffPair off i j v).get r =
      off.get r + (if r = i then v else 0) + (if r = j then v else 0) := by
  have h1 : ∀ (a : Vector ℤ 144) (idx x : Fin 144) (w : ℤ),
      (a.set idx.val w idx.isLt).get x = if x = idx then w else a.get x := by
    intro a idx x w
    change (a.set idx.val w idx.isLt)[x.val] = if x = idx then w else a[x.val]
    by_cases h : x = idx
    · subst h; simp
    · have h' : idx.val ≠ x.val := fun eq => h (Fin.ext eq.symm)
      simp [h, h']
  unfold addOffPair
  rw [h1, h1, h1]
  by_cases hrj : r = j
  · subst hrj; simp [hij]
  · by_cases hri : r = i
    · subst hri; simp [hrj]
    · simp [hri, hrj]

private def offSums (B M : Mat144) : Vector ℤ 144 :=
  (List.finRange 144).foldl (fun off i =>
    (List.finRange i.val).foldl (fun off j0 =>
      let j : Fin 144 := ⟨j0.val, by omega⟩
      let eij : ℤ := Sscale2 * (B.get i).get j - dotLower M i j
      addOffPair off i j (Int.ofNat eij.natAbs)) off)
    (Vector.replicate 144 0)

private theorem offSums_get (B M : Mat144) (hSym : ∀ i j : Fin 144, (B.get i).get j = (B.get j).get i)
    (r : Fin 144) :
    (offSums B M).get r =
      ∑ j : Fin 144, if j = r then 0 else |Sscale2 * (B.get r).get j - dotLower M r j| := by
  have hE_sym (i j : Fin 144) :
      Sscale2 * (B.get i).get j - dotLower M i j = Sscale2 * (B.get j).get i - dotLower M j i := by
    rw [hSym i j, dotLower_eq, dotLower_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hInner (i : Fin 144) (js : List (Fin i.val)) (off : Vector ℤ 144) :
      (js.foldl (fun acc j0 =>
        let j : Fin 144 := ⟨j0.val, by omega⟩
        let eij : ℤ := Sscale2 * (B.get i).get j - dotLower M i j
        addOffPair acc i j (Int.ofNat eij.natAbs)) off).get r =
      off.get r + (js.map fun j0 =>
        let j : Fin 144 := ⟨j0.val, by omega⟩
        let a : ℤ := |Sscale2 * (B.get i).get j - dotLower M i j|
        (if r = i then a else 0) + (if r = j then a else 0)).sum := by
    induction js generalizing off with
    | nil => simp
    | cons j0 js ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      have hne : (⟨j0.val, by omega⟩ : Fin 144) ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [get_addOffPair off i ⟨j0.val, by omega⟩ r hne]
      have habs : (Int.ofNat (Sscale2 * (B.get i).get ⟨j0.val, by omega⟩ - dotLower M i ⟨j0.val, by omega⟩).natAbs) =
          |Sscale2 * (B.get i).get ⟨j0.val, by omega⟩ - dotLower M i ⟨j0.val, by omega⟩| :=
        Int.natCast_natAbs _
      rw [habs]
      ring
  have hOuter (is : List (Fin 144)) (off : Vector ℤ 144) :
      (is.foldl (fun acc i =>
        (List.finRange i.val).foldl (fun acc j0 =>
          let j : Fin 144 := ⟨j0.val, by omega⟩
          let eij : ℤ := Sscale2 * (B.get i).get j - dotLower M i j
          addOffPair acc i j (Int.ofNat eij.natAbs)) acc) off).get r =
      off.get r + (is.map fun i =>
        ((List.finRange i.val).map fun j0 =>
          let j : Fin 144 := ⟨j0.val, by omega⟩
          let a : ℤ := |Sscale2 * (B.get i).get j - dotLower M i j|
          (if r = i then a else 0) + (if r = j then a else 0)).sum).sum := by
    induction is generalizing off with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hInner]
      ring
  unfold offSums
  rw [hOuter]
  have h0 : (Vector.replicate 144 (0 : ℤ)).get r = 0 := by simp [Vector.get]
  rw [h0, zero_add]
  have hRow (i : Fin 144) :
      ((List.finRange i.val).map fun j0 =>
        let j : Fin 144 := ⟨j0.val, by omega⟩
        let a : ℤ := |Sscale2 * (B.get i).get j - dotLower M i j|
        (if r = i then a else 0) + (if r = j then a else 0)).sum =
      (if r = i then ∑ j : Fin 144, if j.val < i.val then |Sscale2 * (B.get i).get j - dotLower M i j| else 0 else 0) +
      (if r.val < i.val then |Sscale2 * (B.get i).get r - dotLower M i r| else 0) := by
    have hToFin : ∀ (f : Fin i.val → ℤ),
        ((List.finRange i.val).map f).sum = ∑ j : Fin 144, if h : j.val < i.val then f ⟨j.val, h⟩ else 0 := by
      intro f
      have hL : ((List.finRange i.val).map f).sum = ∑ j0 : Fin i.val, f j0 := by
        rw [Fin.sum_univ_def]
      rw [hL]
      let g : ℕ → ℤ := fun t => if h : t < i.val then f ⟨t, h⟩ else 0
      have h1 : (∑ j0 : Fin i.val, f j0) = ∑ t ∈ Finset.range i.val, g t := by
        rw [← Fin.sum_univ_eq_sum_range g i.val]
        refine Finset.sum_congr rfl fun j0 _ => by simp [g, j0.isLt]
      have h2 : (∑ j : Fin 144, g j.val) = ∑ t ∈ Finset.range 144, g t :=
        Fin.sum_univ_eq_sum_range g 144
      rw [h1, show (∑ j : Fin 144, if h : j.val < i.val then f ⟨j.val, h⟩ else 0) = ∑ j : Fin 144, g j.val from rfl, h2]
      rw [← Finset.sum_range_add_sum_Ico g (Nat.le_of_lt i.isLt)]
      have hz : (∑ t ∈ Finset.Ico i.val 144, g t) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hge : i.val ≤ t := (Finset.mem_Ico.mp ht).1
        simp [g, Nat.not_lt.mpr hge]
      rw [hz, add_zero]
    rw [hToFin]
    have hSplit : (∑ j : Fin 144, if h : j.val < i.val then
        (if r = i then |Sscale2 * (B.get i).get ⟨j.val, by omega⟩ - dotLower M i ⟨j.val, by omega⟩| else 0) +
        (if r = ⟨j.val, by omega⟩ then |Sscale2 * (B.get i).get ⟨j.val, by omega⟩ - dotLower M i ⟨j.val, by omega⟩| else 0)
        else 0) =
      (∑ j : Fin 144, if h : j.val < i.val then
        if r = i then |Sscale2 * (B.get i).get j - dotLower M i j| else 0 else 0) +
      (∑ j : Fin 144, if h : j.val < i.val then
        if r = j then |Sscale2 * (B.get i).get j - dotLower M i j| else 0 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hSplit]
    congr 1
    · by_cases hri : r = i
      · simp [hri]
      · simp [hri]
    · rw [Finset.sum_eq_single r]
      · by_cases hlt : r.val < i.val <;> simp [hlt]
      · intro j _ hjr
        have hne : r ≠ j := Ne.symm hjr
        by_cases hlt : j.val < i.val <;> simp [hlt, hne]
      · intro hmem; exact (hmem (Finset.mem_univ r)).elim
  have hMapSum : ((List.finRange 144).map fun i =>
      ((List.finRange i.val).map fun j0 =>
        let j : Fin 144 := ⟨j0.val, by omega⟩
        let a : ℤ := |Sscale2 * (B.get i).get j - dotLower M i j|
        (if r = i then a else 0) + (if r = j then a else 0)).sum).sum =
      ∑ i : Fin 144, ((List.finRange i.val).map fun j0 =>
        let j : Fin 144 := ⟨j0.val, by omega⟩
        let a : ℤ := |Sscale2 * (B.get i).get j - dotLower M i j|
        (if r = i then a else 0) + (if r = j then a else 0)).sum := by
    rw [Fin.sum_univ_def]
  rw [hMapSum]
  simp_rw [hRow, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin 144, if r = i then
      ∑ j : Fin 144, if j.val < i.val then |Sscale2 * (B.get i).get j - dotLower M i j| else 0 else 0) =
      ∑ j : Fin 144, if j.val < r.val then |Sscale2 * (B.get r).get j - dotLower M r j| else 0 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir; simp [hir.symm]
    · intro hmem; exact (hmem (Finset.mem_univ r)).elim
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hE_sym j r]
  by_cases hjr : j = r
  · subst hjr; simp
  · have hcases : j.val < r.val ∨ r.val < j.val := by
      have hne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
      omega
    rcases hcases with hlt | hgt
    · have hnot : ¬r.val < j.val := by omega
      simp [hjr, hlt, hnot]
    · have hnot : ¬j.val < r.val := by omega
      simp [hjr, hgt, hnot]

private def symCheck (B : Mat144) : Bool :=
  (List.finRange 144).all fun i =>
    (List.finRange i.val).all fun j0 =>
      let j : Fin 144 := ⟨j0.val, by omega⟩
      decide ((B.get i).get j = (B.get j).get i)

private theorem symCheck_sound (B : Mat144) (h : symCheck B = true) :
    ∀ i j : Fin 144, (B.get i).get j = (B.get j).get i := by
  intro i j
  rcases lt_trichotomy j.val i.val with hlt | heq | hgt
  · have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi ⟨j.val, hlt⟩ (List.mem_finRange _)
    simpa [Fin.eta] using of_decide_eq_true hj
  · rw [Fin.ext heq]
  · have hj := List.all_eq_true.mp h j (List.mem_finRange j)
    have hi := List.all_eq_true.mp hj ⟨i.val, hgt⟩ (List.mem_finRange _)
    exact (by simpa [Fin.eta] using of_decide_eq_true hi : (B.get j).get i = (B.get i).get j).symm

private def certifyIntPD (B M : Mat144) : Bool :=
  symCheck B &&
    let off := offSums B M
    (List.finRange 144).all fun i =>
      let diagE : ℤ := Sscale2 * (B.get i).get i - dotLower M i i
      decide (off.get i < diagE)

private theorem certifyIntPD_sound (B M : Mat144) (h : certifyIntPD B M = true) :
    (∀ i j : Fin 144, ((B.get i).get j : ℚ) = ((B.get j).get i : ℚ)) ∧
    (∀ x : Fin 144 → ℚ, x ≠ 0 → 0 < ∑ i : Fin 144, ∑ j : Fin 144, x i * ((B.get i).get j : ℚ) * x j) := by
  unfold certifyIntPD at h
  obtain ⟨hSymB, hDomB⟩ := Bool.and_eq_true_iff.mp h
  have hSym := symCheck_sound B hSymB
  refine ⟨fun i j => congrArg (Int.cast : ℤ → ℚ) (hSym i j), fun x hx => ?_⟩
  let E : Fin 144 → Fin 144 → ℚ := fun i j =>
    ((Sscale2 * (B.get i).get j - dotLower M i j : ℤ) : ℚ)
  have hEsym (i j : Fin 144) : E i j = E j i := by
    dsimp only [E]
    rw [hSym i j, dotLower_eq, dotLower_eq]
    congr 2
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hDom (i : Fin 144) : (∑ j : Fin 144, if j = i then 0 else |E i j|) < E i i := by
    have hi := List.all_eq_true.mp hDomB i (List.mem_finRange i)
    have hlt : (offSums B M).get i < Sscale2 * (B.get i).get i - dotLower M i i := of_decide_eq_true hi
    rw [offSums_get B M hSym i] at hlt
    have hltQ : (((∑ j : Fin 144, if j = i then (0 : ℤ) else |Sscale2 * (B.get i).get j - dotLower M i j|) : ℤ) : ℚ) < E i i := by
      dsimp only [E]
      exact_mod_cast hlt
    simpa [E, Int.cast_abs] using hltQ
  have hDecomp : (Sscale2 : ℚ) * (∑ i : Fin 144, ∑ j : Fin 144, x i * ((B.get i).get j : ℚ) * x j) =
      (∑ k : Fin 144, (∑ i : Fin 144, (lowerEntry M i k : ℚ) * x i) ^ 2) +
      (∑ i : Fin 144, ∑ j : Fin 144, x i * E i j * x j) := by
    have hEntry (i j : Fin 144) :
        (Sscale2 : ℚ) * (x i * ((B.get i).get j : ℚ) * x j) =
          (∑ k : Fin 144, ((lowerEntry M i k : ℚ) * x i) * ((lowerEntry M j k : ℚ) * x j)) +
          x i * E i j * x j := by
      have hdot : ((dotLower M i j : ℤ) : ℚ) = ∑ k : Fin 144, (lowerEntry M i k : ℚ) * (lowerEntry M j k : ℚ) := by
        rw [dotLower_eq]; push_cast; rfl
      have hE : E i j = (Sscale2 : ℚ) * ((B.get i).get j : ℚ) - ((dotLower M i j : ℤ) : ℚ) := by
        dsimp only [E]; push_cast; rfl
      rw [hE, hdot]
      have hmul : x i * ((∑ k : Fin 144, (lowerEntry M i k : ℚ) * (lowerEntry M j k : ℚ)) * x j) =
          ∑ k : Fin 144, ((lowerEntry M i k : ℚ) * x i) * ((lowerEntry M j k : ℚ) * x j) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith [hmul]
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
    simp_rw [hEntry, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hSOS : 0 ≤ ∑ k : Fin 144, (∑ i : Fin 144, (lowerEntry M i k : ℚ) * x i) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  -- Gershgorin lower bound on xᵀ E x
  have hGersh : ∑ i : Fin 144, (E i i - ∑ j : Fin 144, if j = i then 0 else |E i j|) * x i ^ 2 ≤
      ∑ i : Fin 144, ∑ j : Fin 144, x i * E i j * x j := by
    have hPair (i j : Fin 144) :
        (if j = i then E i i * x i ^ 2 else -|E i j| * (x i ^ 2 + x j ^ 2) / 2) ≤ x i * E i j * x j := by
      by_cases hij : j = i
      · subst hij; simp only [ite_true]; linarith [sq (x j)]
      · simp only [hij, ite_false]
        have h1 : -(x i ^ 2 + x j ^ 2) / 2 ≤ x i * x j := by nlinarith [sq_nonneg (x i + x j)]
        have h2 : x i * x j ≤ (x i ^ 2 + x j ^ 2) / 2 := by nlinarith [sq_nonneg (x i - x j)]
        have h3 : -|E i j| * (x i ^ 2 + x j ^ 2) / 2 ≤ E i j * (x i * x j) := by
          rcases le_or_gt 0 (E i j) with hpos | hneg
          · rw [abs_of_nonneg hpos]; nlinarith
          · rw [abs_of_neg hneg]; nlinarith
        linarith
    have hSum1 : ∑ i : Fin 144, ∑ j : Fin 144,
        (if j = i then E i i * x i ^ 2 else -|E i j| * (x i ^ 2 + x j ^ 2) / 2) ≤
        ∑ i : Fin 144, ∑ j : Fin 144, x i * E i j * x j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hPair i j
    have hLHS : ∑ i : Fin 144, ∑ j : Fin 144,
        (if j = i then E i i * x i ^ 2 else -|E i j| * (x i ^ 2 + x j ^ 2) / 2) =
        ∑ i : Fin 144, (E i i - ∑ j : Fin 144, if j = i then 0 else |E i j|) * x i ^ 2 := by
      have hSplit (i j : Fin 144) :
          (if j = i then E i i * x i ^ 2 else -|E i j| * (x i ^ 2 + x j ^ 2) / 2) =
          (if j = i then E i i * x i ^ 2 else 0) +
          (if j = i then 0 else -(|E i j| / 2) * x i ^ 2) +
          (if j = i then 0 else -(|E i j| / 2) * x j ^ 2) := by
        split_ifs <;> ring
      simp_rw [hSplit, Finset.sum_add_distrib]
      have hDiag : (∑ i : Fin 144, ∑ j : Fin 144, if j = i then E i i * x i ^ 2 else 0) =
          ∑ i : Fin 144, E i i * x i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => by simp
      have hRight : (∑ i : Fin 144, ∑ j : Fin 144, if j = i then 0 else -(|E i j| / 2) * x j ^ 2) =
          ∑ i : Fin 144, ∑ j : Fin 144, if j = i then 0 else -(|E i j| / 2) * x i ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, hEsym i j]
      rw [hDiag, hRight]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
      have hRow : (∑ j : Fin 144, ((if j = i then 0 else -(|E i j| / 2) * x i ^ 2) +
          (if j = i then 0 else -(|E i j| / 2) * x i ^ 2))) =
          -(∑ j : Fin 144, (if j = i then 0 else |E i j|) * x i ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      linarith [hRow]
    linarith [hSum1, hLHS]
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 144, x i0 ≠ 0 := Function.ne_iff.mp hx
  have hPosTerm : 0 < (E i0 i0 - ∑ j : Fin 144, if j = i0 then 0 else |E i0 j|) * x i0 ^ 2 :=
    mul_pos (sub_pos.mpr (hDom i0)) (sq_pos_of_ne_zero hi0)
  have hNonnegTerm (i : Fin 144) :
      0 ≤ (E i i - ∑ j : Fin 144, if j = i then 0 else |E i j|) * x i ^ 2 :=
    mul_nonneg (le_of_lt (sub_pos.mpr (hDom i))) (sq_nonneg _)
  have hEpos : 0 < ∑ i : Fin 144, ∑ j : Fin 144, x i * E i j * x j :=
    lt_of_lt_of_le (lt_of_lt_of_le hPosTerm
      (Finset.single_le_sum (fun i _ => hNonnegTerm i) (Finset.mem_univ i0))) hGersh
  have hSpos : (0 : ℚ) < (Sscale2 : ℚ) := by norm_num [Sscale2]
  nlinarith [hDecomp, hSOS, hEpos, hSpos]

private def pdFast (L : Terms 72) : Bool :=
  match matIntOfTerms L with
  | none => false
  | some B => certifyIntPD B (approxChol B)

private theorem pdFast_sound (L : Terms 72) (h : pdFast L = true) : Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.pd L = true := by
  unfold pdFast at h
  cases hB : matIntOfTerms L with
  | none => simp [hB] at h
  | some B =>
    simp only [hB] at h
    obtain ⟨hSymB, hPDB⟩ := certifyIntPD_sound B (approxChol B) h
    have hMat := matIntOfTerms_sound L B hB
    have hQpos : (0 : ℚ) < (Qden : ℚ) := by norm_num [Qden]
    have hSymA : ∀ p q : Fin 144, Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L p q = Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L q p := by
      intro p q
      have h1 := hMat p q
      have h2 := hMat q p
      have h3 := hSymB p q
      nlinarith
    have hPDA : ∀ x : Fin 144 → ℚ, x ≠ 0 → 0 < ∑ p : Fin 144, ∑ q : Fin 144, x p * Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L p q * x q := by
      intro x hx
      have hpos := hPDB x hx
      have hEq : ∑ p : Fin 144, ∑ q : Fin 144, x p * ((B.get p).get q : ℚ) * x q =
          (Qden : ℚ) * ∑ p : Fin 144, ∑ q : Fin 144, x p * Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L p q * x q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hMat p q]; ring
      rw [hEq] at hpos
      nlinarith
    have hLDL := ldl_check_of_posDef (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L) hSymA hPDA
    unfold Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.pd
    have htable : ((Exact.Certificate.FiniteTable.materialize (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L)).get : Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.M 72) = Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L :=
      Exact.Certificate.FiniteTable.materialize_get (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix L)
    rw [htable]
    exact hLDL

@[no_expose] def checkFast (i : Id) : Bool :=
  let g := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt (src i)
  let tr := tripsVec g
  triFast g tr && (numericFast i && pdFast (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined chargeQ (coin i) (rowCached tr swVec)))

theorem check_of_fast (i : Id) (h : checkFast i = true) : check i = true := by
  unfold checkFast at h
  dsimp only at h
  obtain ⟨htri, hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hnum, hpd⟩ := Bool.and_eq_true_iff.mp hrest
  unfold check
  dsimp only
  rw [triFast_sound _ htri, numericFast_sound i _ hnum]
  rw [rowCached_eq] at hpd
  rw [pdFast_sound _ hpd]
  rfl

@[no_expose] def censusFast : Bool := (List.finRange 281).all checkFast

theorem census_of_fast (h : censusFast = true) : (List.finRange 281).all check = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact check_of_fast i (List.all_eq_true.mp h i hi)

@[no_expose] def areaSlice (width block : ℕ) : Bool :=
  (List.range width).all fun j =>
    if h : width * block + j < 281 then checkFast ⟨width * block + j, h⟩ else true

theorem census_of_slices {width numBlocks : ℕ} (hw : 0 < width) (hcov : 281 ≤ width * numBlocks)
    (verified : ∀ block : Fin numBlocks, areaSlice width block.val = true) :
    (List.finRange 281).all check = true := by
  apply List.all_eq_true.mpr
  intro i _
  have hblk : i.val / width < numBlocks := Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt hcov)
  have hslice := List.all_eq_true.mp (verified ⟨i.val / width, hblk⟩)
    (i.val % width) (List.mem_range.mpr (Nat.mod_lt _ hw))
  have hidx : width * (i.val / width) + i.val % width = i.val := Nat.div_add_mod i.val width
  have hfast : checkFast i = true := by
    simpa only [hidx, i.isLt, dite_true, Fin.eta] using hslice
  exact check_of_fast i hfast

end FastCertificate
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
