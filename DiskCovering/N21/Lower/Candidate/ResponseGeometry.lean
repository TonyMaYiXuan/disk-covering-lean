module

public import DiskCovering.N21.Lower.Candidate.SchurHarmonic
public import DiskCovering.N21.Lower.Candidate.HessianDomain

@[expose] public section

namespace DiskCovering.N21.Candidate.ResponseGeometry

open scoped BigOperators
open Energy

private theorem replay_symm {n : ℕ} (ps : List (Fin n)) (W : Response.RMat n)
    (hw : ∀ i j, W i j = W j i) :
    ∀ i j, Response.realReplay ps W i j = Response.realReplay ps W j i := by
  induction ps generalizing W with
  | nil => exact hw
  | cons p ps ih =>
    apply ih
    intro i j
    by_cases h : i=p ∨ j=p ∨ i=j
    · have h' : j=p ∨ i=p ∨ j=i := by aesop
      simp [schurEliminate, h, h']
    · have h' : ¬ (j=p ∨ i=p ∨ j=i) := by aesop
      simp only [schurEliminate, ite_eq_right h, ite_eq_right h']
      rw [hw j i, hw j p, hw p i]
      ring

theorem response_symmetric (i j : Fin 47) : Response.realResult i j = Response.realResult j i :=
  replay_symm Response.order Response.realInitial Response.realInitial_good.1 i j

private theorem schur_preserves_zero_row {n : ℕ} (W : Response.RMat n)
    (p q : Fin n) (hq : ∀ j, W q j = 0) : ∀ j, schurEliminate W p q j = 0 := by
  intro j
  unfold schurEliminate
  split_ifs <;> simp [hq]

private theorem replay_preserves_zero_row {n : ℕ} (ps : List (Fin n))
    (W : Response.RMat n) (q : Fin n) (hq : ∀ j, W q j = 0) :
    ∀ j, Response.realReplay ps W q j = 0 := by
  induction ps generalizing W with
  | nil => exact hq
  | cons p ps ih => exact ih _ (schur_preserves_zero_row W p q hq)

private theorem replay_zero_row_of_mem {n : ℕ} (ps : List (Fin n))
    (W : Response.RMat n) (q : Fin n) (hq : q ∈ ps) :
    ∀ j, Response.realReplay ps W q j = 0 := by
  induction ps generalizing W with
  | nil => simp at hq
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with h | h
    · subst q
      exact replay_preserves_zero_row ps (schurEliminate W p) p (by
        intro j
        simp [schurEliminate])
    · exact ih _ h

theorem free_row_zero (p : Fin 47) (hp : 13 ≤ p.val) (j : Fin 47) :
    Response.realResult p j = 0 := by
  exact replay_zero_row_of_mem Response.order Response.realInitial p
    ((SchurHarmonic.order_mem_iff p).mpr hp) j

theorem free_column_zero (p : Fin 47) (hp : 13 ≤ p.val) (j : Fin 47) :
    Response.realResult j p = 0 := by
  rw [response_symmetric]
  exact free_row_zero p hp j

theorem energy_anchors (z : Fin 47 → Point) :
    networkEnergy Response.realResult z =
      (1/2 : ℝ) * ∑ i : Fin 13, ∑ j : Fin 13,
        Response.conductance i j * sqDist (z (Data.anchorNode i)) (z (Data.anchorNode j)) := by
  have hr (i : Fin 34) (j : Fin 47) : Response.realResult (Fin.natAdd 13 i) j = 0 :=
    free_row_zero _ (by simp) j
  have hc (i : Fin 34) (j : Fin 47) : Response.realResult j (Fin.natAdd 13 i) = 0 :=
    free_column_zero _ (by simp) j
  unfold networkEnergy
  change (1/2 : ℝ) * ∑ i : Fin (13+34), ∑ j : Fin (13+34),
    Response.realResult i j * sqDist (z i) (z j) = _
  rw [Fin.sum_univ_add]
  simp only [hr, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Fin.sum_univ_add]
  simp only [hc, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- A symmetric zero-diagonal sum is twice its upper triangle.  The actual
78-pair enumeration is supplied by a separate finite bijection gate, so this
real identity never expands the 169 symbolic matrix entries. -/
theorem pair_sum (F : Fin 13 → Fin 13 → ℝ)
    (hs : ∀ i j, F i j = F j i) (hd : ∀ i, F i i = 0) :
    (1/2 : ℝ) * ∑ i : Fin 13, ∑ j : Fin 13, F i j =
      ∑ e : Fin 78, F (Hessian.pairs e).1 (Hessian.pairs e).2 := by
  classical
  let T : ℝ := ∑ i : Fin 13, ∑ j : Fin 13, if i < j then F i j else 0
  let U : ℝ := ∑ i : Fin 13, ∑ j : Fin 13, if j < i then F i j else 0
  have hdecomp : (∑ i : Fin 13, ∑ j : Fin 13, F i j) = T+U := by
    dsimp [T, U]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst j
      simp [hd]
    · simp [h, not_lt_of_ge h.le]
  have hU : U = T := by
    dsimp [U, T]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  let S : Finset (Fin 13 × Fin 13) := Finset.univ.filter (fun p => p.1 < p.2)
  have hedges : (∑ e : Fin 78, F (Hessian.pairs e).1 (Hessian.pairs e).2) = T := by
    calc
      _ = ∑ p ∈ S, F p.1 p.2 := by
        apply Finset.sum_bij (fun e _ => Hessian.pairs e)
        · intro e _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Hessian.pair_lt e⟩
        · intro a _ b _ hab
          exact Hessian.pairs_injective hab
        · intro p hp
          obtain ⟨e, he⟩ := Hessian.pairs_surjective p (Finset.mem_filter.mp hp).2
          exact ⟨e, Finset.mem_univ _, he⟩
        · intro e _
          rfl
      _ = T := by
        dsimp [S, T]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hdecomp, hU, hedges]
  ring

theorem energy_pairs (z : Fin 47 → Point) :
    networkEnergy Response.realResult z =
      ∑ e : Fin 78, Response.conductance (Hessian.pairs e).1 (Hessian.pairs e).2 *
        sqDist (z (Data.anchorNode (Hessian.pairs e).1))
          (z (Data.anchorNode (Hessian.pairs e).2)) := by
  rw [energy_anchors]
  apply pair_sum
  · intro i j
    unfold Response.conductance
    rw [response_symmetric]
    congr 1
    unfold sqDist
    ring
  · intro i
    simp [sqDist]

noncomputable def gapPrefix (x : Fin 13 → ℝ) (j : Fin 13) : ℝ :=
  ∑ i : Fin 13, if i.val < j.val then x i else 0

@[simp] theorem prefix_zero (x : Fin 13 → ℝ) : gapPrefix x 0 = 0 := by simp [gapPrefix]

noncomputable def anchor (x : Fin 13 → ℝ) (j : Fin 13) : Point :=
  (Real.cos (2*Real.pi*gapPrefix x j), Real.sin (2*Real.pi*gapPrefix x j))

noncomputable def placement (x : Fin 13 → ℝ) (v : Fin 47) : Point :=
  if h : v.val < 13 then anchor x ⟨v.val,h⟩ else Stress.rootRealization v

@[simp] theorem placement_anchor (x : Fin 13 → ℝ) (j : Fin 13) :
    placement x (Data.anchorNode j) = anchor x j := by
  simp [placement, Data.anchorNode, j.isLt]

/-- Prefix differences are interval sums for arbitrary endpoint labels.
No 78-way real expression expansion is used. -/
theorem interval_sum_prefix (x : Fin 13 → ℝ) (p q : Fin 13)
    (hpq : p.val ≤ q.val) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin 13 => p.val ≤ i.val ∧ i.val < q.val), x i) =
      gapPrefix x q - gapPrefix x p := by
  rw [Finset.sum_filter]
  unfold gapPrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hip : i.val < p.val
  · have hiq : i.val < q.val := lt_of_lt_of_le hip hpq
    have hn : ¬ p.val ≤ i.val := not_le.mpr hip
    simp [hip, hiq, hn]
  · have hpi : p.val ≤ i.val := le_of_not_gt hip
    by_cases hiq : i.val < q.val <;> simp [hip, hpi, hiq]

theorem span_prefix (x : Fin 13 → ℝ) (e : Fin 78) :
    Hessian.span x e =
      if (Hessian.pairs e).2.val - (Hessian.pairs e).1.val ≤ 6 then
        gapPrefix x (Hessian.pairs e).2 - gapPrefix x (Hessian.pairs e).1
      else (∑ i : Fin 13, x i) -
        (gapPrefix x (Hessian.pairs e).2 - gapPrefix x (Hessian.pairs e).1) := by
  have hpq : (Hessian.pairs e).1.val ≤ (Hessian.pairs e).2.val :=
    (Hessian.pair_lt e).le
  have hi := interval_sum_prefix x (Hessian.pairs e).1 (Hessian.pairs e).2 hpq
  by_cases h : (Hessian.pairs e).2.val - (Hessian.pairs e).1.val ≤ 6
  · simpa only [Hessian.span, Hessian.gapSet, ite_eq_left h] using hi
  · simp only [Hessian.span, Hessian.gapSet, ite_eq_right h]
    have hs :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 13 =>
          (Hessian.pairs e).1.val ≤ i.val ∧ i.val < (Hessian.pairs e).2.val), x i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin 13 =>
          ¬ ((Hessian.pairs e).1.val ≤ i.val ∧ i.val < (Hessian.pairs e).2.val)), x i) =
        ∑ i : Fin 13, x i := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp_all
    rw [hi] at hs
    linarith

theorem anchor_distance (x : Fin 13 → ℝ) (hs : ∑ i, x i=1) (e : Fin 78) :
    sqDist (anchor x (Hessian.pairs e).1) (anchor x (Hessian.pairs e).2) =
      2*(1-Real.cos (2*Real.pi*Hessian.span x e)) := by
  have hcircle (a b : ℝ) : sqDist (Real.cos a,Real.sin a) (Real.cos b,Real.sin b) =
      2*(1-Real.cos (b-a)) := by
    rw [Real.cos_sub]
    dsimp [sqDist]
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  rw [anchor, anchor, hcircle, span_prefix, hs]
  split_ifs
  · congr 3
    ring
  · have ht : 2*Real.pi*(1-(gapPrefix x (Hessian.pairs e).2-gapPrefix x (Hessian.pairs e).1)) =
        2*Real.pi-(2*Real.pi*gapPrefix x (Hessian.pairs e).2-
          2*Real.pi*gapPrefix x (Hessian.pairs e).1) := by ring
    rw [ht, Real.cos_two_pi_sub]

noncomputable def energy (x : Fin 13 → ℝ) : ℝ :=
  ∑ e : Fin 78, 2*Response.conductance (Hessian.pairs e).1 (Hessian.pairs e).2 *
    (1-Real.cos (2*Real.pi*Hessian.span x e))

theorem energy_representation (x : Fin 13 → ℝ) (hs : ∑ i, x i=1) :
    networkEnergy Response.realResult (placement x) = energy x := by
  rw [energy_pairs]
  unfold energy
  apply Finset.sum_congr rfl
  intro e _
  rw [placement_anchor, placement_anchor, anchor_distance x hs e]
  ring

end DiskCovering.N21.Candidate.ResponseGeometry
