module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! A balanced orientation of the edges of one finite simple ring is
coherent: all edges run in the same cyclic direction. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

open Function

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- If every edge of an injectively labelled cyclic ring occurs once, a
balanced directed edge family cannot change direction around that ring. -/
theorem coherent_cycle_orientation {n : ℕ} (hn : 3 ≤ n)
    (b : Fin n → V) (hb : Injective b) (E : Finset (V × V))
    (hbal : Balanced E)
    (hrev : ∀ u v, (u, v) ∈ E → (v, u) ∉ E)
    (hsupport : ∀ u v, (u, v) ∈ E →
      ∃ i, (u = b i ∧ v = b (finRotate n i)) ∨
        (v = b i ∧ u = b (finRotate n i)))
    (hcover : ∀ i, (b i, b (finRotate n i)) ∈ E ∨
      (b (finRotate n i), b i) ∈ E) :
    (∀ i, (b i, b (finRotate n i)) ∈ E) ∨
      (∀ i, (b (finRotate n i), b i) ∈ E) := by
  classical
  have hstep (i : Fin n) (hi : (b i, b (finRotate n i)) ∈ E) :
      (b (finRotate n i), b (finRotate n (finRotate n i))) ∈ E := by
    have hin : (incoming E (b (finRotate n i))).Nonempty := by
      exact ⟨(b i, b (finRotate n i)), Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    have hout : (outgoing E (b (finRotate n i))).Nonempty := by
      apply Finset.card_pos.mp
      rw [hbal (b (finRotate n i))]
      exact Finset.card_pos.mpr hin
    obtain ⟨⟨u, v⟩, huv⟩ := hout
    have he : (u, v) ∈ E := (Finset.mem_filter.mp huv).1
    have hu : u = b (finRotate n i) := (Finset.mem_filter.mp huv).2
    obtain ⟨j, hj | hj⟩ := hsupport u v he
    · have hj' : j = finRotate n i := hb (hj.1.symm.trans hu)
      subst j
      simpa only [hu, hj.2] using he
    · have hj' : finRotate n j = finRotate n i := hb (hj.2.symm.trans hu)
      have hji : j = i := (finRotate n).injective hj'
      subst j
      have hback : (b (finRotate n i), b i) ∈ E := by simpa only [hu, hj.1] using he
      exact False.elim (hrev _ _ hi hback)
  have hseq (j : Fin n) (hj : (b j, b (finRotate n j)) ∈ E) :
      ∀ k, (b ((finRotate n)^[k] j), b (finRotate n ((finRotate n)^[k] j))) ∈ E := by
    intro k
    induction k with
    | zero => exact hj
    | succ k ih =>
        simpa only [iterate_succ_apply'] using hstep ((finRotate n)^[k] j) ih
  let zero : Fin n := ⟨0, by omega⟩
  have hforward_of_any (j : Fin n) (hj : (b j, b (finRotate n j)) ∈ E) :
      ∀ i, (b i, b (finRotate n i)) ∈ E := by
    have hz : (finRotate n)^[n - j.val] j = zero := by
      apply Fin.ext
      rw [finRotate_iterate_val, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
      simp [zero]
    have hzero := hseq j hj (n - j.val)
    rw [hz] at hzero
    intro i
    have hi : (finRotate n)^[i.val] zero = i := by
      apply Fin.ext
      rw [finRotate_iterate_val]
      simp [zero, Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using hseq zero hzero i.val
  rcases hcover zero with hz | hz
  · exact Or.inl (hforward_of_any zero hz)
  · right
    intro i
    rcases hcover i with hi | hi
    · have hzero := hforward_of_any i hi zero
      exact False.elim (hrev _ _ hzero hz)
    · exact hi

end DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
