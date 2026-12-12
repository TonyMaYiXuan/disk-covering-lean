module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
A chord of a four- or five-vertex simple cycle splits its antisymmetric
weight into two shorter cycles. All new edges are the original edges or the
same chord in one of its two directions. Only the finite index identities
are computed; the real-weight identity and support transport are proved.
-/

namespace DiskCovering.N15.Lower.Geometry.FiniteShortCycle

open scoped BigOperators
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

variable {V : Type*}

def cycleWeight {n : ℕ} (w : V → V → ℝ) (v : Fin n → V) : ℝ :=
  ∑ i,w (v i) (v (finRotate n i))

structure ShortCycle (bound : ℕ) (Good : V → V → Prop) (w : V → V → ℝ) where
  length : ℕ
  length_ge_three : 3 ≤ length
  length_lt : length < bound
  vertex : Fin length → V
  vertex_injective : Function.Injective vertex
  edges : ∀ i,Good (vertex i) (vertex (finRotate length i))
  weight_ne_zero : cycleWeight w vertex ≠ 0

def triLeft4 : Fin 3 → Fin 4 := ![0,1,2]
def triRight4 : Fin 3 → Fin 4 := ![0,2,3]
def triLeft5 : Fin 3 → Fin 5 := ![0,1,2]
def quadRight5 : Fin 4 → Fin 5 := ![0,2,3,4]

theorem triLeft4_injective : Function.Injective triLeft4 := by decide +kernel
theorem triRight4_injective : Function.Injective triRight4 := by decide +kernel
theorem triLeft5_injective : Function.Injective triLeft5 := by decide +kernel
theorem quadRight5_injective : Function.Injective quadRight5 := by decide +kernel

theorem cycleWeight_three (w : V → V → ℝ) (v : Fin 3 → V) :
    cycleWeight w v = w (v 0) (v 1)+w (v 1) (v 2)+w (v 2) (v 0) := by
  norm_num [cycleWeight,Fin.sum_univ_succ,finRotate_apply,Fin.add_def]
  simp only [← add_assoc]

theorem cycleWeight_four (w : V → V → ℝ) (v : Fin 4 → V) :
    cycleWeight w v = w (v 0) (v 1)+w (v 1) (v 2)+
      w (v 2) (v 3)+w (v 3) (v 0) := by
  norm_num [cycleWeight,Fin.sum_univ_succ,finRotate_apply,Fin.add_def]
  simp only [← add_assoc]

theorem cycleWeight_five (w : V → V → ℝ) (v : Fin 5 → V) :
    cycleWeight w v = w (v 0) (v 1)+w (v 1) (v 2)+
      w (v 2) (v 3)+w (v 3) (v 4)+w (v 4) (v 0) := by
  norm_num [cycleWeight,Fin.sum_univ_succ,finRotate_apply,Fin.add_def]
  simp only [← add_assoc]

theorem four_split_weight (w : V → V → ℝ)
    (hw : ∀ u v,w v u = -w u v) (v : Fin 4 → V) :
    cycleWeight w v =
      cycleWeight w (v ∘ triLeft4)+cycleWeight w (v ∘ triRight4) := by
  rw [cycleWeight_four,cycleWeight_three,cycleWeight_three]
  simp only [Function.comp_apply]
  simp only [triLeft4,triRight4,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [hw (v 0) (v 2)]
  ring

theorem five_split_weight (w : V → V → ℝ)
    (hw : ∀ u v,w v u = -w u v) (v : Fin 5 → V) :
    cycleWeight w v =
      cycleWeight w (v ∘ triLeft5)+cycleWeight w (v ∘ quadRight5) := by
  rw [cycleWeight_five,cycleWeight_three,cycleWeight_four]
  simp only [Function.comp_apply]
  simp only [triLeft5,quadRight5,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  rw [hw (v 0) (v 2)]
  ring

theorem four_canonical_chord (Good : V → V → Prop)
    (hGood : ∀ u v,Good u v → Good v u)
    (w : V → V → ℝ) (hw : ∀ u v,w v u = -w u v)
    (v : Fin 4 → V) (hinj : Function.Injective v)
    (hedge : ∀ i,Good (v i) (v (finRotate 4 i)))
    (hchord : Good (v 0) (v 2)) (hsum : cycleWeight w v ≠ 0) :
    Nonempty (ShortCycle 4 Good w) := by
  have hleft : ∀ i : Fin 3,Good ((v ∘ triLeft4) i)
      ((v ∘ triLeft4) (finRotate 3 i)) := by
    intro i
    fin_cases i
    · simpa [Function.comp_apply,triLeft4,finRotate_apply,Fin.add_def] using hedge 0
    · simpa [Function.comp_apply,triLeft4,finRotate_apply,Fin.add_def] using hedge 1
    · simpa [Function.comp_apply,triLeft4,finRotate_apply,Fin.add_def] using hGood _ _ hchord
  have hright : ∀ i : Fin 3,Good ((v ∘ triRight4) i)
      ((v ∘ triRight4) (finRotate 3 i)) := by
    intro i
    fin_cases i
    · simpa [Function.comp_apply,triRight4,finRotate_apply,Fin.add_def] using hchord
    · simpa [Function.comp_apply,triRight4,finRotate_apply,Fin.add_def] using hedge 2
    · simpa [Function.comp_apply,triRight4,finRotate_apply,Fin.add_def] using hedge 3
  by_cases h : cycleWeight w (v ∘ triLeft4) ≠ 0
  · exact ⟨⟨3,by omega,by omega,v ∘ triLeft4,hinj.comp triLeft4_injective,hleft,h⟩⟩
  · have h' : cycleWeight w (v ∘ triRight4) ≠ 0 := by
      intro hz
      apply hsum
      rw [four_split_weight w hw,not_ne_iff.mp h,hz,zero_add]
    exact ⟨⟨3,by omega,by omega,v ∘ triRight4,hinj.comp triRight4_injective,hright,h'⟩⟩

theorem five_canonical_chord (Good : V → V → Prop)
    (hGood : ∀ u v,Good u v → Good v u)
    (w : V → V → ℝ) (hw : ∀ u v,w v u = -w u v)
    (v : Fin 5 → V) (hinj : Function.Injective v)
    (hedge : ∀ i,Good (v i) (v (finRotate 5 i)))
    (hchord : Good (v 0) (v 2)) (hsum : cycleWeight w v ≠ 0) :
    Nonempty (ShortCycle 5 Good w) := by
  have hleft : ∀ i : Fin 3,Good ((v ∘ triLeft5) i)
      ((v ∘ triLeft5) (finRotate 3 i)) := by
    intro i
    fin_cases i
    · simpa [Function.comp_apply,triLeft5,finRotate_apply,Fin.add_def] using hedge 0
    · simpa [Function.comp_apply,triLeft5,finRotate_apply,Fin.add_def] using hedge 1
    · simpa [Function.comp_apply,triLeft5,finRotate_apply,Fin.add_def] using hGood _ _ hchord
  have hright : ∀ i : Fin 4,Good ((v ∘ quadRight5) i)
      ((v ∘ quadRight5) (finRotate 4 i)) := by
    intro i
    fin_cases i
    · simpa [Function.comp_apply,quadRight5,finRotate_apply,Fin.add_def] using hchord
    · simpa [Function.comp_apply,quadRight5,finRotate_apply,Fin.add_def] using hedge 2
    · simpa [Function.comp_apply,quadRight5,finRotate_apply,Fin.add_def] using hedge 3
    · simpa [Function.comp_apply,quadRight5,finRotate_apply,Fin.add_def] using hedge 4
  by_cases h : cycleWeight w (v ∘ triLeft5) ≠ 0
  · exact ⟨⟨3,by omega,by omega,v ∘ triLeft5,hinj.comp triLeft5_injective,hleft,h⟩⟩
  · have h' : cycleWeight w (v ∘ quadRight5) ≠ 0 := by
      intro hz
      apply hsum
      rw [five_split_weight w hw,not_ne_iff.mp h,hz,zero_add]
    exact ⟨⟨4,by omega,by omega,v ∘ quadRight5,hinj.comp quadRight5_injective,hright,h'⟩⟩

def shift4 (i : Fin 4) : Equiv.Perm (Fin 4) := (finRotate 4)^i.val
def shift5 (i : Fin 5) : Equiv.Perm (Fin 5) := (finRotate 5)^i.val

theorem shift4_zero : ∀ i : Fin 4,shift4 i 0 = i := by decide +kernel
theorem shift5_zero : ∀ i : Fin 5,shift5 i 0 = i := by decide +kernel
theorem shift4_next : ∀ i j : Fin 4,
    shift4 i (finRotate 4 j) = finRotate 4 (shift4 i j) := by decide +kernel
theorem shift5_next : ∀ i j : Fin 5,
    shift5 i (finRotate 5 j) = finRotate 5 (shift5 i j) := by decide +kernel

theorem four_chord_rotation : ∀ i j : Fin 4,
    i ≠ j → j ≠ finRotate 4 i → i ≠ finRotate 4 j → shift4 i 2 = j := by decide +kernel

theorem five_chord_rotation : ∀ i j : Fin 5,
    i ≠ j → j ≠ finRotate 5 i → i ≠ finRotate 5 j →
      shift5 i 2 = j ∨ shift5 j 2 = i := by decide +kernel

theorem cycleWeight_reindex {n : ℕ} (w : V → V → ℝ) (v : Fin n → V)
    (e : Equiv.Perm (Fin n))
    (he : ∀ i,e (finRotate n i) = finRotate n (e i)) :
    cycleWeight w (v ∘ e) = cycleWeight w v := by
  unfold cycleWeight
  simp only [Function.comp_apply,he]
  exact Equiv.sum_comp e (fun i => w (v i) (v (finRotate n i)))

theorem four_chord (Good : V → V → Prop)
    (hGood : ∀ u v,Good u v → Good v u)
    (w : V → V → ℝ) (hw : ∀ u v,w v u = -w u v)
    (v : Fin 4 → V) (hinj : Function.Injective v)
    (hedge : ∀ i,Good (v i) (v (finRotate 4 i)))
    (i j : Fin 4) (hij : i ≠ j)
    (hnext : j ≠ finRotate 4 i) (hprev : i ≠ finRotate 4 j)
    (hchord : Good (v i) (v j)) (hsum : cycleWeight w v ≠ 0) :
    Nonempty (ShortCycle 4 Good w) := by
  let v' := v ∘ shift4 i
  apply four_canonical_chord Good hGood w hw v' (hinj.comp (shift4 i).injective)
  · intro a
    dsimp only [v',Function.comp_apply]
    rw [shift4_next]
    exact hedge _
  · simpa only [v',Function.comp_apply,shift4_zero,four_chord_rotation i j hij hnext hprev]
      using hchord
  · rwa [cycleWeight_reindex w v (shift4 i) (shift4_next i)]

theorem five_chord (Good : V → V → Prop)
    (hGood : ∀ u v,Good u v → Good v u)
    (w : V → V → ℝ) (hw : ∀ u v,w v u = -w u v)
    (v : Fin 5 → V) (hinj : Function.Injective v)
    (hedge : ∀ i,Good (v i) (v (finRotate 5 i)))
    (i j : Fin 5) (hij : i ≠ j)
    (hnext : j ≠ finRotate 5 i) (hprev : i ≠ finRotate 5 j)
    (hchord : Good (v i) (v j)) (hsum : cycleWeight w v ≠ 0) :
    Nonempty (ShortCycle 5 Good w) := by
  have hmake (a b : Fin 5) (hab : shift5 a 2 = b) (hed : Good (v a) (v b)) :
      Nonempty (ShortCycle 5 Good w) := by
    let v' := v ∘ shift5 a
    apply five_canonical_chord Good hGood w hw v' (hinj.comp (shift5 a).injective)
    · intro i
      dsimp only [v',Function.comp_apply]
      rw [shift5_next]
      exact hedge _
    · simpa only [v',Function.comp_apply,shift5_zero,hab] using hed
    · rwa [cycleWeight_reindex w v (shift5 a) (shift5_next a)]
  rcases five_chord_rotation i j hij hnext hprev with h | h
  · exact hmake i j h hchord
  · exact hmake j i h (hGood _ _ hchord)

/-- Four and five are the only cardinalities used by the core reduction.
The finite chord conclusion retains physical vertices, edge support and the
same real antisymmetric weight. -/
theorem of_chord {n : ℕ} (hn : n = 4 ∨ n = 5)
    (Good : V → V → Prop) (hGood : ∀ u v,Good u v → Good v u)
    (w : V → V → ℝ) (hw : ∀ u v,w v u = -w u v)
    (v : Fin n → V) (hinj : Function.Injective v)
    (hedge : ∀ i,Good (v i) (v (finRotate n i)))
    (i j : Fin n) (hij : i ≠ j)
    (hnext : j ≠ finRotate n i) (hprev : i ≠ finRotate n j)
    (hchord : Good (v i) (v j)) (hsum : cycleWeight w v ≠ 0) :
    Nonempty (ShortCycle n Good w) := by
  rcases hn with rfl | rfl
  · exact four_chord Good hGood w hw v hinj hedge i j hij hnext hprev hchord hsum
  · exact five_chord Good hGood w hw v hinj hedge i j hij hnext hprev hchord hsum

end DiskCovering.N15.Lower.Geometry.FiniteShortCycle
