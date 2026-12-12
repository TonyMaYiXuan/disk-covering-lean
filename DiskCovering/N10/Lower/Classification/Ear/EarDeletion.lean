module

public import DiskCovering.N10.Lower.Classification.OuterFaceClassification
public import Mathlib.Data.List.FinRange
meta import DiskCovering.N10.Lower.Classification.OuterFaceClassification

@[expose] public section

/-!
Delete exactly the ear middle labels from the complete nine-cycle face
family. The retained labels are the explicit increasing filtered list of
Fin 9, and its cyclic successor skips exactly one deleted label or none.
The finite order check ranges over the 512 nine-label masks, never over
families of triangular faces. All face-family semantics come from the
preceding actual-family classification theorem.

The module proves q=9-e, exactly e ear gaps and 9-2e ordinary gaps, and gives
the actual reindexing and successor identities needed by `EarData`. It does
not assert that the points/edges in a geometric Voronoi diagram have already
been extracted or that deleting a label constructs those geometric points.
-/

namespace DiskCovering.N10.Lower.Classification.Ear.EarDeletion

open DiskCovering.N10.Lower.Classification.OuterFaceClassification

def previous (i : Fin 9) : Fin 9 := advance i 8

theorem next_previous : ∀ i : Fin 9, next (previous i) = i := by decide +kernel
theorem previous_next : ∀ i : Fin 9, previous (next i) = i := by decide +kernel

def NoAdjacent (ears : Finset (Fin 9)) : Prop := ∀ i ∈ ears, next i ∉ ears

instance (ears : Finset (Fin 9)) : Decidable (NoAdjacent ears) := by
  unfold NoAdjacent
  infer_instance

def survivors (ears : Finset (Fin 9)) : Finset (Fin 9) := Finset.univ \ ears

def survivorOrder (ears : Finset (Fin 9)) : List (Fin 9) :=
  (List.finRange 9).filter (fun i => i ∉ ears)

def label (ears : Finset (Fin 9)) (i : Fin (survivorOrder ears).length) : Fin 9 :=
  (survivorOrder ears).get i

def orderNext {ears : Finset (Fin 9)}
    (i : Fin (survivorOrder ears).length) : Fin (survivorOrder ears).length :=
  ⟨(i.val + 1) % (survivorOrder ears).length,
    Nat.mod_lt _ (by have h := i.isLt; omega)⟩

def skipNext (ears : Finset (Fin 9)) (i : Fin 9) : Fin 9 :=
  if next i ∈ ears then next (next i) else next i

/-- Explicit finite-order semantics for one deletion mask. The increasing
list is tied to its actual labels, and its cyclic successor is tied to the
actual original nine-cycle successor. -/
def OrderProperties (ears : Finset (Fin 9)) : Prop :=
  (survivorOrder ears).length = 9 - ears.card ∧
  (∀ i, label ears i ∉ ears) ∧
  (∀ j : Fin 9, j ∉ ears → ∃ i, label ears i = j) ∧
  Function.Injective (label ears) ∧
  (∀ i j : Fin (survivorOrder ears).length,
    i.val < j.val → (label ears i).val < (label ears j).val) ∧
  (NoAdjacent ears → ∀ i, label ears (orderNext i) = skipNext ears (label ears i))

instance (ears : Finset (Fin 9)) : Decidable (OrderProperties ears) := by
  unfold OrderProperties
  infer_instance

private theorem finRange9_pairwise_lt :
    (List.finRange 9).Pairwise (fun a b : Fin 9 => a.val < b.val) := by
  decide +kernel

private theorem orderProperties_all (ears : Finset (Fin 9)) : OrderProperties ears := by
  have hmem : ∀ j : Fin 9, j ∈ survivorOrder ears ↔ j ∉ ears := by
    intro j
    simp [survivorOrder]
  have hnd : (survivorOrder ears).Nodup := (List.nodup_finRange 9).filter _
  have hpair : (survivorOrder ears).Pairwise (fun a b : Fin 9 => a.val < b.val) :=
    finRange9_pairwise_lt.filter _
  have hnot : ∀ i, label ears i ∉ ears := fun i => (hmem _).mp (List.get_mem _ i)
  have hsurj : ∀ j : Fin 9, j ∉ ears → ∃ i, label ears i = j := fun j hj => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmem j).mpr hj)
    exact ⟨i, hi⟩
  have hmono : ∀ i j : Fin (survivorOrder ears).length,
      i.val < j.val → (label ears i).val < (label ears j).val := by
    intro i j hij
    exact List.pairwise_iff_get.mp hpair i j hij
  have hinj : Function.Injective (label ears) := by
    intro i j hij
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact absurd (congrArg Fin.val hij) (Nat.ne_of_lt (hmono i j h))
    · exact Fin.ext h
    · exact absurd (congrArg Fin.val hij) (Nat.ne_of_gt (hmono j i h))
  have hlen : (survivorOrder ears).length = 9 - ears.card := by
    have hto : (survivorOrder ears).toFinset = Finset.univ \ ears := by
      ext j
      simp [hmem]
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_sdiff_of_subset (Finset.subset_univ ears)]
    simp
  refine ⟨hlen, hnot, hsurj, hinj, hmono, ?_⟩
  intro hsep i
  set a := label ears i
  set b := skipNext ears a
  have hnext_val : ∀ x : Fin 9, (next x).val = (x.val + 1) % 9 := by decide +kernel
  have hb_not : b ∉ ears := by
    dsimp [b, skipNext]
    split
    · rename_i hna
      exact hsep (next a) hna
    · rename_i hna
      exact hna
  obtain ⟨k, hk⟩ := hsurj b hb_not
  suffices hord : orderNext i = k by rw [hord, hk]
  have hlt_eq : ∀ u v : Fin (survivorOrder ears).length,
      (label ears u).val < (label ears v).val → u.val < v.val := by
    intro u v huv
    rcases Nat.lt_trichotomy u.val v.val with h | h | h
    · exact h
    · exact absurd huv (by rw [Fin.ext h]; exact Nat.lt_irrefl _)
    · exact absurd (Nat.lt_trans huv (hmono v u h)) (Nat.lt_irrefl _)
  have hno_between : ∀ u : Fin (survivorOrder ears).length, (label ears u).val ≠ a.val →
      ¬ ((a.val < (label ears u).val ∧ (label ears u).val < b.val) ∨
         (b.val ≤ a.val ∧ (a.val < (label ears u).val ∨ (label ears u).val < b.val))) := by
    intro u hne hbad
    have hu_not : label ears u ∉ ears := hnot u
    have ha9 : a.val < 9 := a.isLt
    have hu9 : (label ears u).val < 9 := (label ears u).isLt
    have hna_val : (next a).val = (a.val + 1) % 9 := hnext_val a
    have hnna_val : (next (next a)).val = ((a.val + 1) % 9 + 1) % 9 := by
      rw [hnext_val, hna_val]
    dsimp [b, skipNext] at hbad
    split at hbad
    · rename_i hna
      have hu_ne_na : (label ears u).val ≠ (next a).val := fun heq => hu_not (Fin.ext heq ▸ hna)
      omega
    · omega
  by_cases hwrap : a.val < b.val
  · have hik : i.val < k.val := hlt_eq i k (hk.symm ▸ hwrap)
    have hstep : k.val = i.val + 1 := by
      by_contra hne
      have hmid_lt : i.val + 1 < k.val := by omega
      let m : Fin (survivorOrder ears).length := ⟨i.val + 1, lt_trans hmid_lt k.isLt⟩
      have h1 : a.val < (label ears m).val := hmono i m (by show i.val < i.val + 1; omega)
      have h2 : (label ears m).val < b.val := hk ▸ hmono m k hmid_lt
      exact hno_between m (Nat.ne_of_gt h1) (Or.inl ⟨h1, h2⟩)
    apply Fin.ext
    dsimp [orderNext]
    have hlt : i.val + 1 < (survivorOrder ears).length := hstep ▸ k.isLt
    rw [Nat.mod_eq_of_lt hlt]
    exact hstep.symm
  · have hba : b.val ≤ a.val := Nat.le_of_not_lt hwrap
    have hi_last : i.val + 1 = (survivorOrder ears).length := by
      by_contra hne
      have hlt : i.val + 1 < (survivorOrder ears).length := by have := i.isLt; omega
      let m : Fin (survivorOrder ears).length := ⟨i.val + 1, hlt⟩
      have h1 : a.val < (label ears m).val := hmono i m (by show i.val < i.val + 1; omega)
      exact hno_between m (Nat.ne_of_gt h1) (Or.inr ⟨hba, Or.inl h1⟩)
    have hk_zero : k.val = 0 := by
      by_contra hne
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hne
      let z : Fin (survivorOrder ears).length := ⟨0, lt_trans hk_pos k.isLt⟩
      have h2 : (label ears z).val < b.val := hk ▸ hmono z k hk_pos
      have hz_ne : (label ears z).val ≠ a.val := by omega
      exact hno_between z hz_ne (Or.inr ⟨hba, Or.inr h2⟩)
    apply Fin.ext
    dsimp [orderNext]
    rw [hi_last, Nat.mod_self, hk_zero]

def survivorOrderCheck : Bool := decide (∀ ears : Finset (Fin 9), OrderProperties ears)

theorem survivorOrderCheck_true : survivorOrderCheck = true := by
  unfold survivorOrderCheck
  exact @decide_eq_true _ _ orderProperties_all

theorem survivorOrderCheck_sound (hcheck : survivorOrderCheck = true) :
    ∀ ears : Finset (Fin 9), OrderProperties ears := by
  unfold survivorOrderCheck at hcheck
  exact of_decide_eq_true hcheck

theorem survivorOrder_length (ears : Finset (Fin 9)) :
    (survivorOrder ears).length = 9 - ears.card :=
  (survivorOrderCheck_sound survivorOrderCheck_true ears).1

theorem label_not_ear (ears : Finset (Fin 9)) (i : Fin (survivorOrder ears).length) :
    label ears i ∉ ears :=
  (survivorOrderCheck_sound survivorOrderCheck_true ears).2.1 i

theorem label_surjective (ears : Finset (Fin 9)) (j : Fin 9) (hj : j ∉ ears) :
    ∃ i, label ears i = j :=
  (survivorOrderCheck_sound survivorOrderCheck_true ears).2.2.1 j hj

theorem label_injective (ears : Finset (Fin 9)) : Function.Injective (label ears) :=
  (survivorOrderCheck_sound survivorOrderCheck_true ears).2.2.2.1

theorem label_strictMono (ears : Finset (Fin 9))
    (i j : Fin (survivorOrder ears).length) (hij : i.val < j.val) :
    (label ears i).val < (label ears j).val :=
  (survivorOrderCheck_sound survivorOrderCheck_true ears).2.2.2.2.1 i j hij

theorem label_orderNext (ears : Finset (Fin 9)) (hsep : NoAdjacent ears)
    (i : Fin (survivorOrder ears).length) :
    label ears (orderNext i) = skipNext ears (label ears i) :=
  (survivorOrderCheck_sound survivorOrderCheck_true ears).2.2.2.2.2 hsep i

theorem survivors_card (ears : Finset (Fin 9)) : (survivors ears).card = 9 - ears.card := by
  rw [survivors, Finset.card_sdiff_of_subset (Finset.subset_univ ears)]
  simp

theorem label_mem_survivors (ears : Finset (Fin 9)) (i : Fin (survivorOrder ears).length) :
    label ears i ∈ survivors ears := by
  simp [survivors, label_not_ear ears i]

theorem label_image_univ (ears : Finset (Fin 9)) :
    Finset.univ.image (label ears) = survivors ears := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact label_mem_survivors ears i
  · intro hj
    have hnot : j ∉ ears := by simpa [survivors] using hj
    obtain ⟨i, hi⟩ := label_surjective ears j hnot
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩

/-- Each deleted middle has a retained predecessor, because two adjacent
ear middles would share a boundary edge. -/
theorem previous_not_ear {ears : Finset (Fin 9)} (hsep : NoAdjacent ears)
    {j : Fin 9} (hj : j ∈ ears) : previous j ∉ ears := by
  intro hp
  have h := hsep (previous j) hp
  rw [next_previous] at h
  exact h hj

def gapStarts (ears : Finset (Fin 9)) : Finset (Fin 9) :=
  (survivors ears).filter (fun i => next i ∈ ears)

/-- The actual skipped original label is a bijection from ear gaps to ears. -/
theorem gapStarts_image_next {ears : Finset (Fin 9)} (hsep : NoAdjacent ears) :
    (gapStarts ears).image next = ears := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hi).2
  · intro hj
    apply Finset.mem_image.mpr
    refine ⟨previous j, ?_, next_previous j⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simp [survivors, previous_not_ear hsep hj]
    · simpa only [next_previous] using hj

theorem gapStarts_card {ears : Finset (Fin 9)} (hsep : NoAdjacent ears) :
    (gapStarts ears).card = ears.card := by
  have h := congrArg Finset.card (gapStarts_image_next hsep)
  rw [Finset.card_image_of_injective (gapStarts ears) next_injective] at h
  exact h

/-- Ear-gap labels in the retained, ordered index type consumed by EarData. -/
def earIndices (ears : Finset (Fin 9)) : Finset (Fin (survivorOrder ears).length) :=
  Finset.univ.filter (fun i => next (label ears i) ∈ ears)

theorem earIndices_image_label (ears : Finset (Fin 9)) :
    (earIndices ears).image (label ears) = gapStarts ears := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_filter.mpr ⟨label_mem_survivors ears i, ?_⟩
    exact (Finset.mem_filter.mp hi).2
  · intro hj
    obtain ⟨hretained, hnext⟩ := Finset.mem_filter.mp hj
    have hnot : j ∉ ears := by simpa [survivors] using hretained
    obtain ⟨i, hi⟩ := label_surjective ears j hnot
    apply Finset.mem_image.mpr
    refine ⟨i, ?_, hi⟩
    simp only [earIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [hi] using hnext

theorem earIndices_card {ears : Finset (Fin 9)} (hsep : NoAdjacent ears) :
    (earIndices ears).card = ears.card := by
  have h := congrArg Finset.card (earIndices_image_label ears)
  rw [Finset.card_image_of_injective (earIndices ears) (label_injective ears),
    gapStarts_card hsep] at h
  exact h

def ordinaryIndices (ears : Finset (Fin 9)) : Finset (Fin (survivorOrder ears).length) :=
  Finset.univ \ earIndices ears

theorem ordinaryIndices_card {ears : Finset (Fin 9)} (hsep : NoAdjacent ears) :
    (ordinaryIndices ears).card = 9 - 2 * ears.card := by
  rw [ordinaryIndices, Finset.card_sdiff_of_subset (Finset.subset_univ (earIndices ears))]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hlength := survivorOrder_length ears
  have hearCard := earIndices_card hsep
  omega

/-- The two possible gaps are tied to the actual surviving cycle labels. -/
theorem ear_gap_successor {ears : Finset (Fin 9)} (hsep : NoAdjacent ears)
    (i : Fin (survivorOrder ears).length) (hi : i ∈ earIndices ears) :
    label ears (orderNext i) = next (next (label ears i)) := by
  have hmem : next (label ears i) ∈ ears := (Finset.mem_filter.mp hi).2
  rw [label_orderNext ears hsep, skipNext, ite_eq_left hmem]

theorem ordinary_gap_successor {ears : Finset (Fin 9)} (hsep : NoAdjacent ears)
    (i : Fin (survivorOrder ears).length) (hi : i ∈ ordinaryIndices ears) :
    label ears (orderNext i) = next (label ears i) := by
  have hnot : next (label ears i) ∉ ears := by
    simpa [ordinaryIndices, earIndices] using hi
  rw [label_orderNext ears hsep, skipNext, ite_eq_right hnot]

/-- Exact survivor and gap counts for the complete actual face family. -/
theorem family_deletion_counts {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) :
    (survivorOrder (earMiddles faces)).length = 9 - faces.card ∧
    (earIndices (earMiddles faces)).card = faces.card ∧
    (ordinaryIndices (earMiddles faces)).card = 9 - 2 * faces.card := by
  have hsep : NoAdjacent (earMiddles faces) := earMiddles_no_adjacent G
  have hcard := faces_card_eq_earMiddles_card G
  constructor
  · rw [survivorOrder_length, ← hcard]
  constructor
  · rw [earIndices_card hsep, ← hcard]
  · rw [ordinaryIndices_card hsep, ← hcard]

theorem family_survivor_count_positive {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) : 0 < (survivorOrder (earMiddles faces)).length := by
  have hcount := (family_deletion_counts G).1
  have hfour := outer_face_count_le_four G
  omega

end DiskCovering.N10.Lower.Classification.Ear.EarDeletion
