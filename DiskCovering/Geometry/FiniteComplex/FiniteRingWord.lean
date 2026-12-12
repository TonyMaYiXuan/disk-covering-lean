module

public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-! The nonstationary steps of a closed word that uses each unoriented ring
edge exactly once all have one common direction. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

open Function
open scoped Classical

noncomputable section

theorem cyclic_word_ring_orientation {m n : ℕ} (hn : 3 ≤ n)
    (word : Fin m → Fin n)
    (hstep : ∀ i, word i = word (finRotate m i) ∨
      word (finRotate m i) = finRotate n (word i) ∨
      word i = finRotate n (word (finRotate m i)))
    (hunique : ∀ i j, word i ≠ word (finRotate m i) →
      word j ≠ word (finRotate m j) →
      s(word i,word (finRotate m i)) = s(word j,word (finRotate m j)) → i = j)
    (hcover : ∀ k : Fin n, ∃ i,
      s(word i,word (finRotate m i)) = s(k,finRotate n k)) :
    (∀ i, word i = word (finRotate m i) ∨
      word (finRotate m i) = finRotate n (word i)) ∨
    (∀ i, word i = word (finRotate m i) ∨
      word i = finRotate n (word (finRotate m i))) := by
  classical
  let J : Finset (Fin m) := Finset.univ.filter (fun i => word i ≠ word (finRotate m i))
  let edge : Fin m → Fin n × Fin n := fun i => (word i,word (finRotate m i))
  let E : Finset (Fin n × Fin n) := J.image edge
  have hnonloop (k : Fin n) : k ≠ finRotate n k := by
    intro h
    have hv := congrArg Fin.val h
    rw [finRotate_val] at hv
    by_cases hlt : k.val+1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have he : k.val+1 = n := by have := k.isLt; omega
      rw [he,Nat.mod_self] at hv
      omega
  have hinj : Set.InjOn edge J := by
    intro i hi j hj he
    apply hunique i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact congrArg (fun p : Fin n × Fin n => s(p.1,p.2)) he
  have hrev : ∀ u v, (u,v) ∈ E → (v,u) ∉ E := by
    intro u v huv hvu
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp huv
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hvu
    have hp : s(word i,word (finRotate m i)) = s(word j,word (finRotate m j)) := by
      have h1 := congrArg (fun p : Fin n × Fin n => s(p.1,p.2)) hei
      have h2 := congrArg (fun p : Fin n × Fin n => s(p.1,p.2)) hej
      exact h1.trans (by simpa only [Sym2.eq_swap] using h2.symm)
    have hij := hunique i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hp
    subst j
    have he : (u,v) = (v,u) := hei.symm.trans hej
    have huv' : u = v := congrArg Prod.fst he
    have hw : word i = word (finRotate m i) := by
      have h1 : word i = u := congrArg Prod.fst hei
      have h2 : word (finRotate m i) = v := congrArg Prod.snd hei
      exact h1.trans (huv'.trans h2.symm)
    exact (Finset.mem_filter.mp hi).2 hw
  have hsupp : ∀ u v, (u,v) ∈ E →
      ∃ i, (u = i ∧ v = finRotate n i) ∨ (v = i ∧ u = finRotate n i) := by
    intro u v he
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp he
    have h1 : word i = u := congrArg Prod.fst hei
    have h2 : word (finRotate m i) = v := congrArg Prod.snd hei
    rcases hstep i with hstay | hfor | hback
    · exact False.elim ((Finset.mem_filter.mp hi).2 hstay)
    · exact ⟨word i,Or.inl ⟨h1.symm,by rw [←h2,hfor]⟩⟩
    · exact ⟨word (finRotate m i),Or.inr ⟨h2.symm,by rw [←h1,hback]⟩⟩
  have hcov : ∀ k, (k,finRotate n k) ∈ E ∨ (finRotate n k,k) ∈ E := by
    intro k
    obtain ⟨i,hi⟩ := hcover k
    have hne : word i ≠ word (finRotate m i) := by
      intro he
      rw [he] at hi
      rcases Sym2.eq_iff.mp hi with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hnonloop k (h1.symm.trans h2)
      · exact hnonloop k (h2.symm.trans h1)
    have hmem : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩
    rcases Sym2.eq_iff.mp hi with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left
      exact Finset.mem_image.mpr ⟨i,hmem,Prod.ext h1 h2⟩
    · right
      exact Finset.mem_image.mpr ⟨i,hmem,Prod.ext h1 h2⟩
  have hbal : Balanced E := by
    intro v
    let ins : Finset (Fin m) := J.filter (fun i => word (finRotate m i) = v)
    let outs : Finset (Fin m) := J.filter (fun i => word i = v)
    let insAll : Finset (Fin m) := Finset.univ.filter (fun i => word (finRotate m i) = v)
    let outsAll : Finset (Fin m) := Finset.univ.filter (fun i => word i = v)
    let idle : Finset (Fin m) := Finset.univ.filter (fun i => word i = word (finRotate m i))
    have hin : incoming E v = ins.image edge := by
      simp [incoming,E,ins,edge,Finset.filter_image]
    have hout : outgoing E v = outs.image edge := by
      simp [outgoing,E,outs,edge,Finset.filter_image]
    have hInjIns : Set.InjOn edge ins := by
      intro i hi j hj he
      exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he
    have hInjOuts : Set.InjOn edge outs := by
      intro i hi j hj he
      exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he
    have hiEq : ins = insAll \ idle := by
      ext i
      simp [ins,J,insAll,idle, and_comm]
    have hoEq : outs = outsAll \ idle := by
      ext i
      simp [outs,J,outsAll,idle, and_comm]
    have hsame : insAll ∩ idle = outsAll ∩ idle := by
      ext i
      simp only [Finset.mem_inter,insAll,outsAll,idle,Finset.mem_filter,
        Finset.mem_univ,true_and]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h2.trans h1,h2⟩
      · rintro ⟨h1,h2⟩
        exact ⟨h2.symm.trans h1,h2⟩
    have himage : insAll.image (finRotate m) = outsAll := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
      · intro hi
        let j := (finRotate m).symm i
        have hj : finRotate m j = i := (finRotate m).apply_symm_apply i
        refine Finset.mem_image.mpr ⟨j,?_,hj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj]; exact (Finset.mem_filter.mp hi).2⟩
    have hAll : insAll.card = outsAll.card := by
      rw [←himage,Finset.card_image_of_injective _ (finRotate m).injective]
    have hIn := Finset.card_sdiff_add_card_inter insAll idle
    have hOut := Finset.card_sdiff_add_card_inter outsAll idle
    rw [←hiEq,hsame] at hIn
    rw [←hoEq] at hOut
    rw [hout,hin,Finset.card_image_of_injOn hInjOuts,Finset.card_image_of_injOn hInjIns]
    omega
  have hcoh := coherent_cycle_orientation hn (fun x : Fin n => x) Function.injective_id E
    hbal hrev hsupp hcov
  rcases hcoh with hfor | hback
  · left
    intro i
    rcases hstep i with hstay | hstep | hstep
    · exact Or.inl hstay
    · exact Or.inr hstep
    · by_cases hstay : word i = word (finRotate m i)
      · exact Or.inl hstay
      · have he : (word i,word (finRotate m i)) ∈ E :=
          Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hstay⟩,rfl⟩
        have hr : (word (finRotate m i),word i) ∈ E := by
          simpa [hstep] using hfor (word (finRotate m i))
        exact False.elim ((hrev _ _ he) hr)
  · right
    intro i
    rcases hstep i with hstay | hstep | hstep
    · exact Or.inl hstay
    · by_cases hstay : word i = word (finRotate m i)
      · exact Or.inl hstay
      · have he : (word i,word (finRotate m i)) ∈ E :=
          Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hstay⟩,rfl⟩
        have hr : (word (finRotate m i),word i) ∈ E := by
          rw [hstep]
          exact hback (word i)
        exact False.elim ((hrev _ _ he) hr)
    · exact Or.inr hstep

/-- Cut a consistently forward word at its unique last-to-first step.
The resulting finite word is ordered, with the original indexing given by
rotation at the first vertex after the cut. -/
theorem cyclic_word_cut_forward {m n : ℕ}
    (word : Fin m → Fin n)
    (hstep : ∀ i, word i = word (finRotate m i) ∨
      word (finRotate m i) = finRotate n (word i))
    (cut : Fin m)
    (hunique : ∀ i, (word i).val + 1 = n → (word (finRotate m i)).val = 0 → i = cut) :
    let start := finRotate m cut
    let ordered := fun i : Fin m => word ((finRotate m)^[i.val] start)
    Monotone ordered ∧
      ordered ⟨0,Nat.zero_lt_of_lt cut.isLt⟩ = word start ∧
      ordered ⟨m-1,Nat.sub_lt (Nat.zero_lt_of_lt cut.isLt) (by decide)⟩ = word cut := by
  let start := finRotate m cut
  let ordered := fun i : Fin m => word ((finRotate m)^[i.val] start)
  have hm : 0 < m := Nat.zero_lt_of_lt cut.isLt
  have hmod (j : ℕ) : (((finRotate m)^[j] start).val) = (cut.val+1+j)%m := by
    rw [finRotate_iterate_val,show start.val = (cut.val+1)%m from finRotate_val cut]
    rw [Nat.mod_add_mod]
  have hcut : (finRotate m)^[m-1] start = cut := by
    apply Fin.ext
    rw [hmod,show cut.val+1+(m-1) = cut.val+m by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt cut.isLt]
  have hnotcut (j : ℕ) (hj : j+1 < m) : (finRotate m)^[j] start ≠ cut := by
    intro h
    have he := congrArg Fin.val h
    rw [hmod] at he
    by_cases hh : cut.val+1+j < m
    · rw [Nat.mod_eq_of_lt hh] at he
      omega
    · have hn' : cut.val+1+j-m < m := by omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt hn'] at he
      omega
  change Monotone ordered ∧ _ ∧ _
  refine ⟨?_,rfl,congrArg word hcut⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  let j := (finRotate (k+1))^[i.val] start
  have hnext : (finRotate (k+1))^[i.val+1] start = finRotate (k+1) j :=
    Function.iterate_succ_apply' _ _ _
  change word j ≤ word ((finRotate (k+1))^[i.val+1] start)
  rw [hnext]
  rcases hstep j with he | he
  · exact he.le
  · have hval := congrArg Fin.val he
    rw [finRotate_val] at hval
    by_cases hh : (word j).val+1 < n
    · change (word j).val ≤ (word (finRotate (k+1) j)).val
      rw [hval,Nat.mod_eq_of_lt hh]
      omega
    · have hfull : (word j).val+1 = n := by have := (word j).isLt; omega
      rw [hfull,Nat.mod_self] at hval
      exact False.elim (hnotcut i.val (by have := i.isLt; omega) (hunique j hfull hval))

/-- The number of positions strictly before the run labelled `j`. -/
def orderedWordPrefix {m n : ℕ} (word : Fin m → Fin n) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => (word i).val < j)).card

theorem orderedWordPrefix_mono {m n : ℕ} (word : Fin m → Fin n) :
    Monotone (orderedWordPrefix word) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hij⟩

theorem orderedWordPrefix_ends {m n : ℕ} (word : Fin m → Fin n) :
    orderedWordPrefix word 0 = 0 ∧ orderedWordPrefix word n = m := by
  simp [orderedWordPrefix]

theorem orderedWordPrefix_lt_iff {m n : ℕ} {word : Fin m → Fin n}
    (hword : Monotone word) (i : Fin m) (j : ℕ) :
    (word i).val < j ↔ i.val < orderedWordPrefix word j := by
  classical
  let positions := Finset.univ.filter (fun k : Fin m => (word k).val < j)
  change _ ↔ i.val < positions.card
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ positions := by
      intro k hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,lt_of_le_of_lt (hword (Finset.mem_Iic.mp hk)) hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hcard
    by_contra hn
    have hsub : positions ⊆ Finset.Iio i := by
      intro k hk
      apply Finset.mem_Iio.mpr
      by_contra hki
      exact hn (lt_of_le_of_lt (hword (le_of_not_gt hki)) (Finset.mem_filter.mp hk).2)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hc
    omega

/-- Each label of an ordered word occupies exactly the interval between
two consecutive prefix counts. -/
theorem orderedWord_at_run {m n : ℕ} {word : Fin m → Fin n}
    (hword : Monotone word) (i : Fin m) (j : Fin n) :
    word i = j ↔ orderedWordPrefix word j.val ≤ i.val ∧
      i.val < orderedWordPrefix word (j.val+1) := by
  have h₀ := orderedWordPrefix_lt_iff hword i j.val
  have h₁ := orderedWordPrefix_lt_iff hword i (j.val+1)
  constructor
  · intro he
    subst j
    exact ⟨Nat.le_of_not_gt (fun h => (lt_irrefl _ (h₀.mpr h))),
      h₁.mp (Nat.lt_succ_self _)⟩
  · intro h
    apply Fin.ext
    have hl : j.val ≤ (word i).val := Nat.le_of_not_gt (fun hp => (not_lt_of_ge h.1) (h₀.mp hp))
    have hu := h₁.mpr h.2
    omega

end
end DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
