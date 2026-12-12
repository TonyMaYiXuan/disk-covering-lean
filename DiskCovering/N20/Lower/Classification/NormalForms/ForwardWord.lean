module

public import DiskCovering.N20.Lower.Classification.NormalForms.MixedWord

@[expose] public section

/-! Orient and cut the actual mixed word.  Reversal is an explicit
permutation of the original inner labels, so the accompanying core and
face labels can be transported by that same permutation. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

def reversal (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n-1-i.val,by have := i.isLt; omega⟩
  invFun i := ⟨n-1-i.val,by have := i.isLt; omega⟩
  left_inv := by intro i; apply Fin.ext; dsimp; have := i.isLt; omega
  right_inv := by intro i; apply Fin.ext; dsimp; have := i.isLt; omega

@[simp] theorem reversal_apply_apply {n : ℕ} (i : Fin n) :
    reversal n (reversal n i)=i := (reversal n).left_inv i

theorem reversal_step {n : ℕ} (i : Fin n) :
    finRotate n (reversal n (finRotate n i))=reversal n i := by
  apply Fin.ext
  rw [finRotate_val]
  change ((n-1-(finRotate n i).val)+1)%n=n-1-i.val
  rw [finRotate_val]
  have hi := i.isLt
  by_cases hs : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hs]
    have hsub : n-1-(i.val+1)+1=n-1-i.val := by omega
    rw [hsub,Nat.mod_eq_of_lt (show n-1-i.val<n by omega)]
  · have hlast : i.val+1=n := by omega
    rw [hlast,Nat.mod_self,Nat.sub_zero]
    have hn : n-1+1=n := by omega
    rw [hn,Nat.mod_self]
    omega

theorem reversal_cycle {n : ℕ} (i : Fin n) :
    reversal n (finRotate n i)=(finRotate n).symm (reversal n i) := by
  apply (finRotate n).injective
  rw [reversal_step,Equiv.apply_symm_apply]

structure Data (m n : ℕ) where
  three : 3 ≤ n
  word : Fin m → Fin n
  step : ∀ i,word i=word (finRotate m i) ∨
    word (finRotate m i)=finRotate n (word i)
  unique : ∀ i j,word i ≠ word (finRotate m i) →
    word j ≠ word (finRotate m j) →
    s(word i,word (finRotate m i))=s(word j,word (finRotate m j)) → i=j
  cover : ∀ q : Fin n,∃ i,
    s(word i,word (finRotate m i))=s(q,finRotate n q)

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R}

/-- The only inner relabeling introduced here is the displayed identity
or reversal. There is no independent choice of a core representative. -/
theorem actual_exists (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (E : GuardedCycle D)
    (hRU : R ≤ radiusUpper) :
    ∃ reflected : Bool,∃ V : Data W.count E.k,∀ i,
      V.word i=if reflected then reversal E.k (W.innerIndex E hRU i)
        else W.innerIndex E hRU i := by
  classical
  rcases W.inner_orientation E hRU with hforward | hbackward
  · refine ⟨false,⟨E.k_lower,W.innerIndex E hRU,hforward,
      W.inner_unique E hRU,W.inner_cover E hRU⟩,?_⟩
    intro i
    rfl
  · let word := fun i => reversal E.k (W.innerIndex E hRU i)
    have hstep : ∀ i,word i=word (W.next i) ∨ word (W.next i)=E.next (word i) := by
      intro i
      rcases hbackward i with h | h
      · exact Or.inl (congrArg (reversal E.k) h)
      · right
        dsimp [word]
        rw [h]
        exact (reversal_step (W.innerIndex E hRU (W.next i))).symm
    have hunique : ∀ i j,word i ≠ word (W.next i) → word j ≠ word (W.next j) →
        s(word i,word (W.next i))=s(word j,word (W.next j)) → i=j := by
      intro i j hi hj he
      apply W.inner_unique E hRU i j
      · intro h; exact hi (congrArg (reversal E.k) h)
      · intro h; exact hj (congrArg (reversal E.k) h)
      · have h := congrArg (Sym2.map (reversal E.k)) he
        simpa only [Sym2.map_mk,word,reversal_apply_apply] using h
    have hcover : ∀ q : Fin E.k,∃ i,s(word i,word (W.next i))=s(q,E.next q) := by
      intro q
      obtain ⟨i,hi⟩ := W.inner_cover E hRU (reversal E.k (E.next q))
      have h := congrArg (Sym2.map (reversal E.k)) hi
      rw [Sym2.map_mk,Sym2.map_mk,reversal_apply_apply,
        show E.next (reversal E.k (E.next q))=reversal E.k q from reversal_step q,
        reversal_apply_apply] at h
      exact ⟨i,h.trans (by simp only [Sym2.eq_swap])⟩
    refine ⟨true,⟨E.k_lower,word,hstep,hunique,hcover⟩,?_⟩
    intro i
    rfl

namespace Data

variable {m n : ℕ} (V : Data m n)

def first : Fin n := ⟨0,by have := V.three; omega⟩
def last : Fin n := ⟨n-1,by have := V.three; omega⟩

theorem next_last : finRotate n V.last=V.first := by
  apply Fin.ext
  rw [finRotate_val]
  dsimp [last,first]
  have hn : n-1+1=n := by have := V.three; omega
  rw [hn,Nat.mod_self]

theorem first_ne_last : V.first ≠ V.last := by
  intro he
  have h := congrArg Fin.val he
  dsimp [first,last] at h
  have := V.three
  omega

theorem cut_exists : ∃ cut : Fin m,V.word cut=V.last ∧
    V.word (finRotate m cut)=V.first := by
  obtain ⟨i,hi⟩ := V.cover V.last
  rw [V.next_last] at hi
  rcases Sym2.eq_iff.mp hi with h | h
  · exact ⟨i,h⟩
  · rcases V.step i with hs | hs
    · exact False.elim (V.first_ne_last (h.1.symm.trans (hs.trans h.2)))
    · have hstep : V.last=finRotate n V.first := by
        rw [h.1,h.2] at hs
        exact hs
      have hval := congrArg Fin.val hstep
      rw [finRotate_val] at hval
      dsimp [first,last] at hval
      rw [Nat.mod_eq_of_lt (show 1<n by have := V.three; omega)] at hval
      have hn := V.three
      omega

def cut : Fin m := Classical.choose V.cut_exists

theorem cut_word : V.word V.cut=V.last ∧ V.word (finRotate m V.cut)=V.first :=
  Classical.choose_spec V.cut_exists

def start : Fin m := finRotate m V.cut

def index (i : Fin m) : Fin m := (finRotate m)^[i.val] V.start

def ordered (i : Fin m) : Fin n := V.word (V.index i)

theorem cut_unique (i : Fin m) (hi : (V.word i).val+1=n)
    (hn : (V.word (finRotate m i)).val=0) : i=V.cut := by
  have hlast : V.word i=V.last := by apply Fin.ext; dsimp [last]; omega
  have hfirst : V.word (finRotate m i)=V.first := Fin.ext hn
  apply V.unique i V.cut
  · rw [hlast,hfirst]; exact V.first_ne_last.symm
  · rw [V.cut_word.1,V.cut_word.2]; exact V.first_ne_last.symm
  · rw [hlast,hfirst,V.cut_word.1,V.cut_word.2]

theorem ordered_monotone : Monotone V.ordered :=
  (cyclic_word_cut_forward V.word V.step V.cut (V.cut_unique)).1

theorem ordered_endpoints :
    V.ordered ⟨0,by have := V.cut.isLt; omega⟩=V.first ∧
    V.ordered ⟨m-1,by have := V.cut.isLt; omega⟩=V.last := by
  have h := cyclic_word_cut_forward V.word V.step V.cut V.cut_unique
  exact ⟨h.2.1.trans V.cut_word.2,h.2.2.trans V.cut_word.1⟩

theorem index_val (i : Fin m) : (V.index i).val=(V.start.val+i.val)%m := by
  exact finRotate_iterate_val i.val V.start

theorem index_injective : Function.Injective V.index := by
  intro i j he
  apply Fin.ext
  have hm : 0<m := Nat.zero_lt_of_lt V.cut.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hs := V.start.isLt
  have h := congrArg Fin.val he
  rw [V.index_val,V.index_val] at h
  by_cases hsi : V.start.val+i.val<m <;> by_cases hsj : V.start.val+j.val<m
  · rw [Nat.mod_eq_of_lt hsi,Nat.mod_eq_of_lt hsj] at h; omega
  · rw [Nat.mod_eq_of_lt hsi,Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (show V.start.val+j.val-m<m by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (show V.start.val+i.val-m<m by omega),Nat.mod_eq_of_lt hsj] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (show V.start.val+i.val-m<m by omega),
      Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (show V.start.val+j.val-m<m by omega)] at h
    omega

def indexEquiv : Fin m ≃ Fin m :=
  Equiv.ofBijective V.index ⟨V.index_injective,Finite.injective_iff_surjective.mp V.index_injective⟩

theorem word_surjective : Function.Surjective V.word := by
  intro q
  obtain ⟨i,hi⟩ := V.cover q
  rcases Sym2.eq_iff.mp hi with h | h
  · exact ⟨i,h.1⟩
  · exact ⟨finRotate m i,h.2⟩

theorem ordered_surjective : Function.Surjective V.ordered :=
  V.word_surjective.comp V.indexEquiv.surjective

theorem index_next (i : Fin m) : V.index (finRotate m i)=finRotate m (V.index i) := by
  apply Fin.ext
  simp only [V.index_val,finRotate_val]
  rw [Nat.add_mod_mod,Nat.mod_add_mod]
  congr 1

/-- Original face at an ordered position. At position zero this is the
last-to-first inner guard; the remaining positions of each run are BBI. -/
theorem previous_ordered (i : Fin m) :
    V.index ((finRotate m).symm i)=(finRotate m).symm (V.index i) := by
  apply (finRotate m).injective
  rw [←V.index_next,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Data
end
end DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord
