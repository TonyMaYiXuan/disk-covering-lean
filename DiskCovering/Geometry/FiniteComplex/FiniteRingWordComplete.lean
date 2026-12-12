module

public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-! A surjective closed word in a ring cannot omit a ring edge if its
nonstationary unoriented edges are never repeated.  This supplies the
coverage premise of the common ring-word orientation theorem. -/
namespace DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

open Function
open scoped Classical
noncomputable section

theorem rotate_predicate_complete {n : ℕ} (P : Fin n → Prop)
    (hstep : ∀ i,P i → P (finRotate n i)) (j : Fin n) (hj : P j) : ∀ i,P i := by
  have hseq : ∀ k,P ((finRotate n)^[k] j) := by
    intro k
    induction k with
    | zero => exact hj
    | succ k ih => simpa only [iterate_succ_apply'] using hstep _ ih
  intro i
  have he : (finRotate n)^[n-j.val+i.val] j=i := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    have hsum : j.val+(n-j.val+i.val)=n+i.val := by have := j.isLt; omega
    rw [hsum,Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt]
  simpa only [he] using hseq (n-j.val+i.val)

/-- Balance propagates either direction through every vertex of a ring;
no complete-edge-coverage premise is needed once one edge is present. -/
theorem coherent_nonempty_subcycle {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (b : Fin n → V) (hb : Injective b) (E : Finset (V×V))
    (hbal : Balanced E) (hrev : ∀ u v,(u,v)∈E → (v,u)∉E)
    (hsupport : ∀ u v,(u,v)∈E → ∃ i,
      (u=b i ∧ v=b (finRotate n i)) ∨ (v=b i ∧ u=b (finRotate n i)))
    (hne : E.Nonempty) :
    (∀ i,(b i,b (finRotate n i))∈E) ∨ (∀ i,(b (finRotate n i),b i)∈E) := by
  have hforward (i : Fin n) (hi : (b i,b (finRotate n i))∈E) :
      (b (finRotate n i),b (finRotate n (finRotate n i)))∈E := by
    have hin : (incoming E (b (finRotate n i))).Nonempty :=
      ⟨_,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    have hout : (outgoing E (b (finRotate n i))).Nonempty := by
      apply Finset.card_pos.mp
      rw [hbal]
      exact Finset.card_pos.mpr hin
    obtain ⟨⟨u,v⟩,huv⟩ := hout
    have he := (Finset.mem_filter.mp huv).1
    have hu : u=b (finRotate n i) := (Finset.mem_filter.mp huv).2
    obtain ⟨j,hj|hj⟩ := hsupport u v he
    · have hj' : j=finRotate n i := hb (hj.1.symm.trans hu)
      subst j
      simpa only [hu,hj.2] using he
    · have hji : j=i := (finRotate n).injective (hb (hj.2.symm.trans hu))
      subst j
      exact False.elim (hrev _ _ hi (by simpa only [hu,hj.1] using he))
  have hbackward (i : Fin n) (hi : (b (finRotate n i),b i)∈E) :
      (b (finRotate n (finRotate n i)),b (finRotate n i))∈E := by
    have hout : (outgoing E (b (finRotate n i))).Nonempty :=
      ⟨_,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    have hin : (incoming E (b (finRotate n i))).Nonempty := by
      apply Finset.card_pos.mp
      rw [← hbal]
      exact Finset.card_pos.mpr hout
    obtain ⟨⟨u,v⟩,huv⟩ := hin
    have he := (Finset.mem_filter.mp huv).1
    have hv : v=b (finRotate n i) := (Finset.mem_filter.mp huv).2
    obtain ⟨j,hj|hj⟩ := hsupport u v he
    · have hji : j=i := (finRotate n).injective (hb (hj.2.symm.trans hv))
      subst j
      exact False.elim (hrev _ _ hi (by simpa only [hv,hj.1] using he))
    · have hj' : j=finRotate n i := hb (hj.1.symm.trans hv)
      subst j
      simpa only [hv,hj.2] using he
  obtain ⟨⟨u,v⟩,he⟩ := hne
  obtain ⟨j,hj|hj⟩ := hsupport u v he
  · left
    exact rotate_predicate_complete (fun i => (b i,b (finRotate n i))∈E)
      hforward j (by simpa only [hj.1,hj.2] using he)
  · right
    exact rotate_predicate_complete (fun i => (b (finRotate n i),b i)∈E)
      hbackward j (by simpa only [hj.1,hj.2] using he)

def nonstationaryEdges {m n : ℕ} (word : Fin m → Fin n) : Finset (Fin n×Fin n) :=
  (Finset.univ.filter (fun i => word i≠word (finRotate m i))).image
    (fun i => (word i,word (finRotate m i)))

theorem nonstationaryEdges_balanced {m n : ℕ} (word : Fin m → Fin n)
    (hunique : ∀ i j,word i≠word (finRotate m i) → word j≠word (finRotate m j) →
      s(word i,word (finRotate m i))=s(word j,word (finRotate m j)) → i=j) :
    Balanced (nonstationaryEdges word) := by
  let J := Finset.univ.filter (fun i => word i≠word (finRotate m i))
  let edge := fun i => (word i,word (finRotate m i))
  have hinj : Set.InjOn edge J := by
    intro i hi j hj he
    exact hunique i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      (congrArg (fun p : Fin n×Fin n => s(p.1,p.2)) he)
  intro v
  let ins := J.filter (fun i => word (finRotate m i)=v)
  let outs := J.filter (fun i => word i=v)
  let insAll := Finset.univ.filter (fun i => word (finRotate m i)=v)
  let outsAll := Finset.univ.filter (fun i => word i=v)
  let idle := Finset.univ.filter (fun i => word i=word (finRotate m i))
  have hin : incoming (nonstationaryEdges word) v=ins.image edge := by
    simp [incoming,nonstationaryEdges,ins,J,edge,Finset.filter_image]
  have hout : outgoing (nonstationaryEdges word) v=outs.image edge := by
    simp [outgoing,nonstationaryEdges,outs,J,edge,Finset.filter_image]
  have hInjIns : Set.InjOn edge ins := by
    intro i hi j hj he
    exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he
  have hInjOuts : Set.InjOn edge outs := by
    intro i hi j hj he
    exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he
  have hiEq : ins=insAll\idle := by ext i; simp [ins,J,insAll,idle,and_comm]
  have hoEq : outs=outsAll\idle := by ext i; simp [outs,J,outsAll,idle,and_comm]
  have hsame : insAll∩idle=outsAll∩idle := by
    ext i
    simp only [Finset.mem_inter,insAll,outsAll,idle,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨h2.trans h1,h2⟩
    · rintro ⟨h1,h2⟩; exact ⟨h2.symm.trans h1,h2⟩
  have himage : insAll.image (finRotate m)=outsAll := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    · intro hi
      let j := (finRotate m).symm i
      have hj : finRotate m j=i := (finRotate m).apply_symm_apply i
      refine Finset.mem_image.mpr ⟨j,?_,hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj]; exact (Finset.mem_filter.mp hi).2⟩
  have hAll : insAll.card=outsAll.card := by
    rw [← himage,Finset.card_image_of_injective _ (finRotate m).injective]
  have hIn := Finset.card_sdiff_add_card_inter insAll idle
  have hOut := Finset.card_sdiff_add_card_inter outsAll idle
  rw [← hiEq,hsame] at hIn
  rw [← hoEq] at hOut
  rw [hout,hin,Finset.card_image_of_injOn hInjOuts,Finset.card_image_of_injOn hInjIns]
  omega

theorem cyclic_word_constant_of_stays {m : ℕ} {A : Type*} (word : Fin m → A)
    (hstay : ∀ i,word i=word (finRotate m i)) (i j : Fin m) : word i=word j := by
  have hseq : ∀ k,word ((finRotate m)^[k] i)=word i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',← hstay,ih]
  have he : (finRotate m)^[m-i.val+j.val] i=j := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    have hsum : i.val+(m-i.val+j.val)=m+j.val := by have := i.isLt; omega
    rw [hsum,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]
  have h := hseq (m-i.val+j.val)
  rw [he] at h
  exact h.symm

theorem cyclic_word_ring_cover {m n : ℕ} (hn : 3≤n)
    (word : Fin m → Fin n) (hsurj : Function.Surjective word)
    (hstep : ∀ i,word i=word (finRotate m i) ∨
      word (finRotate m i)=finRotate n (word i) ∨ word i=finRotate n (word (finRotate m i)))
    (hunique : ∀ i j,word i≠word (finRotate m i) → word j≠word (finRotate m j) →
      s(word i,word (finRotate m i))=s(word j,word (finRotate m j)) → i=j) :
    ∀ k : Fin n,∃ i,s(word i,word (finRotate m i))=s(k,finRotate n k) := by
  let E := nonstationaryEdges word
  have hrev : ∀ u v,(u,v)∈E → (v,u)∉E := by
    intro u v huv hvu
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp huv
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hvu
    have hp : s(word i,word (finRotate m i))=s(word j,word (finRotate m j)) := by
      have h1 := congrArg (fun p : Fin n×Fin n => s(p.1,p.2)) hei
      have h2 := congrArg (fun p : Fin n×Fin n => s(p.1,p.2)) hej
      exact h1.trans (by simpa only [Sym2.eq_swap] using h2.symm)
    have hij := hunique i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hp
    subst j
    have he : (u,v)=(v,u) := hei.symm.trans hej
    exact (Finset.mem_filter.mp hi).2
      ((congrArg Prod.fst hei).trans ((congrArg Prod.fst he).trans (congrArg Prod.snd hei).symm))
  have hsupp : ∀ u v,(u,v)∈E → ∃ i,
      (u=i ∧ v=finRotate n i) ∨ (v=i ∧ u=finRotate n i) := by
    intro u v he
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp he
    have h1 : word j=u := congrArg Prod.fst hej
    have h2 : word (finRotate m j)=v := congrArg Prod.snd hej
    rcases hstep j with h|h|h
    · exact False.elim ((Finset.mem_filter.mp hj).2 h)
    · exact ⟨word j,Or.inl ⟨h1.symm,by rw [← h2,h]⟩⟩
    · exact ⟨word (finRotate m j),Or.inr ⟨h2.symm,by rw [← h1,h]⟩⟩
  have hne : E.Nonempty := by
    by_contra hnot
    have hstay (i : Fin m) : word i=word (finRotate m i) := by
      by_contra hi
      exact hnot ⟨_,Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
    obtain ⟨i,hi⟩ := hsurj ⟨0,by omega⟩
    obtain ⟨j,hj⟩ := hsurj ⟨1,by omega⟩
    have h := congrArg Fin.val (cyclic_word_constant_of_stays word hstay i j)
    rw [hi,hj] at h
    exact Nat.zero_ne_one h
  have hfull := coherent_nonempty_subcycle (fun i : Fin n => i) Function.injective_id
    E (nonstationaryEdges_balanced word hunique) hrev hsupp hne
  intro k
  have hk : (k,finRotate n k)∈E ∨ (finRotate n k,k)∈E :=
    hfull.elim (fun h => Or.inl (h k)) (fun h => Or.inr (h k))
  rcases hk with hk|hk
  · obtain ⟨i,_hi,he⟩ := Finset.mem_image.mp hk
    exact ⟨i,congrArg (fun p : Fin n×Fin n => s(p.1,p.2)) he⟩
  · obtain ⟨i,_hi,he⟩ := Finset.mem_image.mp hk
    exact ⟨i,by simpa only [Sym2.eq_swap] using
      (congrArg (fun p : Fin n×Fin n => s(p.1,p.2)) he)⟩

theorem cyclic_word_ring_orientation_surjective {m n : ℕ} (hn : 3≤n)
    (word : Fin m → Fin n) (hsurj : Function.Surjective word)
    (hstep : ∀ i,word i=word (finRotate m i) ∨
      word (finRotate m i)=finRotate n (word i) ∨ word i=finRotate n (word (finRotate m i)))
    (hunique : ∀ i j,word i≠word (finRotate m i) → word j≠word (finRotate m j) →
      s(word i,word (finRotate m i))=s(word j,word (finRotate m j)) → i=j) :
    (∀ i,word i=word (finRotate m i) ∨ word (finRotate m i)=finRotate n (word i)) ∨
    (∀ i,word i=word (finRotate m i) ∨ word i=finRotate n (word (finRotate m i))) :=
  cyclic_word_ring_orientation hn word hstep hunique
    (cyclic_word_ring_cover hn word hsurj hstep hunique)

end
end DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
