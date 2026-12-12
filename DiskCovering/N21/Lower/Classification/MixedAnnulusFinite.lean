module

public import DiskCovering.N21.Lower.Classification.MixedOuterRing
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-!
A nonempty closed word on a ring cannot omit an edge if it never repeats
an unoriented nonstationary edge.  Its common direction and coverage are
both conclusions.  Idle steps remain present for empty physical fans.
-/

namespace DiskCovering.N21.Lower.Classification.MixedAnnulusFinite

open Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles Function
open scoped BigOperators
noncomputable section

theorem rotate_all {n : ℕ} (hn : 0<n) (P : Fin n→Prop)
    (hstep : ∀ i,P i → P (finRotate n i)) (j : Fin n) (hj : P j) : ∀ i,P i := by
  have hseq (a : Fin n) (ha : P a) : ∀ k,P ((finRotate n)^[k] a) := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih => simpa only [iterate_succ_apply'] using hstep _ ih
  let z : Fin n := ⟨0,hn⟩
  have hz : (finRotate n)^[n-j.val] j=z := by
    apply Fin.ext
    rw [finRotate_iterate_val,Nat.add_sub_of_le j.isLt.le]
    simp [z]
  have hzero : P z := by simpa only [hz] using hseq j hj (n-j.val)
  intro i
  have hi : (finRotate n)^[i.val] z=i := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    simp [z,Nat.mod_eq_of_lt i.isLt]
  simpa only [hi] using hseq z hzero i.val

theorem ring_full_of_balanced_nonempty {n : ℕ} (hn : 3≤n)
    (E : Finset (Fin n×Fin n)) (hbal : Balanced E)
    (hrev : ∀ u v,(u,v)∈E → (v,u)∉E)
    (hsupport : ∀ u v,(u,v)∈E →
      ∃ k,(u=k ∧ v=finRotate n k) ∨ (v=k ∧ u=finRotate n k))
    (hne : E.Nonempty) :
    (∀ i,(i,finRotate n i)∈E) ∨ (∀ i,(finRotate n i,i)∈E) := by
  classical
  have forward_step (i : Fin n) (hi : (i,finRotate n i)∈E) :
      (finRotate n i,finRotate n (finRotate n i))∈E := by
    have hin : (incoming E (finRotate n i)).Nonempty :=
      ⟨(i,finRotate n i),Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    have hout : (outgoing E (finRotate n i)).Nonempty := by
      apply Finset.card_pos.mp
      rw [hbal]
      exact Finset.card_pos.mpr hin
    obtain ⟨⟨u,v⟩,huv⟩ := hout
    have he := (Finset.mem_filter.mp huv).1
    have hu : u=finRotate n i := (Finset.mem_filter.mp huv).2
    obtain ⟨k,hk|hk⟩ := hsupport u v he
    · have hk' : k=finRotate n i := hk.1.symm.trans hu
      simpa only [hu,hk.2,hk'] using he
    · have hk' : k=i := (finRotate n).injective (hk.2.symm.trans hu)
      have hback : (finRotate n i,i)∈E := by simpa only [hu,hk.1,hk'] using he
      exact (hrev _ _ hi hback).elim
  have backward_step (i : Fin n) (hi : (finRotate n i,i)∈E) :
      (finRotate n (finRotate n i),finRotate n i)∈E := by
    have hout : (outgoing E (finRotate n i)).Nonempty :=
      ⟨(finRotate n i,i),Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    have hin : (incoming E (finRotate n i)).Nonempty := by
      apply Finset.card_pos.mp
      rw [←hbal]
      exact Finset.card_pos.mpr hout
    obtain ⟨⟨u,v⟩,huv⟩ := hin
    have he := (Finset.mem_filter.mp huv).1
    have hv : v=finRotate n i := (Finset.mem_filter.mp huv).2
    obtain ⟨k,hk|hk⟩ := hsupport u v he
    · have hk' : k=i := (finRotate n).injective (hk.2.symm.trans hv)
      have hback : (i,finRotate n i)∈E := by simpa only [hv,hk.1,hk'] using he
      exact (hrev _ _ hi hback).elim
    · have hk' : k=finRotate n i := hk.1.symm.trans hv
      simpa only [hv,hk.2,hk'] using he
  obtain ⟨⟨u,v⟩,huv⟩ := hne
  obtain ⟨k,hk|hk⟩ := hsupport u v huv
  · left
    apply rotate_all (by omega) (fun i=>(i,finRotate n i)∈E) forward_step k
    simpa only [hk.1,hk.2] using huv
  · right
    apply rotate_all (by omega) (fun i=>(finRotate n i,i)∈E) backward_step k
    simpa only [hk.1,hk.2] using huv

theorem closed_word_ring_full {m n : ℕ} (hn : 3≤n)
    (word : Fin m→Fin n)
    (hstep : ∀ i,word i=word (finRotate m i) ∨
      word (finRotate m i)=finRotate n (word i) ∨
      word i=finRotate n (word (finRotate m i)))
    (hunique : ∀ i j,word i≠word (finRotate m i) →
      word j≠word (finRotate m j) →
      s(word i,word (finRotate m i))=s(word j,word (finRotate m j)) → i=j)
    (hmove : ∃ i,word i≠word (finRotate m i)) :
    (∀ k : Fin n,∃ i,s(word i,word (finRotate m i))=s(k,finRotate n k)) ∧
      ((∀ i,word i=word (finRotate m i) ∨
        word (finRotate m i)=finRotate n (word i)) ∨
       (∀ i,word i=word (finRotate m i) ∨
        word i=finRotate n (word (finRotate m i)))) := by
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
  have hE : E.Nonempty := by
    obtain ⟨i,hi⟩ := hmove
    exact ⟨edge i,Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
  have hfull := ring_full_of_balanced_nonempty hn E hbal hrev hsupp hE
  have hcover : ∀ k : Fin n,∃ i,
      s(word i,word (finRotate m i))=s(k,finRotate n k) := by
    intro k
    rcases hfull with hf | hb
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hf k)
      refine ⟨i,?_⟩
      exact congrArg (fun p : Fin n×Fin n=>s(p.1,p.2)) hi
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hb k)
      refine ⟨i,?_⟩
      have he := congrArg (fun p : Fin n×Fin n=>s(p.1,p.2)) hi
      simpa only [Sym2.eq_swap] using he
  refine ⟨hcover,?_⟩
  have hcoh := hfull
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

end
end DiskCovering.N21.Lower.Classification.MixedAnnulusFinite
