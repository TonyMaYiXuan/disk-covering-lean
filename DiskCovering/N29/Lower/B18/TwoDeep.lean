module

public import DiskCovering.N29.Lower.B18.Ears
meta import DiskCovering.N29.Lower.B18.Ears

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open K9.Classification.Eighteen.Chord (Lifts NineGeometry NineLabels original_nine slot)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open scoped BigOperators Classical
noncomputable section

def indices {n : ℕ} (v : Fin 9→Fin n) (f : Finset (Fin n)) :=
  Finset.univ.filter (fun i => v i∈f)

def pairRun (s : Finset (Fin 9)) (i : Fin 9) (k : ℕ) := i∈s ∧ slot i k∈s
def earRun (s : Finset (Fin 9)) (i : Fin 9) := i∈s ∧ slot i 1∈s ∧ slot i 2∈s
instance (s : Finset (Fin 9)) (i : Fin 9) (k : ℕ) : Decidable (pairRun s i k) := by unfold pairRun; infer_instance
instance (s : Finset (Fin 9)) (i : Fin 9) : Decidable (earRun s i) := by unfold earRun; infer_instance

/-- All 512 possible subsets of the actual nine cyclic indices. There
are no guessed faces, candidate graph list, or two-deep degree premise. -/
private theorem local_identity : ∀ s : Finset (Fin 9),2≤s.card → s.card≤3 →
    (∀ i∈s,∀ j∈s,i≠j → j=slot i 1 ∨ i=slot j 1 ∨ j=slot i 2 ∨ i=slot j 2) →
    1+2*(Finset.univ.filter (earRun s)).card =
      (Finset.univ.filter (fun i => pairRun s i 1)).card +
      (Finset.univ.filter (fun i => pairRun s i 2)).card := by native_decide

private theorem flip {α : Type*} [DecidableEq α] (T : Finset α) (p : Fin 9→α→Prop)
    [∀ i f,Decidable (p i f)] :
    (∑ f∈T,(Finset.univ.filter (fun i => p i f)).card) =
      ∑ i,(T.filter (fun f => p i f)).card := by
  calc
    _ = ∑ f∈T,∑ i,if p i f then 1 else 0 := by simp
    _ = ∑ i,∑ f∈T,if p i f then 1 else 0 := Finset.sum_comm
    _ = _ := by simp

private theorem image_indices {n : ℕ} {S : Finset (Fin n)} {v : Fin 9→Fin n}
    (hS : Finset.univ.image v=S) (f : Finset (Fin n)) :
    (indices v f).image v=f∩S := by
  ext k
  simp only [Finset.mem_image,indices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,hS ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  · rintro ⟨hk,hs⟩
    rw [← hS] at hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨i,hk,rfl⟩

theorem nine_faces_with_two_shells {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card≤18)
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : NineGeometry d v a) :
    ((onBlock D.labels.1 Q).filter (fun f => 2≤(indices v f).card)).card≤9 := by
  let F := onBlock D.labels.1 Q
  let B := F.filter (fun f => 2≤(indices v f).card)
  let t (i : Fin 9) (f : Finset (Fin n)) := earRun (indices v f) i
  let e (k : ℕ) (i : Fin 9) (f : Finset (Fin n)) := pairRun (indices v f) i k
  have ne : ∀ i : Fin 9, i≠slot i 1 ∧ i≠slot i 2 := by native_decide
  have «local» (f) (hf : f∈B) : 1+2*(Finset.univ.filter (fun i => t i f)).card =
      (Finset.univ.filter (fun i => e 1 i f)).card+(Finset.univ.filter (fun i => e 2 i f)).card := by
    obtain ⟨hf,h2⟩ := Finset.mem_filter.mp hf
    obtain ⟨hmem,hQ⟩ := Finset.mem_filter.mp hf
    have h3 := (D.incidences.faces f hmem).1
    have hle : (indices v f).card≤3 := by
      rw [← Finset.card_image_of_injective _ P.1,image_indices P.2.1]
      exact (Finset.card_le_card Finset.inter_subset_left).trans h3.le
    apply local_identity (indices v f) h2 hle
    intro i hi j hj hij
    apply shell_edge_span D L W hu hb P H
    exact adjacent_of_face hmem (P.1.ne hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have mid : B.card + 2*(∑ i,(B.filter (fun f => t i f)).card) =
      (∑ i,(B.filter (fun f => e 1 i f)).card) + ∑ i,(B.filter (fun f => e 2 i f)).card := by
    rw [← flip B t,← flip B (e 1),← flip B (e 2)]
    have h := Finset.sum_congr rfl «local»
    simpa only [t,e,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      Nat.mul_one, Nat.cast_id] using h
  have outer (i : Fin 9) : (B.filter (fun f => e 1 i f)).card ≤ 1 := by
    apply (Finset.card_le_card _).trans (perimeter_at_most_one D A P i)
    intro f hf
    obtain ⟨hf,hi,hj⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
  have chord (i : Fin 9) : (B.filter (fun f => e 2 i f)).card≤2*(B.filter (fun f => t i f)).card := by
    let C := B.filter (fun f => e 2 i f)
    by_cases hn : C.Nonempty
    · obtain ⟨f,hf⟩ := hn
      obtain ⟨hf,h₁,h₂⟩ := Finset.mem_filter.mp hf
      have he := adjacent_of_face (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
        (P.1.ne (ne i).2) (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      have hface := true_ear D P he
      have ear : t i (twoStepFace v i) := by simp [t,earRun,indices,twoStepFace]
      have ht : (B.filter (fun f => t i f)).Nonempty := by
        refine ⟨twoStepFace v i,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hface,?_⟩,ear⟩⟩
        exact Finset.one_lt_card.mpr ⟨i,ear.1,slot i 1,ear.2.1,(ne i).1⟩
      have hh := Finset.card_pos.mpr ht
      have bound : C.card≤2 := by
        apply (Finset.card_le_card _).trans (pair_at_most_two D (P.1.ne (ne i).2))
        intro g hg
        obtain ⟨hg,ha,hb'⟩ := Finset.mem_filter.mp hg
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1,
          (Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb').2⟩
      change C.card≤_; omega
    · change C.card≤_; rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => outer i)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => chord i)
  rw [← Finset.mul_sum] at h₂
  norm_num at h₁
  change B.card≤9; omega

/-- On the actual two-deep block the DD edge must exist, and its two
DDS faces are both original (with distinct third shell labels). -/
theorem two_deep_edge {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (ha : n<(positiveOwners d).card+Q.card+4) (hb : (positiveOwners d).card≤18) (hQ : Q.card=11)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=9) :
    let S := shell Q (positiveOwners d) D.labels.1
    let F := onBlock D.labels.1 Q
    ∃ x y : Fin n,x≠y ∧ Q \ S={x,y} ∧ y∈neighbors D.labels.1 x ∧
      (F.filter (fun f => x∈f ∧ y∈f)).card=2 ∧
      ∃ i∈S,∃ j∈S,i≠j ∧ ({x,y,i}:Finset (Fin n))∈F ∧ ({x,y,j}:Finset (Fin n))∈F := by
  let S := shell Q (positiveOwners d) D.labels.1
  let F := onBlock D.labels.1 Q
  obtain ⟨v,o,a,P,H⟩ := original_nine A hu ha hs
  obtain ⟨patch⟩ := A.patch ha
  have hp9 : patch.size=9 := patch.size_eq.trans hs
  have hfaces : F.card=11 := by have h := patch.face_count; change F.card+patch.size+2=2*Q.card at h; omega
  have subS : S⊆Q := Finset.filter_subset _ _
  obtain ⟨x,y,hxy,deep⟩ := Finset.card_eq_two.mp (show (Q \ S).card=2 by
    have h := Finset.card_sdiff_add_card_eq_card subS
    change S.card=9 at hs; omega)
  let B := F.filter (fun f => 2≤(indices v f).card)
  let T := F \ B
  let G := F.filter (fun f => x∈f ∧ y∈f)
  have bsize : B.card≤9 := nine_faces_with_two_shells D A L W hu hb P H
  have partition := Finset.card_sdiff_add_card_eq_card (show B⊆F from Finset.filter_subset _ _)
  change T.card+B.card=F.card at partition
  have hTG : T⊆G := by
    intro f hf
    obtain ⟨hf,hnot⟩ := Finset.mem_sdiff.mp hf
    have hsize : (indices v f).card<2 := by
      by_contra! h; exact hnot (Finset.mem_filter.mpr ⟨hf,h⟩)
    have cardI : (indices v f).card=(f∩S).card := by
      rw [← Finset.card_image_of_injective _ P.1,image_indices P.2.1]
    have h3 := (D.incidences.faces _ (Finset.mem_filter.mp hf).1).1
    have lo := Finset.card_sdiff_add_card_inter f S
    have contain : f \ S=Q \ S := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨hi,hS⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).2 hi,hS⟩
      · rw [deep]; simp only [Finset.card_pair hxy]; omega
    have dx : x∈f \ S := by rw [contain,deep]; simp
    have dy : y∈f \ S := by rw [contain,deep]; simp
    exact Finset.mem_filter.mpr ⟨hf,(Finset.mem_sdiff.mp dx).1,(Finset.mem_sdiff.mp dy).1⟩
  have gsize : G.card≤2 := by
    apply (Finset.card_le_card _).trans (pair_at_most_two D hxy)
    intro f hf
    obtain ⟨hf,hm⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,hm⟩
  have hle := Finset.card_le_card hTG
  have g2 : G.card=2 := by omega
  obtain ⟨f,g,hfg,hG⟩ := Finset.card_eq_two.mp g2
  have third (f) (hf : f∈G) : ∃ i∈S,f={x,y,i} := by
    obtain ⟨hf,hx,hy⟩ := Finset.mem_filter.mp hf
    have h3 := (D.incidences.faces _ (Finset.mem_filter.mp hf).1).1
    have hsub : ({x,y}:Finset (Fin n))⊆f :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (f \ {x,y}).card=1 by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hxy] at h; omega)
    have him : i∈f \ {x,y} := by rw [hi]; simp
    obtain ⟨hif,hine⟩ := Finset.mem_sdiff.mp him
    have hiS : i∈S := by
      by_contra bad
      have hd : i∈Q \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).2 hif,bad⟩
      exact hine (deep ▸ hd)
    refine ⟨i,hiS,?_⟩
    ext k
    constructor
    · intro hk
      by_cases hxy' : k∈({x,y}:Finset (Fin n))
      · simpa [Finset.mem_insert,Finset.mem_singleton] using
          (show k=x ∨ k=y ∨ k=i from (Finset.mem_insert.mp hxy').elim Or.inl
            (fun h => Or.inr (Or.inl (Finset.mem_singleton.mp h))))
      · have hki : k∈f \ {x,y} := Finset.mem_sdiff.mpr ⟨hk,hxy'⟩
        have h : k=i := Finset.mem_singleton.mp (hi ▸ hki)
        simp [h]
    · intro hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl <;> assumption
  have fm : f∈G := by rw [hG]; simp
  have gm : g∈G := by rw [hG]; simp
  obtain ⟨i,hi,hf⟩ := third f fm
  obtain ⟨j,hj,hg⟩ := third g gm
  have hmem := Finset.mem_filter.mp fm
  have gmem := Finset.mem_filter.mp gm
  refine ⟨x,y,hxy,deep,adjacent_of_face (Finset.mem_filter.mp hmem.1).1 hxy hmem.2.1 hmem.2.2,
    g2,i,hi,j,hj,?_,hf ▸ hmem.1,hg ▸ gmem.1⟩
  rintro rfl; exact hfg (hf.trans hg.symm)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
