module

public import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete

@[expose] public section

/-! A complete one-pass ring word admits a linear monotone or antitone
cut.  Both directions retain the closing transition. -/
namespace DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

open Function
open scoped Classical
noncomputable section

theorem cyclic_word_forward_ordered_cut {m n : ℕ} (hn : 3≤n)
    (word : Fin m → Fin n) (hsurj : Function.Surjective word)
    (hstep : ∀ i,word i=word (finRotate m i) ∨ word (finRotate m i)=finRotate n (word i))
    (hunique : ∀ i j,word i≠word (finRotate m i) → word j≠word (finRotate m j) →
      s(word i,word (finRotate m i))=s(word j,word (finRotate m j)) → i=j) :
    ∃ start : Fin m,Monotone (fun i : Fin m => word ((finRotate m)^[i.val] start)) := by
  let last : Fin n := ⟨n-1,by omega⟩
  let zero : Fin n := ⟨0,by omega⟩
  have hlast : finRotate n last=zero := by
    apply Fin.ext
    rw [finRotate_val]
    dsimp [last,zero]
    rw [show n-1+1=n by omega,Nat.mod_self]
  have hne : last≠zero := by intro h; have hv := congrArg Fin.val h; dsimp [last,zero] at hv; omega
  have hcover := cyclic_word_ring_cover hn word hsurj
    (fun i => (hstep i).elim Or.inl (fun h => Or.inr (Or.inl h))) hunique
  obtain ⟨cut,hcut⟩ := hcover last
  rw [hlast] at hcut
  have hlabels : word cut=last ∧ word (finRotate m cut)=zero := by
    rcases Sym2.eq_iff.mp hcut with h|h
    · exact h
    · rcases hstep cut with hs|hs
      · exact False.elim (hne (h.2.symm.trans (hs.symm.trans h.1)))
      · have hv := congrArg Fin.val hs
        rw [h.1,h.2,finRotate_val] at hv
        dsimp [last,zero] at hv
        rw [Nat.mod_eq_of_lt (show 0+1<n by omega)] at hv
        omega
  have huniq : ∀ i,(word i).val+1=n → (word (finRotate m i)).val=0 → i=cut := by
    intro i hi hnxt
    have hi' : word i=last := Fin.ext (by dsimp [last]; omega)
    have hnxt' : word (finRotate m i)=zero := Fin.ext hnxt
    apply hunique i cut
    · rw [hi',hnxt']; exact hne
    · rw [hlabels.1,hlabels.2]; exact hne
    · rw [hi',hnxt',hlabels.1,hlabels.2]
  exact ⟨finRotate m cut,(cyclic_word_cut_forward word hstep cut huniq).1⟩

def reflectIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨n-1-i.val,by have := i.isLt; omega⟩

theorem reflectIndex_involutive {n : ℕ} : Function.Involutive (@reflectIndex n) := by
  intro i
  apply Fin.ext
  dsimp [reflectIndex]
  have := i.isLt
  omega

theorem reflectIndex_injective {n : ℕ} : Function.Injective (@reflectIndex n) :=
  reflectIndex_involutive.injective

theorem reflectIndex_rotate {n : ℕ} (i : Fin n) :
    finRotate n (reflectIndex (finRotate n i))=reflectIndex i := by
  apply Fin.ext
  rw [finRotate_val]
  change (n-1-(finRotate n i).val+1)%n=n-1-i.val
  rw [finRotate_val]
  by_cases hi : i.val+1<n
  · rw [Nat.mod_eq_of_lt hi]
    have he : n-1-(i.val+1)+1=n-1-i.val := by omega
    rw [he,Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  · have he : i.val+1=n := by have := i.isLt; omega
    rw [he,Nat.mod_self]
    have hh : n-1-0+1=n := by have := i.isLt; omega
    rw [hh,Nat.mod_self]
    omega

theorem cyclic_word_ordered_cut {m n : ℕ} (hn : 3≤n)
    (word : Fin m → Fin n) (hsurj : Function.Surjective word)
    (hstep : ∀ i,word i=word (finRotate m i) ∨
      word (finRotate m i)=finRotate n (word i) ∨ word i=finRotate n (word (finRotate m i)))
    (hunique : ∀ i j,word i≠word (finRotate m i) → word j≠word (finRotate m j) →
      s(word i,word (finRotate m i))=s(word j,word (finRotate m j)) → i=j) :
    ∃ start : Fin m,
      Monotone (fun i : Fin m => word ((finRotate m)^[i.val] start)) ∨
      Antitone (fun i : Fin m => word ((finRotate m)^[i.val] start)) := by
  rcases cyclic_word_ring_orientation_surjective hn word hsurj hstep hunique with hfor|hback
  · obtain ⟨start,hs⟩ := cyclic_word_forward_ordered_cut hn word hsurj hfor hunique
    exact ⟨start,Or.inl hs⟩
  · let reverse := fun i => reflectIndex (word i)
    have hsur : Function.Surjective reverse := by
      intro q
      obtain ⟨i,hi⟩ := hsurj (reflectIndex q)
      refine ⟨i,?_⟩
      dsimp [reverse]
      rw [hi,reflectIndex_involutive]
    have hsteps (i : Fin m) : reverse i=reverse (finRotate m i) ∨
        reverse (finRotate m i)=finRotate n (reverse i) := by
      rcases hback i with hi|hi
      · exact Or.inl (congrArg reflectIndex hi)
      · right
        dsimp [reverse]
        rw [hi]
        exact (reflectIndex_rotate _).symm
    have hunique' : ∀ i j,reverse i≠reverse (finRotate m i) →
        reverse j≠reverse (finRotate m j) →
        s(reverse i,reverse (finRotate m i))=s(reverse j,reverse (finRotate m j)) → i=j := by
      intro i j hi hj he
      apply hunique i j
      · exact fun h => hi (congrArg reflectIndex h)
      · exact fun h => hj (congrArg reflectIndex h)
      · rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
        · exact Sym2.eq_iff.mpr (Or.inl
            ⟨reflectIndex_injective h₀,reflectIndex_injective h₁⟩)
        · exact Sym2.eq_iff.mpr (Or.inr
            ⟨reflectIndex_injective h₀,reflectIndex_injective h₁⟩)
    obtain ⟨start,hs⟩ := cyclic_word_forward_ordered_cut hn reverse hsur hsteps hunique'
    refine ⟨start,Or.inr ?_⟩
    intro i j hij
    have h := hs hij
    change n-1-(word ((finRotate m)^[i.val] start)).val≤
      n-1-(word ((finRotate m)^[j.val] start)).val at h
    change (word ((finRotate m)^[j.val] start)).val≤
      (word ((finRotate m)^[i.val] start)).val
    have hi := (word ((finRotate m)^[i.val] start)).isLt
    have hj := (word ((finRotate m)^[j.val] start)).isLt
    omega

end
end DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
