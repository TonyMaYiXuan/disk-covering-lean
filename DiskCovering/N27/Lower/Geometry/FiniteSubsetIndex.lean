module

public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

/-! Computable ranks in an ordered finite subset.  A proof of membership
only supplies the bound; the rank itself is the literal number of smaller
selected labels.  The inverse identities bind it to the sorted embedding.
-/
namespace DiskCovering.FiniteDirectedCycles

def subsetOrder {b : ℕ} (S : Finset (Fin b)) : Fin S.card ↪o Fin b :=
  S.orderEmbOfFin rfl

theorem subsetOrder_mem {b : ℕ} (S : Finset (Fin b)) (i : Fin S.card) : subsetOrder S i∈S :=
  S.orderEmbOfFin_mem rfl i

theorem subsetOrder_image {b : ℕ} (S : Finset (Fin b)) :
    Finset.univ.image (subsetOrder S)=S := by
  rw [subsetOrder,Finset.image_orderEmbOfFin_univ]

def subsetRank {b : ℕ} (S : Finset (Fin b)) (a : Fin b) (ha : a∈S) : Fin S.card :=
  ⟨(S.filter (fun i => i.val<a.val)).card,by
    have hsub : S.filter (fun i => i.val<a.val)⊆S.erase a := by
      intro i hi
      have hh := Finset.mem_filter.mp hi
      exact Finset.mem_erase.mpr ⟨fun h => by subst i; exact lt_irrefl _ hh.2,hh.1⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha] at h
    have hp : 0<S.card := Finset.card_pos.mpr ⟨a,ha⟩
    change (S.filter (fun i => i.val<a.val)).card<S.card
    omega⟩

theorem subsetRank_order {b : ℕ} (S : Finset (Fin b)) (i : Fin S.card) :
    subsetRank S (subsetOrder S i) (subsetOrder_mem S i)=i := by
  apply Fin.ext
  exact before_orderEmb S rfl i

theorem subsetOrder_rank {b : ℕ} (S : Finset (Fin b)) (a : Fin b) (ha : a∈S) :
    subsetOrder S (subsetRank S a ha)=a := by
  have hm := ha
  rw [← subsetOrder_image S] at hm
  obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp hm
  rw [subsetRank_order]

end DiskCovering.FiniteDirectedCycles
