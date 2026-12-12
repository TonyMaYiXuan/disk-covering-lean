module

public import DiskCovering.N29.Lower.B15.K11.CensusPacked
meta import DiskCovering.N29.Lower.B15.K11.CensusPacked

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus

def firstFace (i x : Site) : Face := {i,i+1,x}
def headPair (i : Fin 196) : Complex := {firstFace 0 (Fin.ofNat _ (i.val / 14)), firstFace 5 (Fin.ofNat _ i.val)}
def branchOK (i : Fin 196) : Bool := let s:=headPair i
  !decide (s⊆admissible) || packedSearch s (15-s.card)

theorem seed_exists {G : Complex} (ok : required G) : ∃ i : Fin 196,headPair i⊆G := by
  have side (s : Site) (h : s=0 ∨ s=5) : ∃ x : Site,firstFace s x∈G := by
    have outer : ({s,s+1}:Face)∈Catalog.boundary := by rcases h with rfl|rfl <;> native_decide
    have haveEdge:=ok.2.2.2.1 outer
    have num:=ok.2.2.2.2.1 _ haveEdge
    rw [quota,ite_eq_left outer] at num
    obtain ⟨f,hf⟩:=Finset.card_pos.mp (show 0<(G.filter (fun f=>({s,s+1}:Face)⊆f)).card by change 0<atEdge G _;omega)
    obtain ⟨inG,sub⟩:=Finset.mem_filter.mp hf
    have find : ∀ (f : Face),f∈admissible → ∀ s : Site, (s=0 ∨ s=5) →
        ({s,s+1}:Face)⊆f → ∃ x : Site,firstFace s x=f := by native_decide
    obtain ⟨x,eq⟩:=find f (ok.2.1 inG) s h sub
    exact ⟨x,eq.symm ▸ inG⟩
  obtain ⟨x,fx⟩:=side 0 (Or.inl rfl)
  obtain ⟨y,fy⟩:=side 5 (Or.inr rfl)
  have enc : ∀ x y : Site,∃ i : Fin 196,headPair i={firstFace 0 x,firstFace 5 y} := by native_decide
  obtain ⟨i,eq⟩:=enc x y
  refine ⟨i, ?_⟩
  rw [eq]
  exact Finset.insert_subset_iff.mpr ⟨fx, Finset.singleton_subset_iff.mpr fy⟩

theorem from_branches (paid : ∀ i,branchOK i=true) {g : Complex} (good : required g) : Matches g := by
  obtain ⟨i,sub⟩:=seed_exists good
  have possible := sub.trans good.2.1
  have h := paid i
  simp [branchOK,possible,← search_eq_packed] at h
  have small:=Finset.card_le_card sub
  apply search_sound good sub _ _ h
  have n:=good.1
  omega

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
