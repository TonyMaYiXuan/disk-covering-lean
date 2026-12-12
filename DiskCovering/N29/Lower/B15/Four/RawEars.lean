module

public import DiskCovering.N29.Lower.B15.Four.RecipeCoverage
meta import DiskCovering.N29.Lower.B15.Four.RecipeCoverage

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (key)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour

def tipFace (i : Fin 10) : Finset (Fin 14):={shellId i,shellId (i+1),shellId (i+2)}
theorem tip_injective : Function.Injective tipFace:=by
  exact (by native_decide : ∀ i j : Fin 10,tipFace i=tipFace j → i=j)

theorem source_ears (R : Recipe) (v : R.Valid) : R.ears.card≤(shellRows R.faces).card:=by
  let src:=fun t=>tipFace (R.sh t)
  have mono (x y : ℕ) (xy : x<y) : attachIndex R.ears x<attachIndex R.ears y:=by
    have below : R.ears.filter (fun i=>i<x)⊆R.ears.filter (fun i=>i<y):=by
      intro t ht;obtain ⟨m,h⟩:=Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨m,h.trans xy⟩
    have c:=Finset.card_le_card below
    dsimp only [attachIndex];omega
  have small (t : ℕ) (tm : t∈R.ears) : attachIndex R.ears t<10:=by
    have m:=v.2.2.2 t tm
    have count:=v.2.2.1
    have b:=Finset.card_le_card (Finset.filter_subset (fun j=>j<t) R.ears)
    dsimp only [attachIndex];omega
  have inject : Set.InjOn src R.ears:=by
    intro x xm y ym eq
    have key:=congrArg Fin.val (tip_injective eq)
    change (attachIndex R.ears x)%10=(attachIndex R.ears y)%10 at key
    rw [Nat.mod_eq_of_lt (small x xm),Nat.mod_eq_of_lt (small y ym)] at key
    exact (StrictMono.injective (show StrictMono (attachIndex R.ears) from fun _ _ h=>mono _ _ h)) key
  have sub : R.ears.image src⊆shellRows R.faces:=by
    intro f fm;obtain ⟨t,tm,rfl⟩:=Finset.mem_image.mp fm
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ tm)))
    · have key (j : Fin 10) : shellId j∈Finset.univ.image shellId:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simpa only [src,tipFace,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
        And.intro (key (R.sh t)) (And.intro (key (R.sh t+1)) (key (R.sh t+2)))
  have h:=Finset.card_le_card sub
  rwa [Finset.card_image_of_injOn inject] at h

theorem retained (R : Recipe) (v : R.Valid) (need : Required R.faces) : 8≤R.width ∧ R.width≤10 := by
  have e:=source_ears R v
  have two:=need.2.2
  have sum:=v.2.2.1
  exact ⟨by omega,v.2.1⟩

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
