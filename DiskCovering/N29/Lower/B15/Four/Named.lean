module

public import DiskCovering.N29.Lower.B15.Four.Recipe
public import DiskCovering.N29.Lower.B15.Four.Placement

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (hit)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section

def Recipe.faces (R : Recipe): FaceSet 14:=R.fill shellId deepId

private theorem under_union {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (t : α→Finset β) (v : β→γ) :
    (s.biUnion t).image v=s.biUnion (fun i=>(t i).image v) := by
  ext u
  constructor
  · intro h;obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp h;obtain ⟨i,im,hi⟩:=Finset.mem_biUnion.mp am
    exact Finset.mem_biUnion.mpr ⟨i,im,Finset.mem_image_of_mem _ hi⟩
  · intro h;obtain ⟨i,im,hit⟩:=Finset.mem_biUnion.mp h;obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp hit
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨i,im,am⟩)

theorem Recipe.map (R : Recipe) {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Fin 10→α) (d : Fin 4→α) (b : α→β) :
    (R.fill s d).image (fun f=>f.image b)=R.fill (b ∘ s) (b ∘ d) := by
  simp [Recipe.fill,Finset.image_union,under_union,Finset.image_image,Function.comp_def]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin 10→Fin n}

structure Named (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin 10→Fin n) where
  plan : Recipe
  start : Fin 10
  label : Fin 14 ↪ Fin n
  valid : plan.Valid
  shell : ∀ i,label (shellId i)=v (start+i)
  rim : ∀ j,v j∈shellSet D Q
  deep : ∀ j,label (deepId j)∈deepSet D Q
  sites : Finset.univ.image label=Q
  cells : plan.faces.image (fun f=>f.image label)=central D Q

theorem numbered {R : Recipe} {s : Fin 10} {w : Fin 4 ↪ Fin n}
    (q14 : Q.card=14) (L : NineLabels (shellSet D Q) (positiveOwners d) D.labels.1 v o)
    (ok : R.Valid) (whereD : Finset.univ.image w=deepSet D Q) (same : R.Shifted v w s=central D Q) :
    Nonempty (Named D Q v) := by
  let site (i : Fin 14):Fin n:=if h : i.val<10 then v (s+⟨i.val,h⟩) else w ⟨i.val-10,by omega⟩
  have lo (i) : site (shellId i)=v (s+i):=by simp [site,shellId,i.isLt]
  have hi (i) : site (deepId i)=w i:=by simp [site,deepId]
  have sS (i : Fin 10) : v i∈shellSet D Q:=L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)
  have deep (i : Fin 4) : w i∈deepSet D Q:=whereD ▸ Finset.mem_image_of_mem w (Finset.mem_univ _)
  have neq (i j) : v i≠w j:=fun h=>(Finset.mem_sdiff.mp (deep j)).2 (h ▸ sS i)
  have covers (i : Fin 14) : (∃ j,i=shellId j) ∨ ∃ j,i=deepId j := by
    by_cases h : i.val<10
    · exact Or.inl ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    · exact Or.inr ⟨⟨i.val-10,by omega⟩,Fin.ext (by dsimp [deepId];omega)⟩
  have inject : Function.Injective site:=by
    intro x y e
    rcases covers x with ⟨i,rfl⟩|⟨i,rfl⟩ <;>rcases covers y with ⟨j,rfl⟩|⟨j,rfl⟩
    · simp only [lo] at e;exact congrArg shellId (add_left_cancel (L.1 e))
    · exact (neq _ _ (by simpa only [lo,hi] using e)).elim
    · exact (neq _ _ (by simpa only [lo,hi] using e.symm)).elim
    · simp only [hi] at e;exact congrArg deepId (w.injective e)
  let b : Fin 14 ↪ Fin n:=⟨site,inject⟩
  have inQ : Finset.univ.image b⊆Q := by
    intro x m;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m
    rcases covers i with ⟨j,rfl⟩|⟨j,rfl⟩
    · change site (shellId j)∈Q
      rw [lo]
      exact (Finset.mem_filter.mp (sS _)).1
    · change site (deepId j)∈Q
      rw [hi]
      exact (Finset.mem_sdiff.mp (deep _)).1
  have all:=Finset.eq_of_subset_of_card_le inQ (by
    change Q.card≤(Finset.univ.image site).card
    rw [q14,Finset.card_image_of_injective _ inject]
    simp)
  have names := R.map shellId deepId b
  have shell : b ∘ shellId=fun i=>v (s+i):=funext lo
  have dd : b ∘ deepId=w:=funext hi
  have namedDeep (i : Fin 4) : b (deepId i)∈deepSet D Q := by
    change site (deepId i)∈deepSet D Q
    rw [hi]
    exact deep i
  exact ⟨⟨R,s,b,ok,lo,sS,namedDeep,all,(by rw [Recipe.faces,names,shell,dd];exact same)⟩⟩

theorem named_original {m : ℕ} {v o : Fin m→Fin n} (q14 : Q.card=14)
    (L : NineLabels (shellSet D Q) (positiveOwners d) D.labels.1 v o) (original : OriginalRecipe D Q v) (sz : m=10) :
    Nonempty (Named D Q (fun i : Fin 10=>v (finCongr sz.symm i))) := by
  subst m
  obtain ⟨R,s,w,ok,whereD,cells⟩:=original rfl
  exact numbered q14 L ok whereD cells

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
