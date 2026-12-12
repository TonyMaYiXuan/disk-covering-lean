module

public import DiskCovering.N29.Lower.Residual.DeepFans
public import DiskCovering.N29.Lower.Residual.SpokeCuts
meta import DiskCovering.N29.Lower.Residual.DeepFans
meta import DiskCovering.N29.Lower.Residual.SpokeCuts

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open DiskCovering.N29.Lower.Classification B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical
noncomputable section

def role (x : Site) : Fin 9 ⊕ (Fin 3 ⊕ I) :=
  if x.val<9 then .inl ⟨x.val%9,by omega⟩
  else if x.val<12 then .inr (.inl ⟨(x.val-9)%3,by omega⟩)
  else .inr (.inr ⟨(x.val-12)%17,by omega⟩)

private theorem roleS : ∀ j,role (shell j)=.inl j := by decide
private theorem roleD : ∀ k : Fin 3,role (deep k.val)=.inr (.inl k) := by decide
private theorem roleO : ∀ i,role (ownerSlot i)=.inr (.inr i) := by decide
private theorem allRoles : ∀ x : Site,(∃ j,x=shell j) ∨ (∃ k : Fin 3,x=deep k.val) ∨ (∃ t,x=ownerSlot t) := by decide

private def assemble {n : ℕ} (v : Fin 9→Fin n) (u : Fin 3→Fin n) (o : I→Fin n) (x : Site) :=
  (role x).elim v (fun y => y.elim u o)

private theorem glue_labels {n : ℕ} (hn : n=29) (v : Fin 9→Fin n) (u : Fin 3→Fin n) (o : I→Fin n)
    (vi : Function.Injective v) (ui : Function.Injective u) (oi : Function.Injective o)
    (vu : ∀ i k,v i≠u k) (vo : ∀ i j,v i≠o j) (uo : ∀ k j,u k≠o j) :
    ∃ l : Site ≃ Fin n,(∀ i,l (shell i)=v i) ∧ (∀ k : Fin 3,l (deep k.val)=u k) ∧ (∀ i,l (ownerSlot i)=o i) := by
  subst n
  let f := assemble v u o
  have fs (i) : f (shell i)=v i := by simp [f,assemble,roleS]
  have fd (k : Fin 3) : f (deep k.val)=u k := by simp [f,assemble,roleD]
  have fo (i) : f (ownerSlot i)=o i := by simp [f,assemble,roleO]
  have inj : Function.Injective f := by
    intro a b h
    rcases allRoles a with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases allRoles b with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact congrArg shell (vi ((fs _).symm.trans (h.trans (fs _))))
    · exact False.elim (vu _ _ ((fs _).symm.trans (h.trans (fd _))))
    · exact False.elim (vo _ _ ((fs _).symm.trans (h.trans (fo _))))
    · exact False.elim (vu _ _ ((fs _).symm.trans (h.symm.trans (fd _))))
    · exact congrArg (fun k : Fin 3 => deep k.val) (ui ((fd _).symm.trans (h.trans (fd _))))
    · exact False.elim (uo _ _ ((fd _).symm.trans (h.trans (fo _))))
    · exact False.elim (vo _ _ ((fs _).symm.trans (h.symm.trans (fo _))))
    · exact False.elim (uo _ _ ((fd _).symm.trans (h.symm.trans (fo _))))
    · exact congrArg ownerSlot (oi ((fo _).symm.trans (h.trans (fo _))))
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,fs,fd,fo⟩

private theorem owner_index {n b : ℕ} (hb : b=17) (o : Fin b→Fin n) (oi : Function.Injective o) :
    ∃ O : I→Fin n,Function.Injective O ∧ Finset.univ.image O=Finset.univ.image o ∧
      PairLabels o=Finset.univ.image (fun i => (O i,O (next i))) := by
  subst b
  have c : ∀ i : I,cycleNext i=next i := by decide
  exact ⟨o,oi,rfl,by simp [PairLabels,c]⟩

private theorem dd_or_side : ∀ e : ↥deepLinks,
    (∃ k h : Fin 3,k≠h ∧ e.val={deep k.val,deep h.val}) ∨
    ∃ j : Fin 9,e.val={deep (thirdSector j).val,shell j} ∨
      e.val={deep (thirdSector j).val,shell (j+1)} := by native_decide

/-- Supply the original marked central core using only the three deep
degrees and the physical outer cycle. Repetition of the nine exterior
support labels and low ordinary shell degrees are allowed. -/
theorem regular_core_labels {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (hn : n=29)
    (hb : (positiveOwners d).card=17) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=9) (full : Q=Finset.univ \ positiveOwners d) (v o : Fin 9→Fin n)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (six : ∀ i∈Q \ Finset.univ.image v,6≤shellDegree D.labels i)
    (O : I→Fin n) (OI : Function.Injective O) (Oset : Finset.univ.image O=positiveOwners d) :
    ∃ p : Fin 9,∃ l : Site ≃ Fin n,(∀ j,l (shell j)=v (p+j)) ∧ (∀ i,l (ownerSlot i)=O i) ∧
      (∀ edge∈deepLinks,edge.image l∈diskEdges D.labels.1) ∧
      (∀ f∈fixedCore,f.image l∈onBlock D.labels.1 Q) := by
  have qsize : Q.card=12 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    rw [←full,hb,Finset.card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨p,u,ui,ur,dd,fan⟩ := original_deep_fans D P hs qsize full v o L six
  let V := fun i : Fin 9 => v (p+i)
  have vmem (j : Fin 9) : v j∈Finset.univ.image v := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have vQ (j : Fin 9) : v j∈Q := (Finset.mem_filter.mp (L.2.1 ▸ vmem j)).1
  have ut (k : Fin 3) : u k∈Q \ Finset.univ.image v := ur ▸ Finset.mem_image_of_mem u (Finset.mem_univ k)
  have vu (i k) : V i≠u k := fun eq => (Finset.mem_sdiff.mp (ut k)).2 (eq ▸ vmem (p+i))
  have oO (i) : O i∈positiveOwners d := Oset ▸ Finset.mem_image_of_mem O (Finset.mem_univ i)
  have away (i) (hi : i∈Q) (j) : i≠O j := by
    rw [full] at hi
    exact fun eq => (Finset.mem_sdiff.mp hi).2 (eq.symm ▸ oO j)
  obtain ⟨l,ls,ld,lo⟩ := glue_labels hn V u O (fun i j eq => add_left_cancel (L.1 eq)) ui OI vu
    (fun i j => away _ (vQ (p+i)) j) (fun k j => away _ (Finset.mem_sdiff.mp (ut k)).1 j)
  have fanF (j : Fin 9) : (fanTriangle j).image l∈D.labels.1 := by
    have F := (Finset.mem_filter.mp (fan j)).1
    change ({deep (thirdSector j).val,shell j,shell (j+1)} : Finset Site).image l∈D.labels.1
    simp only [Finset.image_insert,Finset.image_singleton,ls,ld]
    simpa [V,add_assoc] using F
  have links (e : Finset Site) (he : e∈deepLinks) : e.image l∈diskEdges D.labels.1 := by
    rcases dd_or_side ⟨e,he⟩ with ⟨k,h,ne,eq⟩ | ⟨j,eq | eq⟩
    · dsimp only at eq
      rw [eq]; simpa [ld] using dd k h ne
    · dsimp only at eq
      rw [eq]
      simp only [Finset.image_insert,Finset.image_singleton]
      exact face_pair D l _ _ (by intro bad; exact vu j _ (by simpa [ls,ld] using congrArg l bad.symm)) _
        (fanF j) (by simp [fanTriangle,thirdSector]) (by simp [fanTriangle])
    · dsimp only at eq
      rw [eq]
      simp only [Finset.image_insert,Finset.image_singleton]
      exact face_pair D l _ _ (by intro bad; exact vu (j+1) _ (by simpa [ls,ld] using congrArg l bad.symm)) _
        (fanF j) (by simp [fanTriangle,thirdSector]) (by simp [fanTriangle])
  let s := fun j : Fin 9 => l.symm (o (p+j))
  have outside (j : Fin 9) : (triple j (s j)).image l∈D.labels.1 := by
    have F := L.2.2.2 (p+j)
    have rotate : ∀ j : Fin 9,finRotate 9 j=j+1 := by decide
    simpa only [triple,Finset.image_insert,Finset.image_singleton,ls,V,s,l.apply_symm_apply,rotate,add_assoc] using F
  have inner (f : Finset Site) (hf : f∈fixedCore) (i : Site) (hi : i∈f) :
      (∃ j : Fin 9,i=shell j) ∨ ∃ k : Fin 3,i=deep k.val :=
    (by native_decide : ∀ f : ↥fixedCore,∀ i∈f.val,(∃ j : Fin 9,i=shell j) ∨ ∃ k : Fin 3,i=deep k.val) ⟨f,hf⟩ i hi
  refine ⟨p,l,ls,lo,links,fun f hf => Finset.mem_filter.mpr ⟨central_faces_of_raw_support D l links s outside f hf,?_⟩⟩
  intro i im
  obtain ⟨k,km,rfl⟩ := Finset.mem_image.mp im
  rcases inner f hf k km with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [ls]; exact vQ _
  · rw [ld]; exact (Finset.mem_sdiff.mp (ut j)).1

/-- Original 29/17/9 complete-block receiver. The cycle of nine genuine
outer support faces may start anywhere and have either direction. No
central deep edges, inner face assignments, cuts, words or original
label equivalence are supplied. -/
theorem physical_of_high_block {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (hn : n=29)
    (hb : (positiveOwners d).card=17) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=9) (full : Q=Finset.univ \ positiveOwners d)
    (noOOO : ∀ f∈D.labels.1,¬ f⊆positiveOwners d)
    (v o : Fin 9→Fin n)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (oi : Function.Injective o) (six : ∀ i∈Q,6≤shellDegree D.labels i) :
    ∃ l : Site ≃ Fin n,Nonempty (PhysicalCollar D.labels l.toEmbedding) := by
  obtain ⟨O,OI,os,od⟩ := owner_index hb D.owner D.listed.1
  have Oset := os.trans D.listed.2.1
  obtain ⟨p,l,ls,lo,links,_⟩ := regular_core_labels D hn hb P hs full v o L
    (fun i hi => six i (Finset.mem_sdiff.mp hi).1) O OI Oset
  have rim : D.labels.2=mappedRim l := by rw [←D.listed.2.2,od]; simp [mappedRim,lo]
  have findO (j : Fin 9) : ∃ t,O t=o (p+j) := by
    have h := L.2.2.1 (p+j); rw [←Oset] at h
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp h
    exact ⟨t,eq⟩
  choose s openOwner using findO
  have si : Function.Injective s := fun j k eq =>
    add_left_cancel (oi ((openOwner _).symm.trans ((congrArg O eq).trans (openOwner _))))
  refine physical_of_unordered_support D l rim noOOO links s si ?_ ?_
  · intro j
    have F := L.2.2.2 (p+j)
    have rot : ∀ x : Fin 9,finRotate 9 x=x+1 := by decide
    simpa [rawSSO,triple,ls,lo,openOwner,add_assoc,rot] using F
  · intro j _
    rw [ls]
    exact six _ (Finset.mem_filter.mp (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))).1

/-- Consume the existing original shell patch directly. Its exact nine
supporter labels and the original positive rim determine all labels
of the resulting physical collar. -/
theorem physical_of_high_patch {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (hn : n=29)
    (hb : (positiveOwners d).card=17) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=9) (full : Q=Finset.univ \ positiveOwners d)
    (noOOO : ∀ f∈D.labels.1,¬ f⊆positiveOwners d)
    (oi : Function.Injective P.supporter) (six : ∀ i∈Q,6≤shellDegree D.labels i) :
    ∃ l : Site ≃ Fin n,Nonempty (PhysicalCollar D.labels l.toEmbedding) := by
  let e := finCongr hs.symm
  let v := fun j : Fin 9 => P.vertices (e j)
  let o := fun j : Fin 9 => P.supporter (e j)
  have rot (j : Fin 9) : e (finRotate 9 j)=finRotate P.size (e j) := by
    apply Fin.ext
    change (finRotate 9 j).val=(finRotate P.size (e j)).val
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change (j.val+1)%9=(j.val+1)%P.size
    rw [hs]
  have L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o := by
    refine ⟨P.vertices.injective.comp e.injective,?_,fun j => P.genuine_owner (e j),?_⟩
    · rw [←P.vertex_set]
      ext x
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩; exact ⟨e j,rfl⟩
      · rintro ⟨j,rfl⟩; exact ⟨e.symm j,congrArg P.vertices (e.apply_symm_apply j)⟩
    · intro j
      simpa only [v,o,rot] using P.outside (e j)
  exact physical_of_high_block D hn hb P hs full noOOO v o L (oi.comp e.injective) six

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
