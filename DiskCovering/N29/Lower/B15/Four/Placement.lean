module

public import DiskCovering.N29.Lower.B15.K10.PlainAll

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement coord inside offset oldOwner oldShell oldSite outside)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame O ownerAt)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

abbrev CoreSite := Fin 14
def shellId (i : S) : CoreSite := i.castAdd 4
def deepId (i : Fin 4) : CoreSite := ⟨10+i.val,by omega⟩

/-- All fourteen original sites, with the ten outer labels in exactly the
same oriented chart as the retained 105-rod annulus. -/
structure Drawing (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) {idx : Id} (U : Placement (gAt idx) r) where
  label : CoreSite ↪ Fin n
  reflection : Bool
  all_sites : Finset.univ.image label=Q
  shell : ∀ i : S,U.center (inside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient reflection (d (label (shellId i)))
  owners : ∃ (hb : (positiveOwners d).card=15) (s : O),∀ i,U.center (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient reflection
    (d (ownerAt D hb (if reflection then s-i else s+i)))
  deep : ∀ i : Fin 4,label (deepId i)∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1

def Original {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (_T : Frame m) : Prop :=
  have _ := hb
  ∀ _ : m=10,∃ (idx : Id) (U : Placement (gAt idx) r),DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.price idx=(-1) ∧ Nonempty (Drawing D Q U)

private theorem shell_perm (f : Bool) (a : S) : Function.Bijective (oldShell f a) := by
  cases f
  · constructor
    · intro i j id;simpa [oldShell] using id
    · intro j;exact ⟨j+a,by simp [oldShell]⟩
  · constructor
    · intro i j h;simpa [oldShell] using h
    · intro j;exact ⟨a-j,by simp [oldShell]⟩

theorem number {g : S→Fin n} (inj : Function.Injective g) (mem : ∀ j,g j∈Q)
    (all : Finset.univ.image g=DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (q14 : Q.card=14) :
    ∃ z : CoreSite ↪ Fin n,Finset.univ.image z=Q ∧ (∀ i,z (shellId i)=g i) ∧
      ∀ i,z (deepId i)∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by
  let S0:=Finset.univ.image g
  let W:=Q\S0
  have sub : S0⊆Q := by intro i h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact mem j
  have c : S0.card=10 := by simp [S0,Finset.card_image_of_injective _ inj]
  have cw : W.card=4 := by have s:=Finset.card_sdiff_add_card_eq_card sub;change W.card+S0.card=Q.card at s;omega
  let h := W.orderEmbOfFin cw
  have hm (i) : h i∈W := W.orderEmbOfFin_mem _ _
  let f : CoreSite→Fin n := fun i=>if p : i.val<10 then g ⟨i.val,p⟩ else h ⟨i.val-10,by omega⟩
  have lo (i) : f (shellId i)=g i := by simp [f,shellId,i.isLt]
  have hi (i) : f (deepId i)=h i := by simp [f,deepId]
  have cases' (i : CoreSite) : (∃ j,i=shellId j) ∨ (∃ j,i=deepId j) := by
    by_cases q : i.val<10
    · exact Or.inl ⟨⟨i.val,q⟩,Fin.ext rfl⟩
    · exact Or.inr ⟨⟨i.val-10,by omega⟩,Fin.ext (by dsimp [deepId];omega)⟩
  have dis (i j) : g i≠h j := fun eq=>(Finset.mem_sdiff.mp (hm j)).2 (eq ▸ Finset.mem_image_of_mem g (Finset.mem_univ i))
  have inj' : Function.Injective f := by
    intro x y eq
    rcases cases' x with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cases' y with ⟨j,rfl⟩|⟨j,rfl⟩
    · simp only [lo] at eq;exact congrArg shellId (inj eq)
    · exact (dis i j (by simpa only [lo,hi] using eq)).elim
    · exact (dis j i (by simpa only [lo,hi] using eq.symm)).elim
    · simp only [hi] at eq;exact congrArg deepId (h.injective eq)
  let z : CoreSite ↪ Fin n:=⟨f,inj'⟩
  have subset : Finset.univ.image z⊆Q := by
    intro j mem';obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem'
    rcases cases' i with ⟨j,rfl⟩|⟨j,rfl⟩
    · change f (shellId j) ∈ Q
      rw [lo]; exact mem j
    · change f (deepId j) ∈ Q
      rw [hi]; exact (Finset.mem_sdiff.mp (hm j)).1
  refine ⟨z,Finset.eq_of_subset_of_card_le subset (by simp [q14,Finset.card_image_of_injective _ z.injective]),lo,?_⟩
  intro i
  rw [←all];change f (deepId i)∈W
  rw [hi];exact hm i

theorem original {hb : (positiveOwners d).card=15} {A : Full D Q v o} {T : Frame m}
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (res : K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Residual (hb:=hb) A T) (q14 : Q.card=14) : Original (hb:=hb) A T := by
  intro size
  obtain ⟨g,idx,f,a,B,U,k,c,rest,_,bij,draw,outer,_,center,_⟩:=res size
  let ix:=c ∘ oldShell f a
  let labels:=v ∘ ix
  have ib : Function.Bijective ix:=bij.comp (shell_perm f a)
  have same : Finset.univ.image labels=DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by
    change Finset.univ.image (v ∘ ix)=_
    have cov : Finset.univ.image ix=Finset.univ := by
      ext j
      constructor
      · intro _;exact Finset.mem_univ _
      · intro _;obtain ⟨i,rfl⟩:=ib.2 j
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [←Finset.image_image,cov,L.2.1]
  have mem (i) : labels i∈Q := by
    have h:=same ▸ Finset.mem_image_of_mem labels (Finset.mem_univ i)
    exact (Finset.mem_filter.mp h).1
  obtain ⟨z,all,shell,deep⟩:=number (L.1.comp ib.1) mem same q14
  have oc : ∀ i,K10.Classification.OwnerAnnulus.Fifteen.Ten.code (outside i)=.inr i := by decide
  have owners : ∀ i,U.center (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (ownerAt D hb
      (if f then (k+offset idx f a)-i else (k+offset idx f a)+i))) := by
    intro i
    have eq : k+oldOwner (offset idx f a) f i=(if f then (k+offset idx f a)-i else (k+offset idx f a)+i) := by
      cases f <;> simp [oldOwner] <;> abel
    rw [center]
    simp only [oldSite,oc,Sum.elim_inr,coord,outer,eq]
  refine ⟨idx,U,rest,⟨⟨z,f,all,?_,⟨hb,k+offset idx f a,owners⟩,deep⟩⟩⟩
  intro i
  have cs : K10.Classification.OwnerAnnulus.Fifteen.Ten.code (inside i)=.inl i := by simp [K10.Classification.OwnerAnnulus.Fifteen.Ten.code,inside,i.isLt]
  have cs' : K10.Classification.OwnerAnnulus.Fifteen.Ten.code (inside (oldShell f a i))=.inl (oldShell f a i) := by simp [K10.Classification.OwnerAnnulus.Fifteen.Ten.code,inside,(oldShell f a i).isLt]
  have src:=congrFun center (inside i)
  simp only [oldSite,cs,Sum.elim_inl,coord,cs',draw] at src
  rw [shell]
  exact src

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten
