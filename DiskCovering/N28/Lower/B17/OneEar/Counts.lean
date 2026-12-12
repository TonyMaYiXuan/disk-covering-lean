module

public import DiskCovering.N28.Lower.B17.OneEar.TenCases
meta import DiskCovering.N28.Lower.B17.OneEar.TenCases

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core.Runs
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Classification.AnnularReading Classification.OuterEar.ClippedAnnulus
open scoped BigOperators

abbrev I:=Fin 10
def before (P : Marks) (i : I):=P.filter (fun t=>t.val ≤ i.val)
def cluster (P : Marks) (i : I):Marks:=if before P i=P then ∅ else before P i
def repeats {X : Type*} [DecidableEq X] (o : I→X):Marks:=Finset.univ.filter (fun i=>o i=o (i+1))
def owners {X : Type*} [DecidableEq X] (o : I→X):=Finset.univ.image o
def Rule (P : Marks):Prop:=
  let o:=cluster P
  let J:=repeats o
  let k:=(owners o).card
  6≤k → k+J.card=10
instance (P):Decidable (Rule P):=by unfold Rule;infer_instance
private theorem classified : ∀P:Marks,Rule P:=by native_decide

noncomputable section
open scoped Classical
private theorem weight_inj (w : I→Nat) (P : Marks) (pos:∀ t∈P,0<w t)
    {X Y : Marks} (h:X⊆Y) (hY:Y⊆P) :
    (∑i∈X,w i)=(∑i∈Y,w i) ↔ X=Y:=by
  refine ⟨fun same=>Finset.Subset.antisymm h ?_,fun e=>by rw [e]⟩
  intro t ht
  by_contra miss
  exact (Finset.sum_lt_sum_of_subset h ht miss (pos t (hY ht)) (fun j _ _=>Nat.zero_le _)).ne same

private theorem prefix_eq (w : I→Nat) (P : Marks) (hP:P=Finset.univ.filter (fun i=>0<w i))
    (i : I) : ((List.ofFn w).take (i.val+1)).sum=∑t∈before P i,w t:=by
  have trunc (n : Nat) (hn:n≤10):((List.ofFn w).take n).sum=∑t∈Finset.univ.filter (fun t : I=>t.val<n),w t:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      let k : I:=⟨n,by omega⟩
      have sets:Finset.univ.filter (fun t : I=>t.val<n+1)=insert k (Finset.univ.filter (fun t : I=>t.val<n)):=by
        ext t; simp [k,Fin.ext_iff]; omega
      rw [List.take_succ_eq_append_getElem (by simp;omega),List.sum_append,List.sum_singleton,sets,
        Finset.sum_insert (by simp [k]),ih (by omega),List.getElem_ofFn]
      change _ + w k = w k + _
      exact Nat.add_comm _ _
  rw [trunc _ (by have:=i.isLt;omega)]
  symm
  apply Finset.sum_subset
  · intro t h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.lt_succ_of_le (Finset.mem_filter.mp h).2⟩
  · intro t ht off
    by_contra nonzero
    apply off
    exact Finset.mem_filter.mpr ⟨by simp [hP,Nat.pos_of_ne_zero nonzero],Nat.le_of_lt_succ (Finset.mem_filter.mp ht).2⟩

private theorem residues (w : I→Nat) (sum : (∑i,w i)=17) (i j : I) :
    let P:=Finset.univ.filter (fun a=>0<w a)
    Fin.ofNat 17 (((List.ofFn w).take (i.val+1)).sum)=Fin.ofNat 17 (((List.ofFn w).take (j.val+1)).sum) ↔
      cluster P i=cluster P j:=by
  let P:=Finset.univ.filter (fun a=>0<w a)
  have paid: (∑ i∈P,w i)=17:=by rw [←sum];exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hn=>by by_contra nz; exact hn (by simp [P,Nat.pos_of_ne_zero nz]))
  have pos:∀a∈P,0<w a:=fun _ h=>(Finset.mem_filter.mp h).2
  let W:=fun T:Marks=>∑t∈T,w t
  have nested (X Y : Marks) (x:X⊆Y) (y:Y⊆P) : W X=W Y ↔ X=Y:=weight_inj w P pos x y
  have maxB (X : Marks) (h:X⊆P): W X≤17:=by rw [←paid];exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)
  have top (X : Marks) (h:X⊆P) : W X=17 ↔ X=P:=by rw [←paid];exact nested _ _ h (by rfl)
  have bot (X : Marks) (h:X⊆P) : W X=0 ↔ X=∅:=by
    have t:=nested ∅ X (Finset.empty_subset _) h
    constructor
    · intro zero;exact (t.mp (by simpa only [W,Finset.sum_empty] using zero.symm)).symm
    · rintro rfl;simp [W]
  have compare (i j : I) (le:i≤j) :
      Fin.ofNat 17 (W (before P i))=Fin.ofNat 17 (W (before P j)) ↔ cluster P i=cluster P j :=by
    let L:=before P i
    let R:=before P j
    have l:L⊆P:=Finset.filter_subset _ _
    have r:R⊆P:=Finset.filter_subset _ _
    have inc:L⊆R:=fun a ha=>Finset.mem_filter.mpr ⟨l ha,le_trans (Finset.mem_filter.mp ha).2 le⟩
    have t:=top L l;have u:=top R r;have z:=bot L l;have v:=bot R r
    have lt:=maxB L l;have rt:=maxB R r
    have same:=nested L R inc r
    have ord:W L≤W R:=Finset.sum_le_sum_of_subset_of_nonneg inc (fun _ _ _=>Nat.zero_le _)
    change Fin.ofNat 17 (W L)=Fin.ofNat 17 (W R) ↔ (if L=P then ∅ else L)=(if R=P then ∅ else R)
    rw [Fin.ext_iff]
    change (W L)%17=(W R)%17 ↔ _
    by_cases left:L=P
    · have right:R=P:=Finset.Subset.antisymm r (left ▸ inc)
      simp [left,right]
    · have small:W L<17:=lt_of_le_of_ne lt (fun eq=>left (t.mp eq))
      rw [ite_eq_right left,Nat.mod_eq_of_lt small]
      by_cases right:R=P
      · rw [ite_eq_left right,u.mpr right];norm_num only [Nat.mod_self];exact z
      · have small':W R<17:=lt_of_le_of_ne rt (fun eq=>right (u.mp eq))
        rw [ite_eq_right right,Nat.mod_eq_of_lt small'];exact same
  dsimp only
  rw [prefix_eq w P rfl i,prefix_eq w P rfl j]
  rcases le_total i j with h|h
  · exact compare _ _ h
  · exact (eq_comm.trans ((compare j i h).trans eq_comm))

variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A)
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)
def word (i : I):Fin C.count:=A.supportOwner (M.S.edge i)
include T in
theorem labels (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) :
    ∃ P : Marks,∀i j,word M i=word M j ↔ cluster P i=cluster P j:=by
  let w:=fun i : I=>T.advances (M.S.map i)
  let P:=Finset.univ.filter (fun i=>0<w i)
  refine ⟨P,?_⟩
  obtain ⟨O,H⟩:=actual_faces T M.S h17 (by decide)
  have total:(∑i,w i)=17:=by rw [M.S.map.sum_comp,T.total one,h17]
  have atEnd (i : I):word M i=O.map (Fin.ofNat 17 (((List.ofFn w).take (i.val+1)).sum)):=by
    apply C.owner_injective
    rw [word,A.supportOwner_eq,H.support]
    rw [List.take_succ_eq_append_getElem (by simpa only [List.length_ofFn] using i.isLt),List.sum_append,List.sum_singleton,List.getElem_ofFn]
    rfl
  intro i j; rw [atEnd,atEnd,O.map.injective.eq_iff];exact residues w total i j

private theorem image_count {X Y : Type*} [DecidableEq X] [DecidableEq Y] (f : I→X) (g : I→Y)
    (ker:∀i j,f i=f j ↔ g i=g j) : (owners f).card=(owners g).card:=by
  let index (x : ↥(owners f)) : I:=(Finset.mem_image.mp x.property).choose
  have e (x : ↥(owners f)) : f (index x)=x.val:=(Finset.mem_image.mp x.property).choose_spec.2
  let map (x : ↥(owners f)) : ↥(owners g):=⟨g (index x),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have bi : Function.Bijective map:=by
    constructor
    · intro x y eq
      apply Subtype.ext
      exact (e x).symm.trans (((ker _ _).mpr (congrArg Subtype.val eq)).trans (e y))
    · intro y
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp y.property
      let x:↥(owners f):=⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      exact ⟨x,Subtype.ext (((ker _ _).mp (e x)).trans hi)⟩
  simpa using Fintype.card_congr (Equiv.ofBijective map bi)

private theorem count_eq : count M=Classification.SupportPrice.single A+Classification.SupportPrice.multiple A:=by
  let S:=M.S
  let e : Fin 10≃Fin A.rim.size:=if M.reverse then (finRotate 10).trans S.map else S.map
  have edge (i) : e i = S.edge i := by
    dsimp only [e, Classification.AnnularReading.Reading.edge]
    split <;> rfl
  let lo:=Finset.univ.filter (fun a=>A.multiplicity a=1)
  let hi:=Finset.univ.filter (fun a=>2≤A.multiplicity a)
  have dis:Disjoint lo hi:=Finset.disjoint_left.mpr (fun a l h=>by
    have s:=(Finset.mem_filter.mp l).2;have t:=(Finset.mem_filter.mp h).2;omega)
  have same:owners (word M)=lo∪hi:=by
    ext a
    have existsSupport : a∈owners (word M) ↔ A.multiplicity a≠0:=by
      constructor
      · intro mem
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
        exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨S.edge i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      · intro nz
        obtain ⟨j,hj⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero nz)
        refine Finset.mem_image.mpr ⟨e.symm j,Finset.mem_univ _,?_⟩
        change A.supportOwner (S.edge (e.symm j))=a
        rw [←edge,Equiv.apply_symm_apply];exact (Finset.mem_filter.mp hj).2
    rw [existsSupport]
    simp only [lo,hi,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  change (owners (word M)).card=lo.card+hi.card
  rw [same,Finset.card_union_of_disjoint dis]

theorem registered (h17 : C.count=17) (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    6≤count M ∧ count M≤10:=by
  have inp:=Classification.SupportPrice.survivors A (by decide) (by omega) hu hn
  have check : ∀r∈Classification.SupportPrice.originalRows,r.1=17 → r.2.1=10 → 6≤r.2.2.1+r.2.2.2 ∧ r.2.2.1+r.2.2.2≤10:=by native_decide
  simpa only [count_eq M] using check _ inp h17 h10

include T in
theorem joins (h17 : C.count=17) (h10 : A.rim.size=10) (one : Fintype.card (OwnerFace d)=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    ∃J:Marks,Equal M J ∧ J.card=10-count M ∧ 6≤count M ∧ count M≤10:=by
  obtain ⟨P,ker⟩:=labels M T h17 one
  let J:=repeats (word M)
  have e:J=repeats (cluster P):=by ext i; simp [J,repeats,ker]
  have size:count M=(owners (cluster P)).card:=image_count _ _ ker
  obtain ⟨l,h⟩:=registered M h17 h10 hu hn
  have rule:=classified P
  refine ⟨J,(fun i hi=>(Finset.mem_filter.mp hi).2),?_,l,h⟩
  rw [e,size];have v:=rule (size ▸ l);omega

end
end DiskCovering.N28.Lower.B17.OneEar.Core.Runs
