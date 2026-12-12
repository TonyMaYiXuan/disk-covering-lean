module

public import DiskCovering.N24.Lower.B15.OriginalWord
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace DiskCovering.N24.Lower.B15.GuardRuns
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.OriginalWord DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (H : ActualLayer D C)

/-- A single choice of cut gives an increasing word of the actual boundary owners. -/
structure Cut where
  site : Fin 8 ≃ Fin C.rim.size
  next : ∀ i,site (finRotate 8 i)=finRotate C.rim.size (site i)
  ordered : Monotone (fun j=>guard D C (site j))

include H in
theorem cut (hr : R≤comparisonRadius) (hb : D.B=15) : Nonempty (Cut D C) := by
  let S := Finset.univ.filter (fun j : Fin C.rim.size=> (guard D C (finRotate _ j)).val<(guard D C j).val)
  have cards : S.card=1 := by
    have k := one_carry D C H hr hb
    simp only [carry,Finset.sum_boole] at k
    exact k
  obtain ⟨i,hi⟩:=Finset.card_eq_one.mp cards
  let a := (finRotate _ i).cast H.shells
  let v : Fin 8 ≃ Fin C.rim.size := (Equiv.addLeft a).trans (finCongr H.shells.symm)
  have next (j) : v (finRotate 8 j)=finRotate _ (v j) := by
    apply Fin.ext
    have vval (x : Fin 8) : (v x).val=(a+x).val := rfl
    rw [vval,finRotate_val,vval,H.shells]
    simp only [Fin.val_add,finRotate_val,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  have last : v 7=i := by
    apply (finRotate _).injective
    rw [←next]
    change (a+0).cast H.shells.symm=finRotate _ i
    simp [a]
  refine ⟨⟨v,next,Fin.monotone_iff_le_succ.mpr ?_⟩⟩
  intro j
  by_contra! gt
  have shift : finRotate 8 j.castSucc=j.succ := Fin.ext (by
    rw [finRotate_val]
    change (j.val+1)%8=j.val+1
    exact Nat.mod_eq_of_lt (by have hj : j.val<7 := j.isLt; omega))
  have hit : v j.castSucc∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [←next,shift]; exact gt⟩
  rw [hi,Finset.mem_singleton] at hit
  have same := v.injective (hit.trans last.symm)
  have num := congrArg Fin.val same
  change j.val=7 at num
  omega

def value (V : Cut D C) (j : Fin 8) := guard D C (V.site j)
def first (V : Cut D C) := Finset.univ.filter (fun j : Fin 8 =>
    j=0 ∨ value D C V ((finRotate 8).symm j)≠value D C V j)

theorem first_card (V : Cut D C) : (first D C V).card=(B14.SupportCircle.used D C.rim).card := by
  let w := value D C V
  let F := first D C V
  have en (j : Fin 8) (nz : j≠0) : ((finRotate 8).symm j).val+1=j.val := by
    let t := (finRotate 8).symm j
    have e := congrArg Fin.val ((finRotate 8).apply_symm_apply j)
    change (finRotate 8 t).val=j.val at e
    rw [finRotate_val] at e
    have jl : j.val≠0 := fun h=>nz (Fin.ext h)
    have tl:=t.isLt
    change t.val+1=j.val
    omega
  have only : Set.InjOn w (↑F : Set (Fin 8)) := by
    suffices asc : ∀ i∈F,∀ j∈F,i<j → w i<w j by
      intro i hi j hj eq
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim ((asc i hi j hj h).ne eq)
      · exact h
      · exact False.elim ((asc j hj i hi h).ne eq.symm)
    intro i _ j hj ij
    have nz : j≠0 := by have q : i.val<j.val := ij;intro h;subst j;omega
    have ne := (Finset.mem_filter.mp hj).2.resolve_left nz
    let t := (finRotate 8).symm j
    have e:=en j nz
    have it : i≤t := by change i.val≤((finRotate 8).symm j).val; change i.val<j.val at ij;omega
    have tj : t≤j := by change ((finRotate 8).symm j).val≤j.val; omega
    exact (V.ordered it).trans_lt (lt_of_le_of_ne (V.ordered tj) ne)
  have hit (j : Fin 8) : ∃ t∈F,w t=w j := by
    let A:=Finset.univ.filter (fun t : Fin 8=>w t=w j)
    have hA : A.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    let p := A.min' hA
    have hp : p∈A := Finset.min'_mem _ _
    have eq: w p=w j := (Finset.mem_filter.mp hp).2
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,eq⟩
    by_cases nz : p=0
    · exact Or.inl nz
    right
    intro e
    have loc : (finRotate 8).symm p∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.trans eq⟩
    have le : p.val≤((finRotate 8).symm p).val := Finset.min'_le A _ loc
    have wrong := en p nz
    omega
  have image : F.image w=B14.SupportCircle.used D C.rim := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (V.site j))
    · intro hy
      obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨j,rfl⟩:=V.site.surjective s
      obtain ⟨t,ht,e⟩:=hit j
      exact Finset.mem_image.mpr ⟨t,ht,e⟩
  exact (Finset.card_image_of_injOn only).symm.trans (congrArg Finset.card image)

/-- Constant portions are intervals in the same cut, including both occurrences of any repeated owner. -/
theorem interval (V : Cut D C) {i j k : Fin 8} (ij : i≤j) (jk : j≤k)
    (same : value D C V i=value D C V k) : value D C V j=value D C V i :=
  le_antisymm ((V.ordered jk).trans_eq same.symm) (V.ordered ij)

include H in
theorem lasts_different (V : Cut D C) : value D C V 7≠value D C V 0 := by
  intro e
  have equal (j : Fin 8) : value D C V j=value D C V 0 :=
    interval D C V (by exact Nat.zero_le _) (by change j.val≤7;have:=j.isLt;omega) e.symm
  have sub : B14.SupportCircle.used D C.rim⊆{value D C V 0} := by
    intro y hy
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨j,rfl⟩:=V.site.surjective s
    exact Finset.mem_singleton.mpr (equal j)
  have le:=Finset.card_le_card sub
  rw [Finset.card_singleton] at le
  have lo:=H.guards
  omega

def zeros (V : Cut D C) := Finset.univ.filter (fun j=>
    value D C V ((finRotate 8).symm j)=value D C V j)

include H in
theorem zero_count (V : Cut D C) : (zeros D C V).card+(B14.SupportCircle.used D C.rim).card=8 := by
  rw [←first_card D C V]
  have eq : first D C V = Finset.univ.filter (fun j=>
      value D C V ((finRotate 8).symm j)≠value D C V j) := by
    ext j
    simp only [first,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro yes
      rcases yes with rfl|nonzero
      · exact lasts_different D C H V
      · exact nonzero
    · exact Or.inr
  rw [eq]
  apply (Finset.card_filter_add_card_filter_not (s:=Finset.univ) _).trans
  simp

def Facts (V : Cut D C) : Prop := (zeros D C V).card+(B14.SupportCircle.used D C.rim).card=8 ∧
    ∀ i j k : Fin 8,i≤j → j≤k → value D C V i=value D C V k → value D C V j=value D C V i

include H in
theorem actual (hr : R≤comparisonRadius) (hb : D.B=15) : ∃ V : Cut D C,Facts D C V := by
  obtain ⟨V⟩:=cut D C H hr hb
  exact ⟨V,zero_count D C H V,fun _ _ _ ij jk e=>interval D C V ij jk e⟩

end
end DiskCovering.N24.Lower.B15.GuardRuns
