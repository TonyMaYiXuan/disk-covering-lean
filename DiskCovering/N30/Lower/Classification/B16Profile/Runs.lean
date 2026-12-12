module

public import DiskCovering.N30.Lower.Classification.B16Profile.LeafTransitions
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling
meta import DiskCovering.N30.Lower.Classification.B16Profile.LeafTransitions
meta import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile
noncomputable section

def marked {r : ℕ} (v : Fin r→Bool) := Finset.univ.filter fun i=>v i=true
def switches {r : ℕ} (v : Fin r→Bool) := Finset.univ.filter fun i=>v i≠v (finRotate r i)

def anchored {k : ℕ} (free : Fin k→Bool) (i : Fin (k+2)) : Bool :=
  if first : i.val=0 then true else if h : i.val≤k then free ⟨i.val-1,by omega⟩ else false

def Initial {k : ℕ} (v : Fin k→Bool) : Prop :=
  ∀ i,v i=true ↔ i.val<(marked v).card

private instance {k : ℕ} (v : Fin k→Bool) : Decidable (Initial v):=by unfold Initial; infer_instance

/-- The seam has already been fixed at a change before checking the seven or
eight free membership bits. No permutations or complete physical graphs are
included in the finite check. -/
private theorem fixed7 : ∀ a : Fin 7→Bool,(switches (anchored a)).card≤2 → Initial (anchored a) := by native_decide
private theorem fixed8 : ∀ a : Fin 8→Bool,(switches (anchored a)).card≤2 → Initial (anchored a) := by native_decide

private theorem initial {r : ℕ} (h : r=9 ∨ r=10) (v : Fin r→Bool)
    (first : ∀ i : Fin r,i.val=0 → v i=true) (last : ∀ i : Fin r,i.val+1=r → v i=false)
    (two : (switches v).card≤2) : Initial v := by
  rcases h with rfl|rfl
  · let free:=fun j : Fin 7=>v ⟨j.val+1,by omega⟩
    have e : anchored free=v:=by
      funext i; fin_cases i <;> first | exact (first _ rfl).symm | exact (last _ rfl).symm | rfl
    exact e ▸ fixed7 free (e.symm ▸ two)
  · let free:=fun j : Fin 8=>v ⟨j.val+1,by omega⟩
    have e : anchored free=v:=by
      funext i; fin_cases i <;> first | exact (first _ rfl).symm | exact (last _ rfl).symm | rfl
    exact e ▸ fixed8 free (e.symm ▸ two)

private theorem filter_bijective {α β : Type*} [Fintype α] [Fintype β] (f : α→β) (bij : Function.Bijective f)
    (p : β→Prop) [DecidablePred p] :
    (Finset.univ.filter (fun a=>p (f a))).card=(Finset.univ.filter p).card := by
  let : DecidableEq β := Classical.decEq β
  let A:=Finset.univ.filter (fun a=>p (f a))
  have e : A.image f=Finset.univ.filter p:=by
    ext b
    constructor
    · intro h; obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
    · intro hb; obtain ⟨a,e⟩:=bij.2 b
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ (Finset.mem_filter.mp hb).2⟩,e⟩
  rw [←e,Finset.card_image_of_injective _ bij.1]

theorem one_run {r : ℕ} (size : r=9 ∨ r=10) (w : Fin r→Bool)
    (two : (switches w).card≤2) (yes : ∃ i,w i=true) (no : ∃ i,w i=false) :
    ∃ b : Fin r,∀ i,w (rotateAt b i)=true ↔ i.val<(marked w).card := by
  classical
  obtain ⟨a,ha⟩:=no
  obtain ⟨u,hu⟩:=yes
  have boundary : ∃ b : Fin r,w b=true ∧ w ((finRotate r).symm b)=false:=by
    by_contra none
    have step (i : Fin r) (h : w i=false) : w (finRotate r i)=false:=by
      cases e : w (finRotate r i)
      · rfl
      · exact False.elim (none ⟨finRotate r i,e,by rwa [(finRotate r).symm_apply_apply]⟩)
    have iter (k : ℕ) : w ((finRotate r)^[k] a)=false:=by
      induction k with
      | zero => exact ha
      | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
    obtain ⟨j,eq⟩:=(rotateAt_bijective a).2 u
    have bad:=iter j.val
    change w (rotateAt a j)=false at bad
    rw [eq,hu] at bad; contradiction
  obtain ⟨b,start,stop⟩:=boundary
  let v:=fun i=>w (rotateAt b i)
  have switched : (switches v).card=(switches w).card:=by
    unfold switches; simp only [v,rotateAt_next]
    exact filter_bijective (rotateAt b) (rotateAt_bijective b) (fun j=>w j≠w (finRotate r j))
  have band := initial size v (by intro i h; simpa [v,rotateAt,h] using start)
    (by
      intro i h
      have zero : (finRotate r i).val=0:=by rw [finRotate_val,h,Nat.mod_self]
      have next : finRotate r (rotateAt b i)=b:=by rw [←rotateAt_next]; simp only [rotateAt,zero]; rfl
      dsimp only [v]
      rw [(finRotate r).injective (next.trans ((finRotate r).apply_symm_apply b).symm)]
      exact stop)
    (switched.symm ▸ two)
  have card : (marked v).card=(marked w).card:=
    filter_bijective (rotateAt b) (rotateAt_bijective b) (fun j=>w j=true)
  exact ⟨b,fun i=>by rw [←card]; exact band i⟩

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} (W : Word M P)
variable {r : ℕ} (T : Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) r)

theorem triangle_borders (t : M.diagram.Face) (dt : t.val=deepSites M.diagram.center)
    (x : Fin M.diagram.m) (dx : x∈deepSites M.diagram.center) : (border W T x).card≤2 := by
  let B:=border W T x
  let a:=fun i : Fin r=>W.apex (index T i)
  let d:=finRotate r
  let other:=fun i : B=>if a i=x then a (d i) else a i
  have member (i : B) : a i≠a (d i) ∧ ({a i,a (d i)}:Finset _)={x,other i} ∧
      other i∈(deepSites M.diagram.center).erase x:=by
    rcases (Finset.mem_filter.mp i.property).2 with ⟨yes,no⟩|⟨no,yes⟩
    · change a i=x at yes; change a (d i)≠x at no
      rw [show other i=a (d i) by simp [other,yes],yes]
      exact ⟨no.symm,rfl,Finset.mem_erase.mpr ⟨no,W.depth _⟩⟩
    · change a i≠x at no; change a (d i)=x at yes
      rw [show other i=a i by simp [other,no],yes]
      exact ⟨no,Finset.pair_comm _ _,Finset.mem_erase.mpr ⟨no,W.depth _⟩⟩
  have inj : Function.Injective other:=by
    intro i j eq
    apply Subtype.ext
    apply unique_change W T t dt (member i).1
    exact (member i).2.1.trans ((congrArg (fun w=>({x,w}:Finset _)) eq).trans (member j).2.1.symm)
  have sub : Finset.univ.image other⊆(deepSites M.diagram.center).erase x:=by
    intro u hu; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu; exact (member i).2.2
  have c:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,Finset.card_erase_of_mem dx,←dt,t.card] at c
  exact c

theorem interval (size : r=9 ∨ r=10) (x : Fin M.diagram.m) (two : (border W T x).card≤2)
    (pos : 0<(fiber M P W x).card) (short : (fiber M P W x).card<r) :
    ∃ b : Fin r,∀ i,W.apex (index T (rotateAt b i))=x ↔ i.val<(fiber M P W x).card := by
  let a:=fun i=>W.apex (index T i)
  let v:=fun i=>decide (a i=x)
  have eq : switches v=border W T x:=by
    ext i; simp only [switches,border,Finset.mem_filter,Finset.mem_univ,true_and,v,a]
    by_cases h : W.apex (index T i)=x <;> simp [h]
  have tally : (marked v).card=(fiber M P W x).card:=by
    simpa only [marked,v,a,decide_eq_true_eq] using tour_frequency M P W T x
  obtain ⟨p,hp⟩:=Finset.card_pos.mp (tally.symm ▸ pos)
  have missing : marked v≠Finset.univ:=by
    intro bad; rw [←tally,bad,Finset.card_univ,Fintype.card_fin] at short; omega
  obtain ⟨q,_,hq⟩:=Finset.not_subset.mp (show ¬Finset.univ⊆marked v from fun h=>missing (Finset.Subset.antisymm (Finset.subset_univ _) h))
  obtain ⟨b,h⟩:=one_run size v (eq.symm ▸ two) ⟨_,(Finset.mem_filter.mp hp).2⟩
    ⟨q,by cases val : v q; rfl; exact (hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,val⟩)).elim⟩
  exact ⟨b,fun i=>by rw [←tally]; simpa only [v,a,decide_eq_true_eq] using h i⟩

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
