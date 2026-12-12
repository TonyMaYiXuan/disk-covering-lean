module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighData
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighData

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenHighMarks

open Rings.RingRows Rings.RingMesh DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch DiskCovering.N30.Lower.B17.Whole.Ten.TenHighPrice
open scoped BigOperators

def prescribed (gift : Option (Fin 13)) (v : Fin 13) : Nat :=
  6 + (if gift = some v then 1 else 0)

def extra (ear : Option (Fin 10 × Fin 3)) (j : Fin 10) : Nat :=
  match ear with
  | none => 0
  | some (i,_) => if j=i then 1 else 0

def lengthAt (model : Fin 5) (gift : Option (Fin 13)) (ear : Option (Fin 10 × Fin 3)) (j : Fin 10) :=
  prescribed gift (shellLabel j)+extra ear j-(baseDegree model (shellLabel j)+1)

def digits (m : Fin 5) (g : Option (Fin 13)) (e : Option (Fin 10×Fin 3)) : Nat :=
  ∑j : Fin 10, lengthAt m g e j*4^j.val

def proposal (m : Fin 5) (g : Option (Fin 13)) (e : Option (Fin 10×Fin 3)) : Address :=
  ⟨m,digits m g e,e⟩

def admissible (m : Fin 5) (g : Option (Fin 13)) (e : Option (Fin 10×Fin 3)) : Prop :=
  let len:=lengthAt m g e
  (∀i : Fin 13,10 ≤ i.val → baseDegree m i=prescribed g i) ∧
  (∀j : Fin 10, len j<4 ∧ baseDegree m (shellLabel j)+1+len j=prescribed g (shellLabel j)+extra e j) ∧
  (∑j : Fin 10,len j)=17 ∧ ∀j a,e=some (j,a) → a.val+2≤len j
instance (m g e) : Decidable (admissible m g e) := by unfold admissible;infer_instance

set_option maxHeartbeats 0 in
theorem classified : ∀ (m : Fin 5) (g : Option (Fin 13)) (e : Option (Fin 10×Fin 3)),
    admissible m g e →
      let a:=proposal m g e
      (∀j,(a.code.step j).val=lengthAt m g e j) ∧
      ((bank.any (fun b=>b.1==a)) || orders.any (fun b=>b.1==a))=true := by native_decide

private theorem distribute (deg : Fin 13 → Nat) (lower : ∀i,6≤deg i) (cap : (∑i,deg i)≤79) :
    ∃g : Option (Fin 13),∀i,deg i=prescribed g i := by
  classical
  let x (i : Fin 13) := deg i-6
  have each (i) : 6+x i=deg i := by dsimp [x];have h:=lower i;omega
  have sum : (∑i,x i)≤1 := by
    have same: (∑i,deg i)=∑i : Fin 13,(6+x i) := Finset.sum_congr rfl (fun i _=>(each i).symm)
    rw [same,Finset.sum_add_distrib] at cap
    norm_num at cap
    omega
  by_cases somePos : ∃i,0<x i
  · obtain ⟨i,hi⟩:=somePos
    have upper:x i≤∑j,x j:=Finset.single_le_sum (f:=x) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    refine ⟨some i,?_⟩
    intro j
    by_cases eq : i=j
    · subst j;simp only [prescribed,ite_true];have h:=each i;omega
    · have sub : ({i,j}:Finset _)⊆Finset.univ:=Finset.subset_univ _
      have pair:=Finset.sum_le_sum_of_subset_of_nonneg (f:=x) sub (fun _ _ _=>Nat.zero_le _)
      rw [Finset.sum_pair eq] at pair
      have h:=each j
      simp only [prescribed,Option.some.injEq,eq,ite_false,add_zero];omega
  · refine ⟨none,?_⟩
    intro i;have h:=each i;have z: ¬0<x i := fun hp=>somePos ⟨i,hp⟩
    simp only [prescribed,reduceCtorEq,ite_false,add_zero];omega

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (deepSites M.diagram.center).card=3) (hm : M.diagram.m=30)
variable (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram) (p : Mount)
local notation "D" => M.diagram

include hm hb in
private theorem all_names : Finset.univ.image (naming M P hk three p)=Q D := by
  apply Finset.eq_of_subset_of_card_le
  · intro v h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact owned M P hk three _
  · have inj: Function.Injective (naming M P hk three p):=(distinct M P hk three).comp (cell_transports p).2.2.2
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    have ar:=owner_partition D
    change (interiorSites M.diagram.center).card≤13;omega

include hm hb in
private theorem root_rules (shape : mountGraph p=raw M P hk three)
    (w : Code 10) (s : Synchronized M P hk (motion p) whole w) :
    let deg (i : Fin 13):=(neighbors M.diagram.center (naming M P hk three p i)).card
    (∀i : Fin 13,10 ≤ i.val→baseDegree (model p) i=deg i) ∧
    ∀j : Fin 10,baseDegree (model p) (shellLabel j)+widthAt w j+1=deg (shellLabel j) := by
  obtain ⟨low,rim,_⟩:=geometry M P hk three hm hb whole
  have central:= (cell_transports p).2.2.1
  rw [shape] at central
  constructor
  · intro i hi
    have h:=central i
    rw [site,ite_eq_right (by omega : ¬i.val<10)] at h
    simpa only [naming,site,ite_eq_right (by omega : ¬i.val<10),label,Sum.elim_inr] using
      h.symm.trans (low _)
  · intro j
    have h:=central (shellLabel j);rw [(cell_transports p).2.1 j] at h
    beta_reduce
    rw [←h,shell_name,s.widths]
    exact rim ((motion p).site j)

include hm hb in
/-- The original degree and face incidence counts leave exactly the checked
five-model receiver problem, including the reflected mounting of a genuine single ear. -/
theorem physical (high : ∀u∈Q D,6≤(neighbors M.diagram.center u).card)
    (shape : mountGraph p=raw M P hk three) (w : Code 10) (sync : Synchronized M P hk (motion p) whole w) :
    ∃a : Address, a.model=model p ∧ a.code=w ∧
      ((bank.any (fun b=>b.1==a)) || orders.any (fun b=>b.1==a))=true := by
  let f:=naming M P hk three p
  let deg (i : Fin 13):=(neighbors M.diagram.center (f i)).card
  have inj:Function.Injective f:=(distinct M P hk three).comp (cell_transports p).2.2.2
  have cap:=Eleven.ElevenCatalog.tally M P hm hb whole
  rw [←all_names M P hk three hm hb p,Finset.sum_image inj.injOn,hk] at cap
  have total : (∑i,deg i)≤79:=by change (∑i,(neighbors M.diagram.center (f i)).card)≤79;omega
  obtain ⟨g,given⟩:=distribute deg (fun i=>high _ (owned M P hk three _)) total
  obtain ⟨low,rim⟩:=root_rules M P hk three hm hb whole p shape w sync
  have fee_eq (j : Fin 10) : extra w.ear j=fee w j:=by
    cases w with
    | mk s e =>
      cases e with
      | none => rfl
      | some q => obtain ⟨i,a⟩:=q;simp [extra,fee]
  have covered (j : Fin 10) : fee w j≤advance w j:=by
    cases e:w.ear with
    | none=>simp [fee,e]
    | some q=>
      obtain ⟨i,a⟩:=q
      by_cases h:j=i
      · subst j;have h:=(sync.location i a e).1;simp only [fee,e,ite_true];omega
      · simp [fee,e,h]
  have add (j : Fin 10) :
      baseDegree (model p) (shellLabel j)+1+advance w j=prescribed g (shellLabel j)+extra w.ear j:=by
    have r:=rim j
    have u:=given (shellLabel j)
    change deg (shellLabel j)=_ at u
    change baseDegree _ _+widthAt w j+1=deg (shellLabel j) at r
    have h:=covered j
    unfold widthAt at r;rw [fee_eq];omega
  have lengths (j : Fin 10) : lengthAt (model p) g w.ear j=advance w j:=by
    unfold lengthAt;have h:=add j;omega
  have ok:admissible (model p) g w.ear:=by
    refine ⟨fun i hi=>(low i hi).trans (given i),fun j=>?_,?_,?_⟩
    · rw [lengths];exact ⟨(w.step j).isLt,add j⟩
    · simpa only [lengths] using sync.total
    · intro j a e;rw [lengths];exact (sync.location j a e).1
  obtain ⟨steps,pay⟩:=classified _ _ _ ok
  let a:=proposal (model p) g w.ear
  have eq:a.code=w:=by
    have es : a.code.step=w.step:=funext (fun j=>Fin.ext ((steps j).trans (lengths j)))
    have ee : a.code.ear=w.ear:=rfl
    cases h:a.code with
    | mk b c=>
      cases w with
      | mk d e=>simp only [h] at es ee;cases es;cases ee;rfl
  exact ⟨a,rfl,eq,pay⟩

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenHighMarks
