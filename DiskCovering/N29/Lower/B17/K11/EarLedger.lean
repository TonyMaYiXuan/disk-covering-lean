module

public import DiskCovering.N29.Lower.B17.K11.Ear

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf Exact.Interval
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {i : Slot}
def face (E : Rows D hb i) (j : Fin 16) := insert (E.w j) ((edge i j).image (ownerAt D hb))
def advance (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) (j : Fin 16) :=
  ownerTurn D hb (slot i j)+(if j=15 then ownerTurn D hb (tip i) else 0)
def net (a : Orientation D.labels) (T : Original D Q) (E : Rows D hb i) (j : Fin 16) :=
  (cost (if j=15 then 2 else 0):ℝ)+faceFlux D a T.x (face E j)-
    (adv:ℝ)*advance D hb i j-ownerPay (length (scaled d (ownerAt D hb (slot i j))))

theorem owner_zero (a : Orientation D.labels) (x : Fin n) {f : Finset (Fin n)}
    (mem : f∈D.labels.1) (sub : f⊆positiveOwners d) : faceFlux D a x f=0 := by
  rw [faceFlux,dite_eq_left mem]
  let t := a.val ⟨f,mem⟩
  have verts := (a.property.1 ⟨f,mem⟩).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))=f at verts
  have A : t.1∈positiveOwners d := sub (verts ▸ Finset.mem_insert_self _ _)
  have B : t.2.1∈positiveOwners d := sub (verts ▸ (by simp))
  have C : t.2.2∈positiveOwners d := sub (verts ▸ (by simp))
  apply Finset.sum_eq_zero; intro e he
  change e∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> simp [flux,A,B,C]

theorem balanced (T : Original D Q) (E : Rows D hb i) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (n29 : n=29) (hs : P.size=11) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d)
    (a : Orientation D.labels) :
    (∑ j,faceFlux D a T.x (shellFace T j))+(∑ j,faceFlux D a T.x (face E j))=0 := by
  let A := onBlock D.labels.1 Q
  let B := Finset.univ.image (shellFace T)
  let C := Finset.univ.image (face E)
  let G := triangle D hb i
  let O := positiveOwners d
  let o := ownerAt D hb
  let rank := fun f : Finset (Fin n) => (f.filter (·∈Q)).card
  have qO (x : Fin n) : x∈Q ↔ x∉O := by simp [full,O]
  have ow (i : Slot) : o i∈O := by
    change ownerAt D hb i∈positiveOwners d
    rw [←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have oQ (i : Slot) : o i∉Q := fun h => (qO _).mp h (ow i)
  have vQ (j) : T.v j∈Q := (Finset.mem_filter.mp (T.labels.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have vo (j) : T.o j∉Q := fun h => (qO _).mp h (T.labels.2.2.1 j)
  have wQ (j) : E.w j∈Q := (qO _).mpr (E.non j)
  have gb : G⊆O := by intro v m;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m;exact ow j
  have view (j) : (shellFace T j).filter (·∈Q)={T.v j,T.v (finRotate 11 j)} := by
    simp [shellFace,Finset.filter_insert,Finset.filter_singleton,vQ,vo]
  have inner (j) : (face E j).filter (·∈Q)={E.w j} := by simp [face,edge,Finset.filter_insert,Finset.filter_singleton,oQ,wQ,o]
  have outer (j) : (face E j).filter (·∈O)=(edge i j).image o := by
    have sub (v : Fin n) (hv : v∈(edge i j).image o) : v∈O := by
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact ow k
    change (insert (E.w j) ((edge i j).image o)).filter (·∈O)=(edge i j).image o
    rw [Finset.filter_insert,ite_eq_right (E.non j),Finset.filter_true_of_mem sub]
  have cB : Function.Injective (shellFace T) := by
    intro j k eq; apply (show Function.Injective (fun j : Fin 11 => ({j,finRotate 11 j}:Finset (Fin 11))) by decide)
    apply Finset.image_injective T.labels.1
    simpa only [view,Finset.image_insert,Finset.image_singleton] using congrArg (fun f : Finset (Fin n) => f.filter (·∈Q)) eq
  have cC : Function.Injective (face E) := by
    intro j k eq;apply (slots i).2.2.1;apply Finset.image_injective (rim17 D hb).1
    simpa only [outer] using congrArg (fun f : Finset (Fin n) => f.filter (·∈O)) eq
  have ra {f} (hf : f∈A) : rank f=3 := by
    obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hf
    rw [show rank f=f.card by unfold rank;rw [Finset.filter_true_of_mem (fun v hv => sub hv)]]
    exact (D.incidences.faces _ mem).1
  have rb {f} (hf : f∈B) : rank f=2 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    have ne := T.labels.1.ne ((show ∀ j : Fin 11,j≠finRotate 11 j by decide) j)
    change ((shellFace T j).filter (·∈Q)).card=2
    rw [view,Finset.card_pair ne]
  have rc {f} (hf : f∈C) : rank f=1 := by obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf;simp [rank,inner]
  have rg : rank G=0 := by
    have e : G.filter (·∈Q)=∅ := Finset.filter_eq_empty_iff.mpr (fun v hv h => (qO v).mp h (gb hv))
    change (G.filter (·∈Q)).card=0
    rw [e,Finset.card_empty]
  have ab := Finset.disjoint_left.mpr (show ∀ f∈A,f∈B → False from fun _ a b => by have := (ra a).symm.trans (rb b);omega)
  have ac := Finset.disjoint_left.mpr (show ∀ f∈A,f∈C → False from fun _ a c => by have := (ra a).symm.trans (rc c);omega)
  have bc := Finset.disjoint_left.mpr (show ∀ f∈B,f∈C → False from fun _ b c => by have := (rb b).symm.trans (rc c);omega)
  have abc := Finset.disjoint_union_left.mpr ⟨ac,bc⟩
  have outside : G∉A∪B∪C := by
    simp only [Finset.mem_union]
    rintro ((ha|hb)|hc)
    · have := ra ha;omega
    · have := rb hb;omega
    · have := rc hc;omega
  have all : insert G (A∪B∪C)=D.labels.1 := by
    apply Finset.eq_of_subset_of_card_le
    · refine Finset.insert_subset_iff.mpr ⟨E.genuine,?_⟩
      intro f hf;rcases Finset.mem_union.mp hf with h|c
      · rcases Finset.mem_union.mp h with a|b
        · exact (Finset.mem_filter.mp a).1
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp b;exact T.labels.2.2.2 j
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp c;exact E.actual j
    · rw [Finset.card_insert_of_notMem outside,Finset.card_union_of_disjoint abc,Finset.card_union_of_disjoint ab]
      change D.labels.1.card≤A.card+(Finset.univ.image (shellFace T)).card+
        (Finset.univ.image (face E)).card+1
      rw [Finset.card_image_of_injective _ cB,Finset.card_image_of_injective _ cC]
      simp only [Finset.card_univ,Fintype.card_fin]
      have core := P.face_count
      change A.card+P.size+2=2*Q.card at core
      have orig := D.incidences.face_count
      omega
  have core : (∑ f∈A,faceFlux D a T.x f)=0 := Finset.sum_eq_zero (fun _ hf =>
    zero_on_core D a T.x (Finset.disjoint_left.mpr (fun v hv => (qO v).mp hv)) hf)
  have tel := telescope D a T.x
  rw [←all,Finset.sum_insert outside,owner_zero a T.x E.genuine gb,zero_add,Finset.sum_union abc,
      Finset.sum_union ab,core,zero_add] at tel
  change (∑ f∈Finset.univ.image (shellFace T),faceFlux D a T.x f)+
    (∑ f∈Finset.univ.image (face E),faceFlux D a T.x f)=0 at tel
  rw [Finset.sum_image (fun _ _ _ _ h => cB h),Finset.sum_image (fun _ _ _ _ h => cC h)] at tel
  exact tel

theorem erased_sum (f : Slot→ℝ) (i : Slot) : (∑ j : Fin 16,f (slot i j))+f (tip i)=∑ j : Slot,f j := by
  have eq := Finset.sum_erase_add _ f (Finset.mem_univ (tip i))
  rw [←(slots i).2.1,Finset.sum_image (fun _ _ _ _ e => (slots i).1 e)] at eq
  exact eq

theorem failure (T : Original D Q) (E : Rows D hb i) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (n29 : n=29) (hs : P.size=11) (q : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (a : Orientation D.labels) :
    (∃ j,shellNet a T j < -(tol 1:ℝ)) ∨
      ∃ j,net a T E j < -(tol (if j=15 then 2 else 0):ℝ) := by
  by_contra! budgets
  have sh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => budgets.1 j)
  have ow := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => budgets.2 j)
  have totalTurn : (∑ j,advance D hb i j)=∑ j,ownerTurn D hb j := by
    simp only [advance,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact erased_sum _ i
  have costs (x y : ℝ) : (∑ j : Fin 16,if j=15 then x else y)=x+15*y := by
    rw [Finset.sum_ite]
    have ct : (Finset.univ.filter (fun j : Fin 16 => j≠15)).card=15 := by decide
    have one : (Finset.univ.filter (fun j : Fin 16 => j=15)).card=1 := by decide
    simp only [Finset.sum_const,ct,one,nsmul_eq_mul,Nat.cast_one,one_mul,Nat.cast_ofNat]
  simp only [shellNet,net,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_neg_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,totalTurn] at sh ow
  have paidCost : (∑ j : Fin 16,(cost (if j=15 then 2 else 0):ℝ))=(cost 2:ℝ)+15*(cost 0:ℝ) := by
    simpa only [apply_ite] using costs (cost 2:ℝ) (cost 0:ℝ)
  have paidTol : (∑ j : Fin 16,(tol (if j=15 then 2 else 0):ℝ))=(tol 2:ℝ)+15*(tol 0:ℝ) := by
    simpa only [apply_ite] using costs (tol 2:ℝ) (tol 0:ℝ)
  rw [paidCost,paidTol] at ow
  have tel := balanced T E P n29 hs q full a
  have dis : Disjoint Q (positiveOwners d) := Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (full ▸ hv)).2
  have need := needed T.mass (dis.mono_left (Finset.filter_subset _ _))
  rw [←debits D T hb] at need
  have removed := erased_sum (fun j => ownerPay (length (scaled d (ownerAt D hb j)))) i
  have owns := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ (tip i))
  have cap : Contains ownerBox (length (scaled d (ownerAt D hb (tip i)))) := by
    constructor
    · simpa [ownerBox] using T.mass.2.2.2.1 _ owns
    · have h:=T.mass.2.1 (ownerAt D hb (tip i));norm_num [ownerBox,B18.Classification.Eighteen.Chord.q] at h ⊢;linarith only [h]
  have pay := owner_bound cap (fun j => (price_checks.1 j).2.2)
  have angle := mul_le_mul_of_nonneg_left (border_turn D hb L) (show 0≤(adv:ℝ) by norm_num [adv,advancePrice])
  have op := price_checks.2.2.2.2
  change (15:ℚ)*(cost 0+tol 0)+11*(cost 1+tol 1)+1*(cost 2+tol 2)+1*fixedCap ownerBox-
    (3141592/1000000)*(2*adv+demand)<0 at op
  have price : 15*((cost 0:ℝ)+tol 0)+11*((cost 1:ℝ)+tol 1)+(cost 2:ℝ)+tol 2+(fixedCap ownerBox:ℝ)<
      (3141592/1000000)*(2*(adv:ℝ)+demand) := by
    have h : 15*(cost 0+tol 0)+11*(cost 1+tol 1)+cost 2+tol 2+fixedCap ownerBox<
        (3141592/1000000)*(2*adv+demand) := by linarith only [op]
    have hc := (Rat.cast_lt (K:=ℝ)).2 h
    push_cast at hc
    exact hc
  have pi := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (show 0≤2*(adv:ℝ)+demand by exact_mod_cast price_checks.2.2.1)
  have invoice : Real.pi*(2*(adv:ℝ)+demand)≤
      15*((cost 0:ℝ)+tol 0)+11*((cost 1:ℝ)+tol 1)+(cost 2:ℝ)+tol 2+(fixedCap ownerBox:ℝ) := by
    norm_num at sh
    nlinarith only [sh,ow,tel,need,removed,pay,angle]
  norm_num at pi price
  exact (not_lt_of_ge (pi.trans invoice)) price
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
