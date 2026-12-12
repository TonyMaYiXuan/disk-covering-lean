module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenLayout
public import DiskCovering.N29.Lower.B17.K10.NormalizedWord

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

def station (swap:Bool) (i:Slot) := shellAt swap false (9+i)
def span (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (swap:Bool) (i:Slot) :=
  width C.cumulative C.pose (station swap i)

theorem total_span (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative) (swap:Bool) :
    ∑ i,span C swap i=17 := by
  let g:=sector C.cumulative C.pose
  have a:=align.2.1 (Central.Classification.SeventeenCentral.Annular.side (origins D hb) C.frame C.cumulative.start) C.cumulative.flip C.pose
  have b : Function.Bijective (g∘station swap):=Function.Bijective.comp (⟨a,Finite.surjective_of_injective a⟩ : Function.Bijective g)
    ((by decide : ∀ s:Bool,Function.Bijective (station s)) swap)
  have eq:=(Equiv.ofBijective (g∘station swap) b).sum_comp (Central.Classification.SeventeenCentral.Annular.run C.cumulative)
  change (∑ i,span C swap i)=∑ i,Central.Classification.SeventeenCentral.Annular.run C.cumulative i at eq
  have count:=total_steps C.cumulative
  have one : (origins D hb).card=1:=by rw [E.sole];simp
  simp_rw [E.gaps,Finset.sum_add_distrib] at eq
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at eq
  omega

theorem raw_turn (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative) :
    cut C.cumulative C.pose 10=17 := by
  have eq:=total_span C E false
  let s:=station false
  have bi:Function.Bijective s:=by decide
  have tot:=(Equiv.ofBijective s bi).sum_comp (width C.cumulative C.pose)
  change (∑ i,span C false i)=∑ i,width C.cumulative C.pose i at tot
  rw [cut,←Fin.sum_univ_eq_sum_range];simpa only [Fin.cast_val_eq_self] using tot.symm.trans eq

theorem coalesced (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (j:Slot) (zero:width C.cumulative C.pose j=0) :
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (j-1)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j := by
  let q:=cut C.cumulative C.pose
  have right : q (j.val+1)=q j.val:=by
    dsimp only [q]
    rw [step,Fin.cast_val_eq_self,zero,Nat.add_zero]
  have wrap : (q ((j-1).val+1):Fin 17)=(q j.val:Fin 17):=by
    by_cases z:j=0
    · subst j
      change (q 10:Fin 17)=(q 0:Fin 17)
      have start : q 0=0:=by simp [q,cut]
      rw [show q 10=17 from raw_turn C E,start];decide
    · rw [(by decide : ∀ i:Slot,i≠0→(i-1).val+1=i.val) j z]
  simp only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner]
  change indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (q ((j-1).val+1):Fin 17))=indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (q (j.val+1):Fin 17))
  rw [wrap,right]

theorem actual_events (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative) (swap:Bool) :
    (∃ i:Slot,span C swap i=0 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (station swap i-1)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (station swap i)) ∨
    ∃ v:Finset Slot, 3≤v.card ∧ ∀ i∈v,span C swap i=1 ∧ sector C.cumulative C.pose (station swap i)≠E.marked := by
  by_cases z:∃ i,span C swap i=0
  · obtain ⟨i,hi⟩:=z;exact Or.inl ⟨i,hi,coalesced C E _ hi⟩
  let f:=span C swap
  let v:=Finset.univ.filter (fun i=>f i=1)
  have low (i):0<f i:=Nat.pos_of_ne_zero (fun h=>z ⟨i,h⟩)
  have total:∑ i,f i=17:=total_span C E swap
  have items:=Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Slot=>(2:Nat))
    (g:=fun i=>f i+(if f i=1 then 1 else 0)) (fun i _=>by have h:=low i;split <;> omega)
  have count : (∑ i : Slot,if f i=1 then 1 else 0)=v.card := by rw [show v.card=(∑ i : Slot,if f i=1 then 1 else 0) from Finset.card_filter (fun i : Slot => f i=1) Finset.univ]
  rw [Finset.sum_add_distrib,total,count] at items
  have enough : 3≤v.card:=by norm_num at items;omega
  refine Or.inr ⟨v,enough,?_⟩
  intro i mem
  have only:span C swap i=1:=(Finset.mem_filter.mp mem).2
  refine ⟨only,?_⟩
  intro eq
  change Central.Classification.SeventeenCentral.Annular.run C.cumulative (sector C.cumulative C.pose (station swap i))=1 at only
  rw [eq,E.gaps,ite_eq_left rfl] at only
  have pos:=E.limit
  omega

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
