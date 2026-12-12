module

public import DiskCovering.N29.Lower.B17.Bridge.Paths
meta import DiskCovering.N29.Lower.B17.Bridge.Paths

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

def covered (l : Link) (j : Slot) : Prop := l.1=j ∨ l.2=dest l.1 true ∧ tip l.1=j
instance (l : Link) (j : Slot) : Decidable (covered l j) := by unfold covered;infer_instance

theorem merge_keys : ∀ (a : Slot) (t : Fin 6),t.val≤3 → ∀ T∈(window a t.val).powerset,Fits T a t →
    ∀ j : Slot,((links T).filter (fun l => covered l j)).card=if j∈span a t then 1 else 0 := by native_decide

theorem merge_turn (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) {z : Fin n} (zo : z∉positiveOwners d)
    {a : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z)) :
    mergeTurn D hb z=∑ i∈span a t,ownerTurn D hb i := by
  let S := origins D hb
  let T := ownerSlots D hb z
  let L := links T
  let g := ownerTurn D hb
  have ids := leaf_indices D hb zo small fit actual
  have counts := merge_keys a t small T (Finset.mem_powerset.mpr fit.2.2.2.1) fit
  have entry (l : Link) (m : l∈L) : K11.Classification.SeventeenEleven.Ear.Many.advance D hb l.1=∑ j : Slot,if covered l j then g j else 0 := by
    have neq := (by decide : ∀ j : Slot,tip j≠j ∧ tip j≠dest j true ∧ nextOwner (tip j)=dest j true) l.1
    have destEq := (ids l m).2
    by_cases skip : l.1∈S
    · have d : l.2=dest l.1 true := by rw [destEq];change K11.Classification.SeventeenEleven.Ear.Many.next S l.1=_;rw [K11.Classification.SeventeenEleven.Ear.Many.next,ite_eq_left skip,neq.2.2]
      have keep : (Finset.univ.filter (covered l))={l.1,tip l.1} := by ext j;simp [covered,d,eq_comm]
      change g l.1+(if l.1∈S then g (tip l.1) else 0)=_
      rw [ite_eq_left skip,←Finset.sum_filter,keep,Finset.sum_insert (by simpa using neq.1.symm),Finset.sum_singleton]
    · have d : l.2≠dest l.1 true := by rw [destEq];change K11.Classification.SeventeenEleven.Ear.Many.next S l.1≠_;rw [K11.Classification.SeventeenEleven.Ear.Many.next,ite_eq_right skip];exact neq.2.1
      have keep : (Finset.univ.filter (covered l))={l.1} := by ext j;simp [covered,d,eq_comm]
      change g l.1+(if l.1∈S then g (tip l.1) else 0)=_
      rw [ite_eq_right skip,add_zero,←Finset.sum_filter,keep,Finset.sum_singleton]
  change (∑ l∈L,K11.Classification.SeventeenEleven.Ear.Many.advance D hb l.1)=_
  rw [Finset.sum_congr rfl entry,Finset.sum_comm]
  have col (j : Slot) : (∑ l∈L,if covered l j then g j else 0)=if j∈span a t then g j else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,counts j]
    by_cases v : j∈span a t <;> simp [v]
  rw [Finset.sum_congr rfl (fun j _ => col j),←Finset.sum_filter];simp [g]

theorem intervals : ∀ a : Slot,span a 2={a,tip a} ∧ span a 3={a,tip a,tip (tip a)} ∧
    finish a 2=tip (tip a) ∧ finish a 3=tip (tip (tip a)) ∧ a≠tip a ∧
    a≠tip (tip a) ∧ tip a≠tip (tip a) := by decide

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
