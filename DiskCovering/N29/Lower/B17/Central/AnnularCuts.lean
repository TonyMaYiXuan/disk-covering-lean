module

public import DiskCovering.N29.Lower.B17.Central.AnnularPrefix

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators Fin.NatCast
noncomputable section
def histogram (C : ℕ→ℕ) (j : ℕ) := (Finset.univ.filter (fun i : Slot => C i.val=j)).card
def beforeCount (C : ℕ→ℕ) (j : ℕ) := (Finset.univ.filter (fun i : Slot => C i.val<j)).card
theorem before_step (C : ℕ→ℕ) (j : ℕ) : beforeCount C (j+1)=beforeCount C j+histogram C j := by
  let A := Finset.univ.filter (fun i : Slot => C i.val<j)
  let B := Finset.univ.filter (fun i : Slot => C i.val=j)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i h v;exact (Finset.mem_filter.mp h).2.ne (Finset.mem_filter.mp v).2
  have both : Finset.univ.filter (fun i : Slot => C i.val<j+1)=A∪B := by
    ext i;simp [A,B];omega
  rw [beforeCount,both,Finset.card_union_of_disjoint dis]
  rfl

theorem ordinal (C : ℕ→ℕ) (mono : Monotone C) (j : ℕ) (i : Slot) : i.val<beforeCount C j ↔ C i.val<j := by
  let A := Finset.univ.filter (fun t : Slot => C t.val<j)
  by_cases yes : C i.val<j
  · have sub : (Finset.univ.filter (fun t : Slot => t.val≤ i.val))⊆A := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mono (Finset.mem_filter.mp ht).2).trans_lt yes⟩
    have h := Finset.card_le_card sub
    rw [(by decide : ∀ i:Slot,(Finset.univ.filter (fun t:Slot => t.val≤ i.val)).card=i.val+1) i] at h
    exact ⟨fun _ => yes,fun _ => h⟩
  · have sub : A⊆Finset.univ.filter (fun t : Slot => t.val< i.val) := by
      intro t ht;refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra! rev;exact yes ((mono rev).trans_lt (Finset.mem_filter.mp ht).2)
    have h := Finset.card_le_card sub
    rw [(by decide : ∀ i:Slot,(Finset.univ.filter (fun t:Slot => t.val< i.val)).card=i.val) i] at h
    exact ⟨fun wrong => (not_lt_of_ge h wrong).elim,fun wrong => (yes wrong).elim⟩

theorem sector (C : ℕ→ℕ) (mono : Monotone C) {j t : ℕ} (ht : t<histogram C j) :
    C (beforeCount C j+t)=j := by
  have hit : beforeCount C j+t<beforeCount C (j+1) := by rw [before_step];omega
  have hi : beforeCount C (j+1)≤17 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  let i : Slot := ⟨beforeCount C j+t,by omega⟩
  have up := (ordinal C mono (j+1) i).mp hit
  have lo : ¬C i.val<j := fun h => (not_lt_of_ge (show beforeCount C j≤ i.val by dsimp [i];omega)) ((ordinal C mono j i).mpr h)
  change C (beforeCount C j+t)<j+1 at up
  change ¬C (beforeCount C j+t)<j at lo
  omega

theorem change_at {S : Finset Slot} {F : Frame} (L : LocalReplay S F) (s : Slot) (endPt : cursor L s 17=10) (j : ShellSlot) :
    ∃ (k : Slot) (t : ℕ),beforeCount (cursor L s) (j.val+1)=k.val+1 ∧
      cursor L s k.val+t=j.val ∧ t<(L.word (s+k+1)).length := by
  let C := cursor L s
  let c := beforeCount C (j.val+1)
  have pos : 0<c := Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by simp [C,cursor,readSlots]⟩⟩
  have hi : c≤17 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  let k : Slot := ⟨c-1,by omega⟩
  have index : k.val+1=c := by dsimp [k];omega
  have left : C k.val<j.val+1 := (ordinal C (monotone L s) _ k).mp (by change k.val<c;omega)
  have right : j.val<C (k.val+1) := by
    by_cases last : c=17
    · rw [index,last];change j.val<cursor L s 17;rw [endPt];exact j.isLt
    · let i : Slot := ⟨c,by omega⟩
      have h : ¬C i.val<j.val+1 := by rw [←ordinal C (monotone L s)];exact not_lt.mpr le_rfl
      rw [index];change j.val<C i.val;omega
  have offset : C k.val + (j.val-C k.val)=j.val := Nat.add_sub_of_le (Nat.le_of_lt_succ left)
  refine ⟨k,j.val-C k.val,index.symm,offset,?_⟩
  change j.val<cursor L s (k.val+1) at right
  rw [advance] at right
  have key : ((k.val:ℕ):Slot)=k := Fin.ext (by simp)
  rw [key] at right
  change j.val < C k.val + (L.word (s+k+1)).length at right
  change j.val-C k.val<(L.word (s+k+1)).length
  omega


end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
