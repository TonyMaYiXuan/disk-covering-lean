module

public import DiskCovering.N29.Lower.B16.WideTour

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths
open Geometry.Basic (length)
open scoped BigOperators Classical Fin.NatCast
variable {m : ℕ} [NeZero m]

def cursor {T : Frame m} (L : Local T) (s : O) (n : ℕ) := (readSlots s L.tokens n).length
def histogram (C : ℕ→ℕ) (j : ℕ) := (Finset.univ.filter (fun i : O => C i.val=j)).card
def before (C : ℕ→ℕ) (j : ℕ) := (Finset.univ.filter (fun i : O => C i.val<j)).card
theorem before_step (C : ℕ→ℕ) (j : ℕ) : before C (j+1)=before C j+histogram C j := by
  let A := Finset.univ.filter (fun i : O => C i.val<j)
  let B := Finset.univ.filter (fun i : O => C i.val=j)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i h v;exact (Finset.mem_filter.mp h).2.ne (Finset.mem_filter.mp v).2
  have both : Finset.univ.filter (fun i : O => C i.val<j+1)=A∪B := by
    ext i;simp [A,B];omega
  rw [before,both,Finset.card_union_of_disjoint dis]
  rfl

theorem advance {T : Frame m} (L : Local T) (s : O) (i : ℕ) :
    cursor L s (i+1)=cursor L s i+(L.tokens (s+(i:O)+1)).length := by simp [cursor,readSlots]
theorem monotone {T : Frame m} (L : Local T) (s : O) : Monotone (cursor L s) := by
  apply monotone_nat_of_le_succ
  intro i;rw [advance];omega
theorem extend {T : Frame m} (L : Local T) (s : O) (i n : ℕ) :
    ∃ t,readSlots s L.tokens (i+n)=readSlots s L.tokens i++t := by
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨t,eq⟩ := ih
    exact ⟨t++L.tokens (s+((i+n:ℕ):O)+1),by rw [Nat.add_succ,readSlots,eq,List.append_assoc]⟩

theorem ordinal (C : ℕ→ℕ) (mono : Monotone C) (j : ℕ) (i : O) : i.val<before C j ↔ C i.val<j := by
  let A := Finset.univ.filter (fun t : O => C t.val<j)
  by_cases yes : C i.val<j
  · have sub : (Finset.univ.filter (fun t : O => t.val≤ i.val))⊆A := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mono (Finset.mem_filter.mp ht).2).trans_lt yes⟩
    have h := Finset.card_le_card sub
    rw [(by decide : ∀ i:O,(Finset.univ.filter (fun t:O => t.val≤ i.val)).card=i.val+1) i] at h
    exact ⟨fun _ => yes,fun _ => h⟩
  · have sub : A⊆Finset.univ.filter (fun t : O => t.val< i.val) := by
      intro t ht;refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra! rev;exact yes ((mono rev).trans_lt (Finset.mem_filter.mp ht).2)
    have h := Finset.card_le_card sub
    rw [(by decide : ∀ i:O,(Finset.univ.filter (fun t:O => t.val< i.val)).card=i.val) i] at h
    exact ⟨fun wrong => (not_lt_of_ge h wrong).elim,fun wrong => (yes wrong).elim⟩

theorem sector (C : ℕ→ℕ) (mono : Monotone C) {j t : ℕ} (ht : t<histogram C j) :
    C (before C j+t)=j := by
  have hit : before C j+t<before C (j+1) := by rw [before_step];omega
  have hi : before C (j+1)≤16 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  let i : O := ⟨before C j+t,by omega⟩
  have up := (ordinal C mono (j+1) i).mp hit
  have lo : ¬C i.val<j := fun h => (not_lt_of_ge (show before C j≤ i.val by dsimp [i];omega)) ((ordinal C mono j i).mpr h)
  change C (before C j+t)<j+1 at up
  change ¬C (before C j+t)<j at lo
  omega

theorem change_at {T : Frame m} (L : Local T) (s : O) (endPt : cursor L s 16=m) (j : Fin m) :
    ∃ (k : O) (t : ℕ),before (cursor L s) (j.val+1)=k.val+1 ∧
      cursor L s k.val+t=j.val ∧ t<(L.tokens (s+k+1)).length := by
  let C := cursor L s
  let c := before C (j.val+1)
  have pos : 0<c := Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by simp [C,cursor,readSlots]⟩⟩
  have hi : c≤16 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  let k : O := ⟨c-1,by omega⟩
  have index : k.val+1=c := by dsimp [k];omega
  have left : C k.val<j.val+1 := (ordinal C (monotone L s) _ k).mp (by change k.val<c;omega)
  have right : j.val<C (k.val+1) := by
    by_cases last : c=16
    · rw [index,last];change j.val<cursor L s 16;rw [endPt];exact j.isLt
    · let i : O := ⟨c,by omega⟩
      have h : ¬C i.val<j.val+1 := by rw [←ordinal C (monotone L s)];exact not_lt.mpr le_rfl
      rw [index];change j.val<C i.val;omega
  change C k.val<j.val+1 at left
  refine ⟨k,j.val-C k.val,index.symm,?_ ,?_⟩
  · change C k.val+(j.val-C k.val)=j.val
    omega
  change j.val<cursor L s (k.val+1) at right
  rw [advance] at right
  have key : ((k.val:ℕ):O)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [key] at right
  change j.val<C k.val+(L.tokens (s+k+1)).length at right
  change j.val-C k.val<(L.tokens (s+k+1)).length
  omega

end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths
