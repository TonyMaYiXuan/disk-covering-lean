module

public import DiskCovering.N29.Lower.B16.Leaf.Reading

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators Fin.NatCast
noncomputable section

def before (g : Run→ℕ) (m : ℕ) := ∑ j∈Finset.range m,g (pos j)
def «prefix» (T : Frame) (L : LocalReplay T) (m : ℕ) := Finset.univ.filter (fun i : Slot => cursor T L i.val<m)

private theorem advance (T : Frame) (L : LocalReplay T) (i : ℕ) :
    cursor T L (i+1)=cursor T L i+(L.word (T.first+(i:Slot)+1)).length := by
  simp [cursor,prefixWalk,readSlots]
theorem monotone (T : Frame) (L : LocalReplay T) : Monotone (cursor T L) := by
  apply monotone_nat_of_le_succ
  intro k;rw [advance];omega
private theorem proper (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b) (i : Slot) :
    cursor T L i.val<11 := by
  have cut := advance T L 15
  have endPt : T.first+(15:Slot)+1=T.first := (by decide : ∀ i:Slot,i+15+1=i) _
  change cursor T L 16=cursor T L 15+(L.word (T.first+15+1)).length at cut
  rw [R.total,endPt] at cut
  have pos : (L.word T.first).count 9=1 := by rw [L.bridgeCount];simp [bridgeAt]
  have bound := List.count_le_length (a:=9) (l:=L.word T.first)
  have low := monotone T L (show i.val≤15 by omega)
  omega

private theorem fiber (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b) (m : Run) :
    word T L (pos m.val)=(Finset.univ.filter (fun i : Slot => cursor T L i.val=m.val)).card := by
  unfold word
  congr 1;ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change pos (cursor T L i.val)=pos m.val ↔ cursor T L i.val=m.val
  have e : ∀ k j : Run,pos k.val=pos j.val ↔ k=j := by decide
  let k : Run := ⟨cursor T L i.val,proper T L R i⟩
  exact (e k m).trans ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

theorem boundary_count (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b) (m : ℕ) (small : m≤11) :
    before (word T L) m=(«prefix» T L m).card := by
  induction m with
  | zero => simp [before,«prefix»]
  | succ m ih =>
    rw [before,Finset.sum_range_succ,show (∑ j∈Finset.range m,word T L (pos j))=before (word T L) m from rfl,
      ih (by omega),fiber T L R ⟨m,by omega⟩]
    let A := «prefix» T L m
    let B := Finset.univ.filter (fun i : Slot => cursor T L i.val=m)
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro i hi hj;have h := (Finset.mem_filter.mp hi).2;have e := (Finset.mem_filter.mp hj).2
      change cursor T L i.val<m at h
      change cursor T L i.val=m at e
      omega
    have joint : «prefix» T L (m+1)=A∪B := by
      ext i;simp [A,B,«prefix»];omega
    rw [joint,Finset.card_union_of_disjoint dis]

private theorem ordinal (T : Frame) (L : LocalReplay T) (t : ℕ) (k : Slot) :
    k.val<(«prefix» T L t).card ↔ cursor T L k.val<t := by
  let F := «prefix» T L t
  by_cases yes : cursor T L k.val<t
  · have sub : (Finset.univ.filter (fun i:Slot => i.val≤k.val))⊆F := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(monotone T L (Finset.mem_filter.mp hi).2).trans_lt yes⟩
    have h := Finset.card_le_card sub
    rw [(by decide : ∀ i:Slot,(Finset.univ.filter (fun j:Slot => j.val≤ i.val)).card=i.val+1) k] at h
    exact ⟨fun _ => yes,fun _ => h⟩
  · have sub : F⊆Finset.univ.filter (fun i:Slot => i.val<k.val) := by
      intro i hi;apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
      by_contra! le
      have h := (Finset.mem_filter.mp hi).2
      exact yes ((monotone T L le).trans_lt h)
    have h := Finset.card_le_card sub
    rw [(by decide : ∀ i:Slot,(Finset.univ.filter (fun j:Slot => j.val< i.val)).card=i.val) k] at h
    exact ⟨fun contra => (not_lt_of_ge h contra).elim,fun contra => (yes contra).elim⟩

/-- Every SOO side assigned by the eleven run lengths has its original sector label;
all zero-length runs remain in the same support order. -/
theorem locate_side (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b) (k : Slot) (m : Run) :
    before (word T L) m.val≤k.val ∧ k.val<before (word T L) (m.val+1) ↔ cursor T L k.val=m.val := by
  rw [boundary_count T L R _ (by omega),boundary_count T L R _ (by omega),
    ←not_lt,ordinal,ordinal];omega

/-- The owner between successive original runs is the unique slot whose local
SSO or bridge turn contains this exact transition, including the cyclic terminal. -/
theorem locate_transition (T : Frame) (L : LocalReplay T) {b : Bool} (R : Reading T L b) (m : Run) :
    ∃ (k : Slot) (j : ℕ),before (word T L) (m.val+1)=k.val+1 ∧
      cursor T L k.val+j=m.val ∧ j<(L.word (origin T k+1)).length := by
  let c := before (word T L) (m.val+1)
  have count : c=(«prefix» T L (m.val+1)).card := boundary_count T L R _ (by omega)
  have lo : 0<c := by
    rw [count];apply Finset.card_pos.mpr;exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [cursor,prefixWalk,readSlots]⟩⟩
  have hi : c≤16 := by rw [count];exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  let k : Slot := ⟨c-1,by omega⟩
  have index : k.val+1=c := by dsimp [k];omega
  have left : cursor T L k.val<m.val+1 := (ordinal _ _ _ _).mp (by rw [←count];omega)
  have right : m.val<cursor T L (k.val+1) := by
    by_cases last : c=16
    · rw [index,last,R.total];omega
    · let s : Slot := ⟨c,by omega⟩
      have h : ¬cursor T L s.val<m.val+1 := by rw [←ordinal,←count];exact not_lt.mpr le_rfl
      rw [index];change m.val<cursor T L s.val;omega
  refine ⟨k,m.val-cursor T L k.val,index.symm,by omega,?_⟩
  rw [advance] at right
  have key : ((k.val:ℕ):Slot)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [key] at right
  change m.val-cursor T L k.val<(L.word (T.first+k+1)).length
  omega

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
