module

public import DiskCovering.N29.Lower.B17.ThreeEarsPrice
meta import DiskCovering.N29.Lower.B17.ThreeEarsPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped BigOperators

def next (S : Finset Slot) (i : Slot) := if i∈S then i+2 else i+1
def walk (S : Finset Slot) (a : Slot) : ℕ→Slot
  | 0 => a
  | k+1 => next S (walk S a k)
def tile (S : Finset Slot) (i : Slot) : Finset Slot := if i∈S then {i,i+1} else {i}
def marked (S : Finset Slot) (a : Slot) :=
  (Finset.univ : Finset (Fin 14)).filter (fun k => walk S a k.val∈S)
def remains (S : Finset Slot) (a : Slot) (k : Fin 15) : Fin 4 :=
  ⟨((marked S a).filter (fun j => k.val≤j.val)).card%4,Nat.mod_lt _ (by decide)⟩
def schedule (S : Finset Slot) (a : Slot) : Prop :=
  walk S a 14=a ∧ Function.Injective (fun j : Fin 14 => walk S a j.val) ∧
  (marked S a).image (fun j => walk S a j.val)=S ∧
  (∀ i : Slot,((Finset.univ : Finset (Fin 14)).filter (fun j => i∈tile S (walk S a j.val))).card=1) ∧
  remains S a 0=3 ∧ remains S a 14=0 ∧
  ∀ j : Fin 14,legal j (decide (walk S a j.val∈S)) (remains S a j.castSucc) (remains S a j.succ)
instance (S a) : Decidable (schedule S a) := by unfold schedule;infer_instance
theorem schedules : ∀ S∈(Finset.univ : Finset Slot).powersetCard 3,
    (∀ i∈S,i+1∉S) → ∃ a,schedule S a := by native_decide

theorem tile_sum {S a} (good : schedule S a) (f : Slot→ℝ) :
    (∑ j : Fin 14,∑ i∈tile S (walk S a j.val),f i)=∑ i,f i := by
  classical
  let parts := fun j : Fin 14 => tile S (walk S a j.val)
  have row (j : Fin 14) : (∑ i∈parts j,f i)=∑ i : Slot,if i∈parts j then f i else 0 := by
    rw [←Finset.sum_filter];simp
  change (∑ j,∑ i∈parts j,f i)=_
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw [←Finset.sum_filter,Finset.sum_const,show (Finset.univ.filter fun j : Fin 14 => i∈parts j).card=1 from good.2.2.2.1 i,one_nsmul]

theorem marked_sum {S a} (good : schedule S a) (f : Slot→ℝ) :
    (∑ j : Fin 14,if walk S a j.val∈S then f (walk S a j.val) else 0)=∑ i∈S,f i := by
  classical
  rw [←Finset.sum_filter]
  change (∑ j∈marked S a,f (walk S a j.val))=_
  conv_rhs => rw [←good.2.2.1,Finset.sum_image good.2.1.injOn]

end DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars
