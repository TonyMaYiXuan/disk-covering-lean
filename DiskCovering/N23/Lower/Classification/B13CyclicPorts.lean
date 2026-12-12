module

public import DiskCovering.N23.Lower.Classification.B13CyclicWords
meta import DiskCovering.N23.Lower.Classification.B13CyclicWords

@[expose] public section

/-! A cyclic word fixes the physical outer labels once its first owner
and its direction are fixed.  The port induction is performed on the
same thirteen-cycle and includes the reflected endpoint convention. -/
namespace DiskCovering.N23.Lower.Classification.B13CyclicWords

open DiskCovering.N23.Lower.Geometry.B13RingPrice
open scoped BigOperators

def next13 (r : Bool) : Equiv.Perm (Fin 13) :=
  if r then (finRotate 13).symm else finRotate 13

structure Ports (p : UniquePosition) (r : Bool) where
  owner : ∀ i : Fin 8, Fin (fan p i+1) → Fin 13
  step : ∀ i (k : Fin (fan p i)), owner i k.succ=next13 r (owner i k.castSucc)
  join : ∀ i,owner (finRotate 8 i) 0=owner i (Fin.last (fan p i))

namespace Ports
variable {p : UniquePosition} {r : Bool} (P : Ports p r)

theorem owner_iterate (i : Fin 8) (k : Fin (fan p i+1)) :
    P.owner i k=(next13 r)^[k.val] (P.owner i 0) := by
  refine Fin.induction ?_ ?_ k
  · rfl
  · intro j ih
    rw [P.step,ih]
    simp only [Fin.val_succ,Fin.val_castSucc,Function.iterate_succ_apply']

theorem start_prefix (i : Fin 8) :
    P.owner i 0=(next13 r)^[«prefix» p i] (P.owner 0 0) := by
  refine Fin.induction ?_ ?_ i
  · rw [prefix_zero]
    rfl
  · intro j ih
    have hj : finRotate 8 j.castSucc=j.succ := by
      fin_cases j <;> decide
    rw [← hj,P.join,P.owner_iterate,ih,← Function.iterate_add_apply]
    rw [hj,prefix_step,Fin.val_last,Nat.add_comm]

theorem owner_prefix (i : Fin 8) (k : Fin (fan p i+1)) :
    P.owner i k=(next13 r)^[«prefix» p i+k.val] (P.owner 0 0) := by
  rw [P.owner_iterate,P.start_prefix,← Function.iterate_add_apply]
  congr 1
  omega

private theorem iterate_as_map (r : Bool) (s : Fin 13) (k : Fin 14) :
    (next13 r)^[k.val] s=map13 s r ⟨k.val%13,Nat.mod_lt _ (by decide)⟩ := by
  have h : ∀ r : Bool, ∀ s : Fin 13, ∀ k : Fin 14,
      (next13 r)^[k.val] s=map13 s r ⟨k.val%13,Nat.mod_lt _ (by decide)⟩ := by
    native_decide
  exact h r s k

private theorem port_bound (i : Fin 8) (k : Fin (fan p i+1)) :
    «prefix» p i+k.val<14 := by
  cases p <;> fin_cases i <;> fin_cases k <;> decide

noncomputable def labels : Equiv.Perm (Fin 13) := outerEquiv (P.owner 0 0) r

theorem owner_labels (i : Fin 8) (k : Fin (fan p i+1)) :
    P.owner i k=P.labels ⟨(«prefix» p i+k.val)%13,Nat.mod_lt _ (by decide)⟩ := by
  rw [P.owner_prefix,iterate_as_map r (P.owner 0 0) ⟨_,port_bound (p := p) i k⟩]
  rfl

theorem labels_next (i : Fin 13) :
    P.labels (finRotate 13 i)=
      if r then (finRotate 13).symm (P.labels i) else finRotate 13 (P.labels i) :=
  map13_next (P.owner 0 0) r i

theorem middle_labels (i : Fin 8) (hi : fan p i=2) :
    P.owner i ⟨1,by rw [hi];decide⟩=P.labels (middleIndex p i) := by
  exact P.owner_labels i _

theorem special_first : P.owner (uniqueIndex p) 0=P.labels p.special := by
  rw [P.owner_labels,prefix_special]
  congr 1
  apply Fin.ext
  simp only [Fin.val_zero,add_zero,Nat.mod_eq_of_lt p.special.isLt]

theorem special_last :
    P.owner (uniqueIndex p) (Fin.last (fan p (uniqueIndex p)))=
      P.labels (finRotate 13 p.special) := by
  rw [P.owner_labels,prefix_special,fan_unique]
  congr 1
  apply Fin.ext
  exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val p.special).symm

end Ports
end DiskCovering.N23.Lower.Classification.B13CyclicWords
