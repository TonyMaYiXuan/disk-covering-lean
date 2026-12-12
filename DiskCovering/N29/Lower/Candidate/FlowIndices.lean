module

public import DiskCovering.N29.Lower.Candidate.FlowRootRemaining
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Fintype.EquivFin
meta import DiskCovering.N29.Lower.Candidate.FlowRootRemaining

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
open DiskCovering.N29.Lower.Candidate.FlowVariance
abbrev Slot := Fin 74613

/-- All binomials looked up by the original combinatorial number system.
Large ranks do not cause repeated recursive evaluation of Nat.choose. -/
@[noinline] def chooseTable := Exact.Certificate.FiniteTable.materialize (fun (i : Fin 22) (j : Fin 7) => i.val.choose j.val)
def binom (i j : ℕ) : ℕ :=
  if h : i<22 ∧ j<7 then chooseTable.get ⟨i,h.1⟩ ⟨j,h.2⟩ else i.choose j
theorem binom_eq (i j : ℕ) : binom i j=i.choose j := by
  unfold binom
  split
  · rw [chooseTable,Exact.Certificate.FiniteTable.materialize_get]
  · rfl

def digit (last count residual : ℕ) : ℕ :=
  (List.range (last+1)).foldl (fun best n => if binom n count≤residual then n else best) 0

def digits : ℕ→ℕ→ℕ→List ℕ
  | 0, _, _ => []
  | k+1, last, residual =>
    let n := digit last (k+1) residual
    digits k (n-1) (residual-binom n (k+1)) ++ [n-k]

@[noinline] def tupleRow (j : Slot) : Array ℕ := (digits 6 21 j.val).toArray
def tuple (j : Slot) : Fin 6 → Anchor :=
  let row := tupleRow j
  fun i => ⟨(row.getD i.val 0)%17,Nat.mod_lt _ (by decide)⟩
def index (j : Slot) : CoeffIndex := tupleIndex (tuple j)
def rank (s : CoeffIndex) : ℕ :=
  ((s.val.sort (·≤·)).zipIdx.map (fun (row : Anchor×ℕ) => binom (row.2+row.1.val) (row.2+1))).sum

def addressCheck : Bool :=
  (List.finRange 74613).all (fun j => decide (rank (index j)=j.val)) &&
    (List.finRange 7).all (fun k => decide (index ⟨k.val,by omega⟩=DiskCovering.N29.Lower.Candidate.FlowBlock.blockIndex k))

/-- Exhaustive inexpensive index replay. This decision constructs no Hessian matrices. -/
theorem addresses : addressCheck=true := by native_decide

theorem rank_index (j : Slot) : rank (index j)=j.val := by
  have h := (Bool.and_eq_true_iff.mp addresses).1
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))
theorem first_seven (k : Fin 7) : index ⟨k.val,by omega⟩=DiskCovering.N29.Lower.Candidate.FlowBlock.blockIndex k := by
  have h := (Bool.and_eq_true_iff.mp addresses).2
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_finRange k))

theorem bijective : Function.Bijective index := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun i j eq => Fin.ext ?_,?_⟩
  · rw [←rank_index i,←rank_index j,eq]
  · rw [Fintype.card_fin,DiskCovering.N29.Lower.Candidate.FlowBlock.index_count]

theorem in_first (j : Slot) : index j∈DiskCovering.N29.Lower.Candidate.FlowBlock.blockSet ↔ j.val<7 := by
  constructor
  · intro h
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp h
    have same : (⟨k.val,by omega⟩ : Slot)=j := bijective.1 ((first_seven k).trans eq)
    have values : k.val = j.val := congrArg (fun s : Slot => s.val) same
    exact values ▸ k.isLt
  · intro h
    let k : Fin 7 := ⟨j.val,h⟩
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(first_seven k).symm⟩

/-- Transfer a bound at every complementary colex rank to its original coefficient. -/
theorem remaining_of_colex
    (h : ∀ j : Slot, 7 ≤ j.val → coefficientNonneg (index j)) : RemainingChecks := by
  intro s outside
  obtain ⟨j,rfl⟩ := bijective.2 s
  apply h j
  by_contra! lt
  exact outside ((in_first j).mpr lt)

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
