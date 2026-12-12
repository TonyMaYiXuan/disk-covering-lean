module

public import DiskCovering.N26.Lower.B16.K9.Domain.WordTable
meta import DiskCovering.N26.Lower.B16.K9.Domain.WordTable

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.Candidate Linked.Residual.B16NineLinked Linked.Blocks.Residual.B16NineLinked DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear Winding.Residual.B16NineWinding Winding.Blocks.Residual.B16NineWinding
open scoped BigOperators

abbrev Signature := Nat × Nat

def slot (i j : Shell) : Fin 81 := ⟨9*i.val+j.val,by omega⟩
def leftOf (t : Fin 81) : Shell := ⟨t.val/9,by omega⟩
def rightOf (t : Fin 81) : Shell := ⟨t.val%9,by omega⟩

def signature (p : Shell → Anchor) : Signature :=
  (DiskCovering.Exact.Certificate.FiniteBitset.foldUnion (Finset.univ.filter fun t : Fin 81 => p (leftOf t)=p (rightOf t))
    (fun t => 2^t.val),(Finset.univ.image p).card)

def equal (s : Signature) (i j : Shell) : Bool := s.1.testBit (slot i j).val

theorem sig_eq (p : Shell → Anchor) (i j : Shell) :
    equal (signature p) i j=decide (p i=p j) := by
  have bits : ∀u v : Fin 81,(2^u.val:Nat).testBit v.val=true ↔ u=v := by native_decide
  apply Bool.eq_iff_iff.mpr
  simp only [equal,signature,DiskCovering.Exact.Certificate.FiniteBitset.foldUnion,DiskCovering.Exact.Certificate.FiniteBitset.testBit_fold_lor,bits]
  have left : leftOf (slot i j)=i := Fin.ext (by
    change (9*i.val+j.val)/9=i.val
    have := j.isLt
    omega)
  have right : rightOf (slot i j)=j := Fin.ext (by
    change (9*i.val+j.val)%9=j.val
    have := j.isLt
    omega)
  constructor
  · rintro ⟨t,mem,rfl⟩
    exact decide_eq_true (by simpa only [left,right] using (Finset.mem_filter.mp mem).2)
  · intro yes
    exact ⟨slot i j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa only [left,right] using of_decide_eq_true yes⟩,rfl⟩

def shapeOK (s : Signature) (m : Fin 512) :=
  decide (5≤degree m ∧ degree m≤8) &&
  (List.finRange 9).all (fun i => !twoStepPocket m i ||
    !equal s (finRotate 9 i) (finRotate 9 (finRotate 9 i))) &&
  (decide (degree m>5) || (s.2!=9 &&
    (s.2!=8 || (List.finRange 9).all (fun i =>
      !equal s i (finRotate 9 i) || m.val.testBit ((finRotate 9).symm i).val ||
      m.val.testBit (finRotate 9 i).val))))

theorem shape_ok {w : List Nat} {m : Fin 512} (valid : properties w m) :
    shapeOK (signature (address w)) m=true := by
  obtain ⟨low,high,bypass,nine,shared⟩ := valid
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨low,high⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro i _
    by_cases h : twoStepPocket m i=true
    · simp only [h,Bool.not_true,Bool.false_or,sig_eq,Bool.not_eq_true']
      exact decide_eq_false (bypass i h)
    · simp [Bool.eq_false_of_not_eq_true h]
  · by_cases h : degree m>5
    · simp [h]
    · have little : degree m≤5 := by omega
      have n := nine little
      simp only [h,decide_false,Bool.false_or,Bool.and_eq_true]
      refine ⟨by simpa [signature] using n,?_⟩
      by_cases eight : (Finset.univ.image (address w)).card=8
      · apply Bool.or_eq_true_iff.mpr
        right
        apply List.all_eq_true.mpr
        intro i _
        rw [sig_eq]
        by_cases e : address w i=address w (finRotate 9 i)
        · by_cases left : m.val.testBit ((finRotate 9).symm i).val=true
          · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr left)))
          · have right : m.val.testBit (finRotate 9 i).val=true := by
              by_contra bad
              exact shared little eight i e (Bool.eq_false_of_not_eq_true left) (Bool.eq_false_of_not_eq_true bad)
            exact Bool.or_eq_true_iff.mpr (.inr right)
        · have unequal : (!decide (address w i=address w (finRotate 9 i)))=true := by
            simp only [Bool.not_eq_true',decide_eq_false e]
          exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl unequal)))
      · simp [signature,eight]

def matchSig (s : Signature) (m : Fin 512) (r : Role) : Bool :=
  (r.spokes==m) &&
  ((List.finRange 9).all (fun i => equal s (finRotate 9 (r.rep i)) (finRotate 9 i)) &&
   r.reps.all fun i => r.reps.all fun j => !equal s (finRotate 9 i) (finRotate 9 j) || decide (i=j))

theorem sig_match (p : Shell → Anchor) (m : Fin 512) (r : Role)
    (hit : matchSig (signature p) m r=true) : roleMatches m p r=true := by
  obtain ⟨sp,eqs⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp eqs
  refine Bool.and_eq_true_iff.mpr ⟨sp,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply List.all_eq_true.mpr
    intro i hi
    exact beq_iff_eq.mpr (of_decide_eq_true (by simpa only [sig_eq] using List.all_eq_true.mp first i hi))
  · apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    apply decide_eq_true
    intro e
    have h := List.all_eq_true.mp (List.all_eq_true.mp second i hi) j hj
    simpa only [sig_eq,e,decide_true,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

def roleRule (s : Signature) (m : Fin 512) (r : Nat) : Bool :=
  if r=0 then true else if r=1 then !shapeOK s m else
    (packets.toArray[r-2]?).any (fun p => matchSig s m p.role)

structure RoleBook where
  sig : Signature
  hints : Array Nat

def RoleBook.paid (t : RoleBook) := t.hints.size==512 && (List.finRange 512).all fun m =>
  (t.hints[m.val]?).any (roleRule t.sig m)

def RoleBook.live (t : RoleBook) := (List.finRange 512).filter fun m => t.hints[m.val]?==some 0

theorem RoleBook.contains {t : RoleBook} (ok : t.paid=true) {w : List Nat} {m : Fin 512}
    (same : t.sig=signature (address w)) (valid : properties w m)
    (excluded : ∀p∈packets,roleMatches m (address w) p.role≠true) : m∈t.live := by
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 m (List.mem_finRange _)
  cases atM : t.hints[m.val]? with
  | none => simp [atM] at pass
  | some q =>
    have row : roleRule t.sig m q=true := by simpa only [atM,Option.any_some] using pass
    cases q with
    | zero => simp [RoleBook.live,atM]
    | succ q =>
      cases q with
      | zero =>
        simp [roleRule,same,shape_ok valid] at row
      | succ q =>
        cases found : packets.toArray[q]? with
        | none => simp [roleRule,found] at row
        | some p =>
          have hit : matchSig t.sig m p.role=true := by simpa [roleRule,found] using row
          rw [same] at hit
          exact False.elim (excluded p (List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using found))
            (sig_match _ _ _ hit))

open Exact.Certificate.CompactStream
def readRoles : Reader RoleBook := fun s => do
  let (rel,s) ← readNat s
  let (distinct,s) ← readNat s
  let (hints,s) ← readList readNat s
  return (⟨(rel,distinct),hints.toArray⟩,s)

def roleTables (p : Payload) := (parse p (readList readRoles)).getD []

end DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
