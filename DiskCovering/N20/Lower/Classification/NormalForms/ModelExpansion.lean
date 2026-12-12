module

public import DiskCovering.N20.Lower.Classification.NormalForms.Model

@[expose] public section

/-! Literal indexed membership in the complete cap/fan model. Prefixes
are sums of original cap spans; the statements retain every cap triangle. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms

open DiskCovering.N20.Lower.Classification.CoreEnumeration

def rowStart (fans : FanRow) (i : ℕ) : ℕ := rowWeight (fans.take i)
def capStart (fan : Fan) (j : ℕ) : ℕ := weight (fan.take j)

@[simp] theorem rowStart_zero (fans : FanRow) : rowStart fans 0=0 := rfl
@[simp] theorem capStart_zero (fan : Fan) : capStart fan 0=0 := rfl

@[simp] theorem rowStart_cons_succ (fan : Fan) (fans : FanRow) (i : ℕ) :
    rowStart (fan::fans) (i+1)=weight fan+rowStart fans i := by
  simp [rowStart,rowWeight]

@[simp] theorem capStart_cons_succ (cap : Cap) (fan : Fan) (j : ℕ) :
    capStart (cap::fan) (j+1)=cap.removed+1+capStart fan j := by
  simp [capStart,weight]

theorem capStart_succ (fan : Fan) (j : Fin fan.length) :
    capStart fan (j.val+1)=capStart fan j.val+(fan.get j).removed+1 := by
  induction fan with
  | nil => exact Fin.elim0 j
  | cons cap fan ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [capStart,weight]
    · simpa [Nat.add_assoc] using congrArg (cap.removed+1+·) (ih j)

theorem rowStart_succ (fans : FanRow) (i : Fin fans.length) :
    rowStart fans (i.val+1)=rowStart fans i.val+weight (fans.get i) := by
  induction fans with
  | nil => exact Fin.elim0 i
  | cons fan fans ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [rowStart,rowWeight]
    · simpa [Nat.add_assoc] using congrArg (weight fan+·) (ih i)

@[simp] theorem capStart_length (fan : Fan) : capStart fan fan.length=weight fan := by
  simp [capStart]

@[simp] theorem rowStart_length (fans : FanRow) : rowStart fans fans.length=rowWeight fans := by
  simp [rowStart]

/-- Each cap keeps its BBI root and its complete BBB filling. -/
theorem capRun_mem (B owner position : ℕ) (fan : Fan) (f : Face) :
    f ∈ (capRun B owner position fan).1 ↔
      ∃ j : Fin fan.length,
        f=triangle ((position+capStart fan j.val)%B)
          ((position+capStart fan j.val+(fan.get j).removed+1)%B) owner ∨
        f ∈ outerCap B (position+capStart fan j.val) (fan.get j) := by
  induction fan generalizing position with
  | nil => simp [capRun]
  | cons cap fan ih =>
    simp only [capRun,Finset.mem_insert,Finset.mem_union,ih]
    constructor
    · rintro (hroot | hcap | ⟨j,hj⟩)
      · refine ⟨0,Or.inl ?_⟩
        simpa [capStart,weight,Nat.add_assoc] using hroot
      · refine ⟨0,Or.inr ?_⟩
        simpa [capStart,weight] using hcap
      · refine ⟨j.succ,?_⟩
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hj
    · rintro ⟨j,hj⟩
      refine Fin.cases ?_ (fun j => ?_) j hj
      · intro h
        rcases h with h | h
        · exact Or.inl (by simpa [capStart,weight,Nat.add_assoc] using h)
        · exact Or.inr (Or.inl (by simpa [capStart,weight] using h))
      · intro h
        exact Or.inr (Or.inr ⟨j,by
          simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h⟩)

/-- Every mixed guard and every complete cap patch is named by its exact
row and cap position in the original word. -/
theorem annulusRun_mem (B k index position : ℕ) (fans : FanRow) (f : Face) :
    f ∈ (annulusRun B k index position fans).1 ↔
      ∃ i : Fin fans.length,
        f=triangle ((position+rowStart fans i.val)%B)
          (B+(index+i.val+k-1)%k) (B+index+i.val) ∨
        ∃ j : Fin (fans.get i).length,
          f=triangle ((position+rowStart fans i.val+capStart (fans.get i) j.val)%B)
            ((position+rowStart fans i.val+capStart (fans.get i) j.val+
              ((fans.get i).get j).removed+1)%B) (B+index+i.val) ∨
          f ∈ outerCap B (position+rowStart fans i.val+capStart (fans.get i) j.val)
            ((fans.get i).get j) := by
  induction fans generalizing index position with
  | nil => simp [annulusRun]
  | cons fan fans ih =>
    simp only [annulusRun,Finset.mem_insert,Finset.mem_union,capRun_position,ih,capRun_mem]
    constructor
    · rintro (hguard | ⟨j,hj⟩ | ⟨i,hi⟩)
      · refine ⟨0,Or.inl ?_⟩
        simpa [rowStart,rowWeight] using hguard
      · refine ⟨0,Or.inr ⟨j,?_⟩⟩
        simpa only [List.get_cons_zero,Fin.val_zero,rowStart,List.take_zero,rowWeight,List.map_nil,List.sum_nil,Nat.add_zero] using hj
      · refine ⟨i.succ,?_⟩
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi
    · rintro ⟨i,hi⟩
      refine Fin.cases ?_ (fun i => ?_) i hi
      · intro h
        rcases h with h | ⟨j,hj⟩
        · exact Or.inl (by simpa [rowStart,rowWeight] using h)
        · exact Or.inr (Or.inl ⟨j,by simpa only [List.get_cons_zero,Fin.val_zero,rowStart,List.take_zero,rowWeight,List.map_nil,List.sum_nil,Nat.add_zero] using hj⟩)
      · intro h
        exact Or.inr (Or.inr ⟨i,by
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h⟩)

theorem model_mem (B k : ℕ) (p : Parameter) (f : Face) :
    f ∈ model B k p ↔ f ∈ shiftCore B p.core ∨
      ∃ i : Fin p.fans.length,
        f=triangle (rowStart p.fans i.val%B) (B+(i.val+k-1)%k) (B+i.val) ∨
        ∃ j : Fin (p.fans.get i).length,
          f=triangle ((rowStart p.fans i.val+capStart (p.fans.get i) j.val)%B)
            ((rowStart p.fans i.val+capStart (p.fans.get i) j.val+
              ((p.fans.get i).get j).removed+1)%B) (B+i.val) ∨
          f ∈ outerCap B (rowStart p.fans i.val+capStart (p.fans.get i) j.val)
            ((p.fans.get i).get j) := by
  simp only [model,Finset.mem_union,annulusRun_mem,zero_add,add_zero]

end DiskCovering.N20.Lower.Classification.NormalForms
