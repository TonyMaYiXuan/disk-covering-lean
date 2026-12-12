module

public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.Part00
meta import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.Part00
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.Part01
meta import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.Part01
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.Part02
meta import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.Part02
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.Part03
meta import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.Part03

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
open DiskCovering.N30.Lower.B18.K9.Shell.Unequal.ChoiceBank.B18Actual.NineUnequal
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile
open scoped BigOperators

theorem chooseBlock (a b : Fin 5) : ∃ choices,block a b choices=true := by
  fin_cases a <;> fin_cases b
  · exact ⟨_,paid0_0⟩
  · exact ⟨_,paid0_1⟩
  · exact ⟨_,paid0_2⟩
  · exact ⟨_,paid0_3⟩
  · exact ⟨_,paid0_4⟩
  · exact ⟨_,paid1_0⟩
  · exact ⟨_,paid1_1⟩
  · exact ⟨_,paid1_2⟩
  · exact ⟨_,paid1_3⟩
  · exact ⟨_,paid1_4⟩
  · exact ⟨_,paid2_0⟩
  · exact ⟨_,paid2_1⟩
  · exact ⟨_,paid2_2⟩
  · exact ⟨_,paid2_3⟩
  · exact ⟨_,paid2_4⟩
  · exact ⟨_,paid3_0⟩
  · exact ⟨_,paid3_1⟩
  · exact ⟨_,paid3_2⟩
  · exact ⟨_,paid3_3⟩
  · exact ⟨_,paid3_4⟩
  · exact ⟨_,paid4_0⟩
  · exact ⟨_,paid4_1⟩
  · exact ⟨_,paid4_2⟩
  · exact ⟨_,paid4_3⟩
  · exact ⟨_,paid4_4⟩

/-- All certified choices are found using the physical receiver word and its own ear offset. -/
theorem forbidden {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (k : Input) (A : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (physicalRows k)) (size : k.digits.length=9)
    (sum : k.digits.sum=18) (max : ∀j∈k.digits,j≤4) (mark : k.mark≤9)
    (slot : k.mark=0 → k.offset=0) (fit : k.mark≠0 → k.offset+2≤k.digits.getD (k.mark-1) 0)
    (allowed : admissible k=true) : False := by
  obtain ⟨a,b,member⟩:=original_member k size sum max mark slot fit allowed
  obtain ⟨ids,ok⟩:=chooseBlock a b
  obtain ⟨p,good⟩:=lookup book _ ids ok k member
  exact original k A p good

noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)
    (T : Marking M P hk 2 3)

def measured (binding : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) : Input :=
  ⟨List.ofFn (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole), binding.mark,if binding.mark=0 then 0 else binding.offset⟩

include hb in
/-- In the original 2+3+4 marking with at most one ear, the measured word
and measured cut lie outside the complete 54,682-member unequal-fan price grammar. -/
theorem excluded_admitted (hm : M.diagram.m=30) (few : ears M.diagram≤1) (binding : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding)
    (large : binding.mark≤9) (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole binding)
    (cutOK : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut binding (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole))
    (grammar : admissible (measured M P hk whole T binding)=true) : False := by
  let k:=measured M P hk whole T binding
  have read (i : Fin 9) : width k i=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i:=by
    simp only [width,k,measured,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some,Fin.eta]
  have trueJ : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole (cut k):=by
    intro i j
    rw [jumps]
    by_cases no : binding.mark=0
    · simp [cut,k,measured,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral,no]
    · simp [cut,k,measured,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral,no]
  let A:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.original_table T whole hb (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) few (cut k) rfl rfl trueJ
  have table : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table M.diagram hb (physicalRows k):=by
    simpa only [physicalRows,funext read] using A
  apply forbidden k table (by simp [k,measured]) (by
    dsimp [k,measured]; rw [List.sum_ofFn]; exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few)
  · intro v mem
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
    exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cap T whole hm hb few i
  · exact large
  · intro no;change binding.mark=0 at no;simp [k,measured,no]
  · intro yes
    have marked : binding.mark≠0:=yes
    let i : Fin 9:=⟨binding.mark-1,by omega⟩
    have c : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.cutAt binding i=some binding.offset:=by
      unfold DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.cutAt
      exact ite_eq_left (show binding.mark=i.val+1 by dsimp [i];omega)
    have originalSlot:=cutOK i binding.offset c
    have eq:=read i
    simpa [width,k,measured,marked,i] using originalSlot.trans_eq eq.symm
  · exact grammar

include hb in
theorem necessary (hm : M.diagram.m=30) (few : ears M.diagram≤1) :
    ∃ b,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole b ∧ DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut b (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) ∧
      admissible (measured M P hk whole T b)=false := by
  obtain ⟨b,_,_,lim,real,good⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.physical_cut_valid T whole few
  refine ⟨b,real,good,?_⟩
  cases h : admissible (measured M P hk whole T b) with
  | false=>rfl
  | true=>exact False.elim (excluded_admitted M P hk whole hb T hm few b lim real good h)

end
end DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
