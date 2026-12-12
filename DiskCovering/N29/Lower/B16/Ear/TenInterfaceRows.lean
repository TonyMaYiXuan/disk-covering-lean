module

public import DiskCovering.N29.Lower.B16.Ear.TenCensusSupply
meta import DiskCovering.N29.Lower.B16.Ear.TenCensusSupply

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def interfaceCondition (r : Row) := decide (r.a+r.b+r.c=0 ∨ ∃ j : Fin 3,r.w j<r.n j)
def afterInterface:=remainder.filter interfaceCondition

theorem count_after_interface : afterInterface.length=21 := by native_decide

theorem interface_rows (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (attach : n<(positiveOwners d).card+Q.card+4) (H : Observed D Q hb P i R) (O : Ordered H) :
    originalRow H O∈afterInterface := by
  let source:=originalRow H O;let o:=orderedKey O
  have inj:Function.Injective o:=by
    intro a b h;fin_cases a <;> fin_cases b <;> simp [o,orderedKey,O.lm,O.lr,O.mr,O.lm.symm,O.lr.symm,O.mr.symm] at h ⊢
  have onto:=((Fintype.bijective_iff_injective_and_card o).mpr ⟨inj,rfl⟩).2
  have n (j : Fin 3) : source.n j=solos H (o j):=by fin_cases j <;> rfl
  have w (j : Fin 3) : source.w j=backed H (o j):=by fin_cases j <;> rfl
  apply List.mem_filter.mpr;refine ⟨actual_remaining A M coarse cap ten one H O,decide_eq_true ?_⟩
  change source.a+source.b+source.c=0 ∨ ∃ j : Fin 3,source.w j<source.n j
  by_cases some : ∃ j : Fin 3,source.w j<source.n j
  · exact Or.inr some
  have all (x : Fin 3) : solos H x=backed H x:=by
    obtain ⟨j,orig⟩:=onto x
    have up:= (moments ten H).supports x
    apply Nat.le_antisymm _ up
    apply Nat.le_of_not_gt
    intro h;exact some ⟨j,by rw [w,n,orig];exact h⟩
  have a:=pure_zero A attach ten H all 0;have b:=pure_zero A attach ten H all 1;have c:=pure_zero A attach ten H all 2
  exact Or.inl (by change moment _ (pureSSS · 0)+moment _ (pureSSS · 1)+moment _ (pureSSS · 2)=0;rw [a,b,c])
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def enough (r : Row) := decide (∀ W : Finset (Fin 3),(24645/1000:ℚ)<rowPrice r.closed r.p r.n r.w W)
def finalRows :=afterInterface.filter enough
theorem five_rows : finalRows = [
    ⟨false,0,0,0,4,2,4,4,2,4⟩,
    ⟨true,0,0,0,3,3,4,3,3,4⟩,
    ⟨true,0,0,1,3,3,3,2,3,3⟩,
    ⟨true,0,0,1,3,3,3,3,2,3⟩,
    ⟨true,0,0,1,3,3,3,3,3,2⟩] := by native_decide

theorem last_five (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (attach : n<(positiveOwners d).card+Q.card+4) (H : Observed D Q hb P i R) (O : Ordered H) :
    originalRow H O∈finalRows := by
  apply List.mem_filter.mpr
  refine ⟨interface_rows A M coarse cap ten one attach H O,decide_eq_true ?_⟩
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have floor:=Quiet.Grid.mixed_floor A M coarse cap one H T pos
  let tri:=decide (adj H O.right O.left);let p:=fun k=>moment (count H) (pureSSS · k)
  let s:=fun j=>solos H (orderedKey O j);let w:=fun j=>backed H (orderedKey O j)
  obtain ⟨a,b,c⟩:=source_values tri p s w
  intro W
  change (24645/1000:ℚ)<rowPrice tri (makeRow tri p s w).p (makeRow tri p s w).n (makeRow tri p s w).w W
  rw [a,b,c,←actual_price ten H O W]
  apply (Rat.cast_lt (K:=ℝ)).1
  push_cast
  exact floor.trans_le (supply A M cap ten H (W.image (orderedKey O)) T pos)
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
