module

public import DiskCovering.N29.Lower.B16.Ear.TenInterfaceRows
meta import DiskCovering.N29.Lower.B16.Ear.TenInterfaceRows

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed single)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def weight (W : Finset (Fin 3)) : Channel→ℚ
  | none=>ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path W (Finset.univ,0)-∑ j : Fin 3,ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path W ({j,j+1},0)
  | some (k,j)=>if k=0 then ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path W (∅,j) else if k=1 then ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path W ({j},0)
    else if k=2 then ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path W ({j},1)-ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path W ({j},0) else ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path W ({j,j+1},0)

def amountPrice (tri : Bool) (p s w : Fin 3→ℕ) (W : Finset (Fin 3)) : ℚ :=
  (∑ ch,(amount tri p s w ch:ℚ)*weight W ch)-2*DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path.rate*(3141592/1000000)*W.card

theorem expand : ∀ (o : Fin 3→Fin 3),Function.Injective o → ∀ (W : Finset (Fin 3)) (u : Kind),admissible u →
    ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path (W.image o) u=∑ ch,(marker o u ch:ℚ)*weight W ch := by
  unfold Function.Injective admissible marker weight ceilingFor pureSSS single paired triple bit
  native_decide

theorem priced (ten : P.size=10) (H : Observed D Q hb P i R) (O : Ordered H) (W : Finset (Fin 3)) :
    boundFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path (count H) (W.image (orderedKey O))=amountPrice (decide (adj H O.right O.left))
      (fun k=>moment (count H) (pureSSS · k)) (fun j=>solos H (orderedKey O j)) (fun j=>backed H (orderedKey O j)) W := by
  let c:=count H;let o:=orderedKey O
  have inj:Function.Injective o:=by
    intro a b h;fin_cases a <;> fin_cases b <;> simp [o,orderedKey,O.lm,O.lr,O.mr,O.lm.symm,O.lr.symm,O.mr.symm] at h ⊢
  have per (u : Kind) : (c u:ℚ)*ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path (W.image o) u=∑ ch,((c u*marker o u ch:ℕ):ℚ)*weight W ch:=by
    by_cases absent : c u=0
    · simp [absent]
    rw [expand o inj W u ((original ten H).role u (Nat.pos_of_ne_zero absent)),Finset.mul_sum]
    apply Finset.sum_congr rfl;intro ch _;push_cast;ring
  unfold boundFor amountPrice
  rw [Finset.card_image_of_injective _ inj]
  congr 1
  change (∑ u,(c u:ℚ)*ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path (W.image o) u)=_
  simp_rw [per];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro ch _
  rw [←Finset.sum_mul,←Nat.cast_sum]
  exact congrArg (fun k:ℕ=>(k:ℚ)*weight W ch) (all_readings ten H O ch)

def viable (z : Row) := decide (2465999357/100000000≤amountPrice z.closed z.p z.n z.w Finset.univ)
def retainedRows := finalRows.filter viable

theorem four_rows : retainedRows = [
    ⟨true,0,0,0,3,3,4,3,3,4⟩,
    ⟨true,0,0,1,3,3,3,2,3,3⟩,
    ⟨true,0,0,1,3,3,3,3,2,3⟩,
    ⟨true,0,0,1,3,3,3,3,3,2⟩] := by
  rw [retainedRows,five_rows]
  native_decide

theorem triangle {H : Observed D Q hb P i R} {O : Ordered H}
    (m : originalRow H O∈retainedRows) : adj H O.right O.left := by
  have all : ∀ z∈retainedRows,z.closed=true := by
    intro z hz;rw [four_rows] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> rfl
  exact of_decide_eq_true (all _ m)

theorem original (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (H : Observed D Q hb P i R) (O : Ordered H) (kept : originalRow H O∈finalRows) :
    originalRow H O∈retainedRows := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have lower:=Quiet.Grid.source_floor A M coarse cap one H T pos
  have up:=supply_at DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path_valid A M cap ten H (Finset.univ.image (orderedKey O)) T pos
  apply List.mem_filter.mpr
  refine ⟨kept,decide_eq_true ?_⟩
  let tri:=decide (adj H O.right O.left)
  let s:=fun j=>solos H (orderedKey O j)
  let w:=fun j=>backed H (orderedKey O j)
  let p:=fun k=>moment (count H) (pureSSS · k)
  obtain ⟨a,b,c⟩:=source_values tri p s w
  change (2465999357/100000000:ℚ)≤amountPrice tri (makeRow tri p s w).p (makeRow tri p s w).n (makeRow tri p s w).w Finset.univ
  rw [a,b,c,←priced ten H O Finset.univ]
  apply (Rat.cast_le (K:=ℝ)).1
  push_cast
  exact lower.trans up

end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path
