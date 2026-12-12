module

public import DiskCovering.N29.Lower.B16.Ear.TenBondFace
meta import DiskCovering.N29.Lower.B16.Ear.TenBondFace

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed demand)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

theorem supported (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (H : Observed D Q hb P i R) (O : Ordered H)
    (closed : adj H O.right O.left) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    demand R T+(saving:ℝ)≤(boundFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path (count H) Finset.univ:ℝ) := by
  have all:=full_link H O closed
  let e:=fun f=>adjustment H f+(if f=tripleFace H then (saving:ℝ) else 0)
  have total : (∑ f∈onBlock D.labels.1 Q,e f)=(saving:ℝ) := by
    dsimp only [e]
    rw [Finset.sum_add_distrib,cancellation H all,zero_add]
    simp [Finset.sum_ite_eq',actual_triple H all]
  exact corrected DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path_valid H Finset.univ T pos e _ total
    (fun f mf=>by simpa only [e,←add_assoc] using local_bound A M cap ten H T pos mf)

def remaining (z : Row) :=
  decide (2465999357/100000000+saving≤DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.amountPrice z.closed z.p z.n z.w Finset.univ)

def lastRow : Row:=⟨true,0,0,0,3,3,4,3,3,4⟩
theorem last : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.retainedRows.filter remaining=[lastRow]:=by
  rw [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.four_rows];native_decide

theorem actual (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (H : Observed D Q hb P i R) (O : Ordered H) (kept : originalRow H O∈DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.retainedRows) :
    originalRow H O=lastRow := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have low:=Quiet.Grid.source_floor A M coarse cap one H T pos
  have up:=supported A M cap ten H O (DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.triangle kept) T pos
  have inj : Function.Injective (orderedKey O):=by
    intro a b h;fin_cases a <;> fin_cases b <;> simp [orderedKey,O.lm,O.lr,O.mr,O.lm.symm,O.lr.symm,O.mr.symm] at h ⊢
  have onto:=((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩).2
  have eq : Finset.univ.image (orderedKey O)=Finset.univ:=Finset.eq_univ_of_forall (fun j=>by
    obtain ⟨k,h⟩:=onto j;exact Finset.mem_image.mpr ⟨k,Finset.mem_univ k,h⟩)
  have sel : originalRow H O∈DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.retainedRows.filter remaining:=by
    apply List.mem_filter.mpr;refine ⟨kept,decide_eq_true ?_⟩
    let tri:=decide (adj H O.right O.left)
    let s:=fun j=>solos H (orderedKey O j)
    let w:=fun j=>backed H (orderedKey O j)
    let p:=fun k=>moment (count H) (pureSSS · k)
    obtain ⟨a,b,c⟩:=source_values tri p s w
    change (2465999357/100000000:ℚ)+saving≤DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.amountPrice tri (makeRow tri p s w).p (makeRow tri p s w).n (makeRow tri p s w).w Finset.univ
    rw [a,b,c,←DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.priced ten H O Finset.univ,eq]
    apply (Rat.cast_le (K:=ℝ)).1
    push_cast
    exact (add_le_add low (le_refl (saving:ℝ))).trans up
  rwa [last,List.mem_singleton] at sel
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond
