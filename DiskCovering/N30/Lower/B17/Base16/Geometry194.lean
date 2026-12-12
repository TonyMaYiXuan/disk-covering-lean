module

public import DiskCovering.N30.Lower.B17.Base16.Geometry193
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell charged)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m}
variable (R : Ring D a x) (hb : D.B=16)
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false

include hb in
theorem triplet_price (ends : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far.atEnds R) {i : ℕ} (lo : i<R.K) (other : i≠4)
    (fee : W[i]! = 3) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W i=3 ∨ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W i=13:=by
  have cut:=ends (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false i) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.off_mark R false lo other) ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.slot_eq R false lo).symm.trans fee)
  have pay (k : ℕ) (small : k<16) (eq : R.base (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false i)=path D a k) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W i=k:=by
    have phase:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.begin_phase R false hb lo.le
    change (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W i:Fin 16)=Fin.cast hb (R.base (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false i))-Fin.cast hb a at phase
    rw [eq,SixRing.Bank.owner_phase] at phase
    have same : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W i:Fin 16)=(k:Fin 16):=by rw [phase];abel
    have vv:=congrArg Fin.val same
    change (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W i)%16=k%16 at vv
    have lt16 : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W i<16:=Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt lt16,Nat.mod_eq_of_lt small] at vv
    exact vv
  exact cut.imp (pay 3 (by decide)) (pay 13 (by decide))

include hb in
theorem genuine (ends : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far.atEnds R) : report W=true:=by
  let q:=(((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false).take) 4).sum
  have sz : ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false).length)=R.K:=List.length_ofFn
  have mass : ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false).sum)=16:=by rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits,List.sum_ofFn,(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.tour R false).sum_comp,R.mass]
  have width (a : ℕ) (h : a∈W) : a≤3:=by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    exact R.width _
  have bound : q<13:=by
    have fee:=List.sum_le_length_nsmul (((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false).take) 4) 3 (fun d hd=>width d (List.mem_of_mem_take hd))
    simp only [nsmul_eq_mul] at fee
    dsimp only [q]
    exact Nat.lt_of_le_of_lt (fee.trans (Nat.mul_le_mul_right 3 (List.length_take_le 4 W))) (by decide)
  have legal (j : ℕ) (hj : j<((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false).length)) : W[j]!∈digitsAt q (0+j) (0+(((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false).take) j).sum):=by
    have lt : j<R.K:=sz ▸ hj
    have wj:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.slot_eq R false lt
    have cap : W[j]!≤3:=by rw [wj];exact R.width _
    simp only [Nat.zero_add]
    by_cases isMark : j=4
    · subst j
      simp only [digitsAt,q,ite_true,List.mem_singleton,wj,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.mark_index,R.center]
    · rw [digitsAt,ite_eq_right isMark]
      change W[j]!∈(if DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W j=3 ∨ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.startAt W j=13 then [0,1,2,3] else [0,1,2])
      split
      · simp only [List.mem_cons,List.not_mem_nil,or_false];omega
      · rename_i missing
        have cut : W[j]!≠3:=fun e=>missing (triplet_price R hb ends lt isMark e)
        simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have orig:=represented W q 0 0 (by simpa using mass) legal
  have sizes:=R.size
  have all : acceptedAt ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false).length)=true:=by
    rw [sz]
    rcases (show R.K=10 ∨ R.K=11 ∨ R.K=12 by omega) with k|k|k
    · simpa only [k] using ten
    · simpa only [k] using eleven
    · simpa only [k] using twelve
  exact List.all_eq_true.mp (List.all_eq_true.mp all q (List.mem_range.mpr bound)) W orig

theorem one_of_solo (yes : solo W=true) (s : Fin R.K) (off : s≠R.mark) : R.count s≤2:=by
  obtain ⟨j,eq⟩:=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.tour R false).surjective s
  have idx : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false j.val=s:=(congrArg (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.tour R false) (Fin.ext (Nat.mod_eq_of_lt j.isLt))).trans eq
  have hj : j.val<((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R false).length):=by simpa only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits,List.length_ofFn] using j.isLt
  have y:=of_decide_eq_true (List.all_eq_true.mp yes j.val (List.mem_range.mpr hj))
  rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.slot_eq R false j.isLt,idx] at y
  exact y.resolve_left (fun t=>off (by simp only [←idx,t,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.mark_index]))

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}

theorem reject_full (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    {C : MinimumCell M w} {h : C.band=.six} (two : C.inside=2) (H : FullReadings M C h) (rev : Bool) (i : Fin 26) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev≠key i:=by
  intro eq
  obtain ⟨K,_⟩:=H.roots rev
  have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  have paid:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.charged M H.rim K hb hn hB S A two H.filling H.legs
  rw [eq,key_eq] at paid
  exact Eight.TwoSite.rejectFor _ (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M H.rim K hb) (optimalRadius M.count)
    (by linarith only [M.above_fifth]) (radius_bound M).le _ (ordinary_checked i) paid
    (chart_floor M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.interiorPoints M H.rim K))

def Fork (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
    ∃H : FullReadings M C h,∃dir : Bool,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords ∨ twoZero (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir)

theorem original_fork (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) : Fork M w:=by
  intro C h two
  obtain ⟨H,ok⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.survivors M hn hB S A C h two
  refine ⟨H,?_⟩
  have select:=genuine H.rim (M.trace_initial.symm ▸ hB) H.starts
  rcases Bool.or_eq_true_iff.mp select with first|back
  · rcases Bool.or_eq_true_iff.mp first with single|near
    · obtain ⟨dir,seen⟩:=Windows.Domain.residual H.rim ok (one_of_solo H.rim single)
      obtain ⟨T⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.sides M H.rim (rev:=dir)
      rcases DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.listed seen (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.ear M H.rim T) with done|⟨i,labels⟩
      · exact ⟨dir,Or.inl done⟩
      · obtain ⟨K,_⟩:=H.roots dir
        exact (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.excludes M H.rim K (M.trace_initial.symm ▸ hB) T hn hB S A two H.filling H.legs i labels).elim
    · exact ⟨false,Or.inr (routed near (ok false) (reject_full M hn hB S A two H false))⟩
  · rw [Windows.Domain.reverse_digits] at back
    exact ⟨true,Or.inr (routed back (ok true) (reject_full M hn hB S A two H true))⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs
end
