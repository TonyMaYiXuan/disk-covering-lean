module

public import DiskCovering.N30.Lower.B17.Base16.Geometry196
meta import DiskCovering.N30.Lower.B17.Base16.Geometry196
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs.Chain
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell charged)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable (T : Three M R rev)
local notation "z" => place M R K hb T
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
local notation "r₀" => optimalRadius M.count

theorem fourteen (hn : M.diagram.m=30) (sub : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch W outside=true) :
    Fits z r₀ (cut (outside++core)):=by
  obtain ⟨ls,withinSet,card,size,tally⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.panel_records M R K hb outside sub
  let cs:=List.ofFn T.face
  have csSet : cs.toFinset=Finset.univ.image T.face:=by
    ext t
    simp only [cs,List.mem_toFinset,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]
  have csCard : cs.toFinset.card=3:=by rw [csSet,Finset.card_image_of_injective _ T.distinct,Finset.card_univ,Fintype.card_fin]
  have dis : Disjoint ls.toFinset cs.toFinset:=by
    apply Finset.disjoint_left.mpr
    intro e he mem
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp (List.mem_toFinset.mp mem)
    exact T.inner i (withinSet he)
  have paidCard : (ls++cs).toFinset.card=(outside++core).length:=by
    rw [List.toFinset_append,Finset.card_union_of_disjoint dis,card,csCard,List.length_append];rfl
  have unique : (ls++cs).toFinset.card=(ls++cs).length:=by
    rw [paidCard,List.length_append,List.length_append,size,show cs.length=3 from List.length_ofFn];rfl
  have moved : outside.map (fun t=>valuation z (triangle t))=outside.map (fun t=>valuation Z (triangle t)):=by
    apply List.map_congr_left
    intro t ht
    exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.copy_form (within M R K hb T) (List.all_eq_true.mp face_limit t ht)
  have amount : ((outside++core).map (fun t=>valuation z (triangle t))).sum=
      ((ls++cs).map (fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e)).sum:=by
    simp only [List.map_append,List.sum_append,moved,tally]
    exact congrArg (fun d=>(ls.map (fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e)).sum+d) (new_faces M R K hb T).2
  exact (residual_on M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (tail M R K T) hn
    (outside++core) (ls++cs) paidCard unique amount).1

include K hb T in
theorem impossible (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0) (loads : ∀u : RunPort R,u.1≠R.mark → loadedPort M R u)
    (pair : twoZero W) : False:=by
  have ok:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pair.2.2.2.2).1)
  have old:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.charged M R K hb hn hB S A two fill loads
  have original {c : Charge} (mem : c∈preceding) : Fits z r₀ c:=by
    have actual : c∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.inherited W:=by
      rcases List.mem_append.mp mem with early|std
      · rcases List.mem_append.mp early with rods'|pins
        · obtain ⟨u,seen,rfl⟩:=List.mem_map.mp rods'
          rcases List.mem_append.mp seen with base|more
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_append_left _ base,rfl⟩))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_append_right _ (of_decide_eq_true (List.all_eq_true.mp ok.1 u more)),rfl⟩))
        · exact List.mem_append_left _ (List.mem_append_right _ pins)
      · exact List.mem_append_right _ std
    have changeForm:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.copy_form (within M R K hb T) (List.all_eq_true.mp known c mem)
    simpa only [Fits,changeForm] using old c (List.mem_append_left _ actual)
  have all (c : Charge) (mem : c∈bills) : Fits z r₀ c:=by
    rcases List.mem_append.mp mem with earlier|price
    · rcases List.mem_append.mp earlier with early|standard'
      · rcases List.mem_append.mp early with rods'|pins
        · obtain ⟨u,seen,rfl⟩:=List.mem_map.mp rods'
          rcases List.mem_append.mp seen with previous|extra
          · exact original (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,previous,rfl⟩)))
          · simpa only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one] using (new_faces M R K hb T).1 u extra
        · exact original (List.mem_append_left _ (List.mem_append_right _ pins))
      · exact original (List.mem_append_right _ standard')
    · exact (List.mem_singleton.mp price).symm ▸ fourteen M R K hb T hn ok.2
  exact Eight.TwoSite.rejectFor _ z r₀ (by linarith only [M.above_fifth]) (radius_bound M).le _ chain_checked all
    (chart_floor M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (tail M R K T))

def Five (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
    ∃H : FullReadings M C h,H.rim.K=11 ∧ ∃dir : Bool,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords
private theorem sizes : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords.all (fun w=>decide (w.length=11))=true:=by native_decide
theorem only_five (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) : Five M w:=by
  intro C h two
  obtain ⟨H,dir,five|zed⟩:=original_fork M hn hB S A C h two
  · have sz:=of_decide_eq_true (List.all_eq_true.mp sizes _ five)
    exact ⟨H,by simpa [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits] using sz,dir,five⟩
  · have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
    obtain ⟨K,_⟩:=H.roots dir
    obtain ⟨T⟩:=separated M H.rim hb zed
    exact (impossible M H.rim K hb T hn hB S A two H.filling H.legs zed).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs.Chain
end
