module

public import DiskCovering.N30.Lower.B17.Base16.Geometry186
meta import DiskCovering.N30.Lower.B17.Base16.Geometry186
public import DiskCovering.N30.Lower.B17.Base16.Geometry187
meta import DiskCovering.N30.Lower.B17.Base16.Geometry187
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell charged check)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open scoped BigOperators

def key (i : Fin 30) : List ℕ×Bool:=
  match words[i.val]? with
  | some [k,c]=>(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord (k%16) c,decide (16≤k))
  | _=>([],false)
theorem key_eq (i : Fin 30) : key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord ((entry i).shape%16) (entry i).shift,decide (16≤(entry i).shape)):=by
  rw [key,entry_word];rfl
def finalWords := Windows.Domain.exceptions.drop 15
private theorem lookup : Windows.Domain.exceptions.all (fun w=>[false,true].all (fun b=>
    decide (w∈finalWords) || (List.finRange 30).any (fun i=>decide (key i=(w,b)))))=true:=by native_decide

theorem listed {w : List ℕ} (ok : w∈Windows.Domain.exceptions) (b : Bool) :
    w∈finalWords ∨ ∃i : Fin 30,key i=(w,b):=by
  have hit:=List.all_eq_true.mp (List.all_eq_true.mp lookup w ok) b (by cases b <;> decide)
  rcases Bool.or_eq_true_iff.mp hit with tail|row
  · exact Or.inl (of_decide_eq_true tail)
  · obtain ⟨i,_,eq⟩:=List.any_eq_true.mp row
    exact Or.inr ⟨i,of_decide_eq_true eq⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable (T : Sides M R rev)
local notation "z" => points M R K hb T
local notation "same" => ear M R T
local notation "r₀" => optimalRadius M.count
local notation "ringWord" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev

include K hb in
theorem excludes (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0) (loads : ∀u : RunPort R,u.1≠R.mark → loadedPort M R u)
    (i : Fin 30) (tag : key i=(ringWord,same)) : False:=by
  have labels:=(key_eq i).symm.trans tag
  have arr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord ((entry i).shape%16) (entry i).shift=ringWord:=congrArg Prod.fst labels
  have b : decide (16≤(entry i).shape)=same:=congrArg Prod.snd labels
  have check:=entry_checked i
  change (inherited (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord ((entry i).shape%16) (entry i).shift)).all (fun c=>publicForm c.form) &&
    Eight.TwoSite.checkFor (bills (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord ((entry i).shape%16) (entry i).shift) (decide (16≤(entry i).shape))) (entry i)=true at check
  rw [arr,b] at check
  obtain ⟨low,gram⟩:=Bool.and_eq_true_iff.mp check
  have base:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.charged M R K hb hn hB S A two fill loads
  have old {c : Charge} (seen : c∈inherited ringWord) : Fits z r₀ c:=by
    have both:=base c (List.mem_append_left _ seen)
    have receipt:=copy_form (first M R K hb T) (List.all_eq_true.mp low c seen)
    simpa only [Fits,receipt] using both
  have complete (c : Charge) (mem : c∈bills ringWord same) : Fits z r₀ c:=by
    rcases List.mem_append.mp mem with earlier|cut'
    · rcases List.mem_append.mp earlier with early|standard'
      · rcases List.mem_append.mp early with rods|pins
        · obtain ⟨u,seen,rfl⟩:=List.mem_map.mp rods
          rcases List.mem_append.mp seen with core|extra
          · exact old (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,core,rfl⟩)))
          · simpa only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one] using (actual_faces M R K hb T).1 u extra
        · exact old (List.mem_append_left _ (List.mem_append_right _ pins))
      · exact old (List.mem_append_right _ standard')
    · have eq:=List.mem_singleton.mp cut'
      rw [eq,show ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev).length)=R.K from List.length_ofFn]
      exact paid_cut M R K hb T (M.trace_initial.symm ▸ hn)
  have floor:=chart_floor M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.interiorPoints M R K)
  change 8*(floorCap:ℝ)≤valuation (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb) objective at floor
  rw [←copy_form (first M R K hb T) objective_range] at floor
  exact Eight.TwoSite.rejectFor _ z r₀ (by linarith only [M.above_fifth]) (radius_bound M).le _ gram complete floor

def Restricted (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
    ∃H : FullReadings M C h,(∀s,s≠H.rim.mark → H.rim.count s≤2) →
      H.rim.K=11 ∧ ∃dir : Bool,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir∈finalWords

private theorem eleven : finalWords.all (fun l=>decide (l.length=11))=true:=by native_decide

theorem restricted (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    Restricted M w:=by
  intro C h two
  obtain ⟨H,cover⟩:=Windows.Domain.on_model M hn hB S A C h two
  refine ⟨H,?_⟩
  intro uniq
  obtain ⟨dir,seen⟩:=cover uniq
  obtain ⟨T⟩:=sides M H.rim (rev:=dir)
  rcases listed seen (ear M H.rim T) with done|⟨i,match'⟩
  · have size:=of_decide_eq_true (List.all_eq_true.mp eleven _ done)
    exact ⟨by simpa [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits] using size,dir,done⟩
  · obtain ⟨K,_⟩:=H.roots dir
    exact (excludes M H.rim K (M.trace_initial.symm ▸ hB) T hn hB S A two H.filling H.legs i match').elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
end
