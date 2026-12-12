module

public import DiskCovering.N30.Lower.B17.Base16.Geometry138
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell minimum_anchors physical)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Energy.Graph.IntegerGram
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {c : C.band=.six} {P f g} {F : Double.PairedTen.Six M C c P f g}
variable {rev : Bool} (K : SixPacket M F true rev)
variable (W : Ring ((original M).val) ((((original M).val).boundary.next) C.first) P.middle (if rev then 1 else 2)) {i : Fin 73}
variable (U : Window W rev (key i)) (hb : (((original M).val).B)=16)

include K U hb in
theorem paid (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (hB : M.diagram.B=16) (hn : M.diagram.m=30)
    (two : C.inside=2) : False:=by
  let Z:=z M K W U hb
  let r:=optimalRadius M.count
  let origin:=origin16 M (C:=C) (rev:=rev) hb
  let y:=background M K W U
  have side : (if rev then 1 else 2)=1 ∨ (if rev then 1 else 2)=2:=by cases rev <;> simp
  have H : RingFaces M C hb rev W (key i) U:=⟨originalSOO M S A C hb rev W U hB hn two side,
    originalSSO M C hb rev W U side⟩
  have B:=(nucleus M K W U hb hB S two).1
  have outside:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.boundary_bills Z r
    (fun j=>by simpa only [Z,z,on_pin] using (original_ring M hb origin rev j).1)
    (fun j=>by
      simpa only [Z,z,on_pin,on_owner] using
        And.intro (original_ring M hb origin rev j).2.1 (original_ring M hb origin rev j).2.2.1)
  refine obstruct i Z (by linarith only [M.above_fifth]) (radius_bound M).le ?_ (chart_floor M hb origin rev y)
  intro a mem
  simp only [bills,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((rods|pins)|base)|all
  · obtain ⟨v,has,rfl⟩:=List.mem_map.mp rods
    rcases List.mem_append.mp has with commonRods|rim
    · rcases List.mem_append.mp commonRods with pin|seed
      · obtain ⟨p,ix,rfl⟩:=List.mem_map.mp pin
        exact outside _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,ix,rfl⟩))
      · simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
        change valuation Z (formRod v)≤8*(0+r^2*1)
        simpa only [mul_one,zero_add] using seed_legs M K W U hb B seed
    · simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
      change valuation Z (formRod v)≤8*(0+r^2*1)
      simpa only [mul_one,zero_add] using strip_legs M K W U hb H rim
  · exact outside a (List.mem_append_right _ pins)
  · exact local_pay M K W U hb H S A hB hn two base
  · subst a
    exact priced_complement M K W U hb H hn _ (List.Sublist.refl _)

/-- In the six-rod, two-zero case no original all-owner triangle can occur inside
the span-three bridge of the actual minimum. Both ear orientations use the same
73 checked matrices; all charges refer to its one minimizing point array. -/
theorem no_ear (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (C : MinimumCell M w) (six : C.band=.six) (two : C.inside=2) {B f g} (F : Double.PairedTen.Six M C six B f g)
    {r : Fin 3} (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B r) : r=0:=by
  by_contra ear
  let rev:=decide (r=2)
  have read : reading true rev=r:=by fin_cases r <;> simp_all [rev,reading]
  have shape : (if r=1 then 2 else 1)=(if rev then 1 else 2):=by fin_cases r <;> simp_all [rev]
  have card : (((original M).val).B)=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  obtain ⟨W⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.physical M hn hB _ B r fill ear
  rw [shape] at W
  obtain ⟨K⟩:=six_packet M card F two true rev (read.symm ▸ fill)
  obtain ⟨i,hit,_⟩:=ring_row W rev
  obtain ⟨U⟩:=window W rev hit
  exact paid M K W U card S A hB hn two

def PlainSix (w : Leg (original M).val→ℝ) : Prop:=∀ (C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g,Double.PairedTen.Six M C six B f g ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B 0 ∧
    ∀f∈capFaces (original M).val B,¬IsOwnerFace (original M).val f

theorem only_plain (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    PlainSix M w:=by
  intro C six two
  let D:=(original M).val
  have card : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hB]
  obtain ⟨B,f,g,F⟩:=Double.PairedTen.originals M hB hn.le S C six two
  obtain ⟨r,fill⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.exact_filling D B card (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.original M hB hn.le)
  have zero:=no_ear M hn hB S A C six two F fill
  exact ⟨B,f,g,F,zero ▸ fill,(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.no_ear_iff D B card fill).mp zero⟩

theorem physical_exit (hn : M.diagram.m=30) (hB : M.diagram.B=16) (hN : M.count≤30) :
    ∃w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ PlainSix M w:=by
  obtain ⟨w,S,A⟩:=minimum_anchors M hB hN
  exact ⟨w,S,only_plain M hn hB S A⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
