module

public import DiskCovering.N30.Lower.B17.Base16.Geometry201
public import DiskCovering.N30.Lower.B17.Base16.Geometry209
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
def Original (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
    ∃H : FullReadings M C h,H.rim.K=11 ∧ (∃dir : Bool,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords ∧
      (∃s : Fin H.rim.K,s≠H.rim.mark ∧ (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card≤5) ∧
      ∀T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M H.rim dir,T.y≠T.z ∧
      (∀a∈deepSites (((Classification.MinimumStress.original M).val).center),∀b∈deepSites (((Classification.MinimumStress.original M).val).center),(neighbors (((Classification.MinimumStress.original M).val).center) a).card≤5 → (neighbors (((Classification.MinimumStress.original M).val).center) b).card≤5 → a=b) ∧ ∀u∈deepSites (((Classification.MinimumStress.original M).val).center),(neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5 →
        (T.left≠T.right ∧ (u=T.y ∨ u=T.z)) ∧ (neighbors (((Classification.MinimumStress.original M).val).center) u).card≠4 ∧
        (u=T.y → ¬∃i,Deep.key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir,5)) ∧ (u=T.z → ¬∃i,Deep.key i=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim dir,6))) ∧
    (∑u∈(((Classification.MinimumStress.original M).val).interiorSites),(neighbors (((Classification.MinimumStress.original M).val).center) u).card)=83 ∧
    (∀f : (((Classification.MinimumStress.original M).val).Face),f∉collarSet H.rim → f.val⊆(((Classification.MinimumStress.original M).val).interiorSites)) ∧
    (∀s : Fin H.rim.K,(innerStar H.rim s).Nonempty ∧
      (innerStar H.rim s).card+H.rim.count s+2=(neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card) ∧
    (∀dir : Bool,∀T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M H.rim dir,T.left≠T.right → T.y≠T.z →
      let mid:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index H.rim dir 4
      3≤(innerStar H.rim mid).card ∧ ((innerStar H.rim mid).card≤3 →
        ∃e : (((Classification.MinimumStress.original M).val).Face),Double.Source.Mark (Classification.MinimumStress.original M).val dir e T.y (H.rim.shell mid) T.z ∧ innerStar H.rim mid={T.left,e,T.right} ∧ e≠T.left ∧ e≠T.right)) ∧
    ∃u∈(((Classification.MinimumStress.original M).val).interiorSites),(neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5 ∧ ∀S : Finset (((Classification.MinimumStress.original M).val).Face),DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u⊆S →
      (∑f∈S,B15.PositiveCells.OriginalRows.originalArea M f)≤
      ((S.card:ℝ)*(triCap:ℝ)-(if (neighbors (((Classification.MinimumStress.original M).val).center) u).card=4 then 119/100 else 27/100))*(optimalRadius M.count)^2

theorem original (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    Original M w:=by
  intro C h two
  obtain ⟨H,k,dir,word⟩:=Pairs.Chain.only_five M hn hb S A C h two
  have n : (((Classification.MinimumStress.original M).val).m)=30:=M.trace_initial.symm ▸ hn
  have b : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hb
  have exactCount:=valence_sum H.rim n b
  obtain ⟨u,inner,small⟩:=low_vertex H.rim n b k
  obtain ⟨Q⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.sides M H.rim (rev:=dir)
  exact ⟨H,k,⟨dir,word,Deep.low_shell M hn hb S A two H k word Q,fun T=>⟨(Deep.original M hn hb S A two H word T).1,
    fun a da b db al bl=>Deep.unique_deep_low M hn hb S A two H word T da db al bl,fun u deep low=>
    ⟨(Deep.original M hn hb S A two H word T).2 u deep low,Deep.original_degree M hn hb S A two H word T deep low⟩⟩⟩,by omega,fun f=>inner_vertices H.rim n b,fun s=>⟨inner_nonempty H.rim s,inner_count H.rim b s⟩,
    fun dir T lr yz=>three_faces M H.rim n b T.leftMark T.rightMark T.left_inner T.right_inner lr yz,u,inner,small,fun F sub=>region M inner small F sub⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
end
