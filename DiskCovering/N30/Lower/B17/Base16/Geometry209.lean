module

public import DiskCovering.N30.Lower.B17.Base16.Geometry208
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {rev : Bool}

theorem low_shell (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (H : FullReadings M C h) (size : H.rim.K=11) (word : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits H.rim rev∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords)
    (T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M H.rim rev) : ∃s : Fin H.rim.K,s≠H.rim.mark ∧ (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card≤5:=by
  let R:=H.rim
  let site:=R.shell R.mark
  let degree (u : Fin (((Classification.MinimumStress.original M).val).m)):=(neighbors (((Classification.MinimumStress.original M).val).center) u).card
  have n : (((Classification.MinimumStress.original M).val).m)=30:=M.trace_initial.symm ▸ hn
  have b : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hb
  have degrees:=valence_sum R n b
  have sum : (∑u∈(((Classification.MinimumStress.original M).val).interiorSites),degree u)=83:=by
    dsimp only [degree]
    have hR : R.K=11:=size
    omega
  have partition:=owner_partition (Classification.MinimumStress.original M).val
  change (((Classification.MinimumStress.original M).val).B)+(((Classification.MinimumStress.original M).val).interiorSites.card)=(((Classification.MinimumStress.original M).val).m) at partition
  have total : (((Classification.MinimumStress.original M).val).interiorSites.card)=14:=by omega
  have markCount:=inner_count R b R.mark
  rw [R.center] at markCount
  have pos:=Finset.card_pos.mpr (inner_nonempty R R.mark)
  have central : 6≤degree site:=by change 6≤(neighbors (((Classification.MinimumStress.original M).val).center) (R.shell R.mark)).card;omega
  obtain ⟨yz,lowDeep⟩:=original M hn hb S A two H word T
  by_contra! fail
  have bound (s : Fin R.K) : 6≤degree (R.shell s):=by
    by_cases eq : s=R.mark
    · simpa only [eq] using central
    · have nr:=fail s eq
      dsimp only [degree]
      change 5<(neighbors (((Classification.MinimumStress.original M).val).center) (R.shell s)).card at nr
      omega
  have other (u : Fin (((Classification.MinimumStress.original M).val).m)) (ui : u∈(((Classification.MinimumStress.original M).val).interiorSites)) (l : degree u≤5) : u∈deepSites (((Classification.MinimumStress.original M).val).center):=by
    refine Finset.mem_sdiff.mpr ⟨ui,?_⟩
    intro shell
    rw [←R.shell_image] at shell
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp shell
    have v:=bound i
    omega
  obtain ⟨z,inside,low⟩:=low_vertex R n b size
  have zd:=other z inside low
  obtain ⟨neq,_⟩:=lowDeep z zd low
  have four:=interior_degree_at_least_four (((Classification.MinimumStress.original M).val).normalizedCover) (((Classification.MinimumStress.original M).val).prepared.private_points) z (mem_interiorSites.mp inside)
  have n4:=(original_degree M hn hb S A two H word T zd low).1
  have five : degree z=5:=by change (neighbors (((Classification.MinimumStress.original M).val).center) z).card=5;omega
  have big:=(three_faces M R n b T.leftMark T.rightMark T.left_inner T.right_inner neq yz).1
  rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.mark_index] at big
  have eight : 8≤degree site:=by change 8≤(neighbors (((Classification.MinimumStress.original M).val).center) (R.shell R.mark)).card;omega
  have zsite : z≠site:=off_shell M R zd R.mark
  let rest:=(((Classification.MinimumStress.original M).val).interiorSites)\{z,site}
  have sub : {z,site}⊆(((Classification.MinimumStress.original M).val).interiorSites):=by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨inside,R.interior R.mark⟩
  have len : rest.card=12:=by dsimp only [rest]; rw [Finset.card_sdiff_of_subset sub, total, Finset.card_pair zsite]
  have region : ∀u∈rest,6≤degree u:=by
    intro u hu
    by_contra! low'
    have ui:=(Finset.mem_sdiff.mp hu).1
    have small : degree u≤5:=by omega
    have ud:=other u ui small
    have eq:=unique_deep_low M hn hb S A two H word T ud zd small low
    exact (Finset.mem_sdiff.mp hu).2 (by rw [eq];simp)
  have rem:=Finset.sum_le_sum region
  have add:=Finset.sum_sdiff sub (f:=degree)
  change (∑u∈rest,degree u)+(∑u∈{z,site},degree u)=∑u∈(((Classification.MinimumStress.original M).val).interiorSites),degree u at add
  rw [Finset.sum_pair zsite,sum] at add
  rw [Finset.sum_const,smul_eq_mul,len] at rem
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
end
