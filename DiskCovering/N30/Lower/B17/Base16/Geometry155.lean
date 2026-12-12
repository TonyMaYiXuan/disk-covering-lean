module

public import DiskCovering.N30.Lower.B17.Base16.Geometry035
public import DiskCovering.N30.Lower.B17.Base16.Geometry154
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far

def blocks : List Checked := [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far.Block000.block]
def words : List (List Nat) := [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far.Block000.words].flatten
def table := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 5 := by
  rw [table,DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far.Block000.size_eq]; decide

def entry (i : Fin 5) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row := table.val.get (i.cast table_size.symm)

theorem entry_checked (i : Fin 5) : checkRow (entry i)=true :=
  table.property (i.cast table_size.symm)

theorem entry_word (i : Fin 5) : words[i.val]? = some (entry i).word := by
  have h := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Double.Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Double.Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far.Block000.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)

/-- Both readings use the same original ear, its adjacent kernel, and the
three original SOO faces together with the SSO face at either end. -/
theorem tight_no_triple {w : Leg (original M).val→ℝ} (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (empty : originalRuns M w=∅)
    (few : Classification.B17Profile.Outer.SeventeenProfile.ears D≤1) : ¬DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.Triple M P full Z := by
  rintro ⟨slot,n,_,phase,patch,signed⟩
  obtain ⟨k,lo,hi,initial,_⟩:=phase
  let sh:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.slot M P full Z slot.succ
  have sz : (((original M).val).B)=16:=M.trace_initial.symm ▸ hb
  have rods:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart.tight_ordinary M sz S A empty
  let anchor:=firstAnchor M P full Z
  have head:=seam M P full Z
  by_cases early : k≤7
  · let y:=interior M P full Z sh false
    let z:=chart M P full Z sz sh false
    have idx : Frame M P sh k z := by
      have f:=forward_frame M P full Z sz anchor y sh k head initial
      simpa only [z,chart,origin,Bool.false_eq_true,ite_false,add_zero,anchor,y] using f
    have base:=root_paid M P full Z sz S A empty few sh false
    have geom:=forward_rows M P full Z patch signed rods k z idx (bankTail M P full Z sz sh false)
      base.amounts (residual42 M hm sz _ false _)
    exact DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.tight_exit M sz _ false y k lo early (pay M P full Z hm sz A empty patch false base k geom)
  · let y:=interior M P full Z sh true
    let z:=chart M P full Z sz sh true
    have idx : ReverseFrame M P sh (15-k) z := by
      have f:=reverse_frame M P full Z sz anchor y sh k hi head initial
      simpa only [z,chart,origin,ite_true,anchor,y] using f
    have base:=root_paid M P full Z sz S A empty few sh true
    have geom:=reverse_rows M P full Z patch signed rods (15-k) z idx (bankTail M P full Z sz sh true)
      base.amounts (residual42 M hm sz _ true _)
    exact DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.tight_exit M sz _ true y (15-k) (by omega) (by omega)
      (pay M P full Z hm sz A empty patch true base (15-k) geom)

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
end
