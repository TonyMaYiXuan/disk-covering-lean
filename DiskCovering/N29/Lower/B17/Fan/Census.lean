module

public import DiskCovering.N29.Lower.B17.Fan.FineExit
meta import DiskCovering.N29.Lower.B17.Fan.FineExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
structure Mark where
  index : Nat
  gate : Nat
  word : List Int
  deriving DecidableEq
def analyticByGate : Array Nat := #[0,118,0,0,0,1865,0,416,457,44,93,4,12]
def radialWords : List Mark := [⟨6787,101,[0,2,3,4,5,7,8,10,12,14,17]⟩,
 ⟨12387,101,[0,2,4,4,5,7,8,10,12,14,17]⟩,
 ⟨45511,101,[-1,2,3,4,5,7,8,10,12,14,16]⟩,
 ⟨57859,101,[-1,2,4,4,5,7,8,10,12,14,16]⟩]
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open DiskCovering.N29.Lower.B17.B17Unit22 (codeAt words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea

def isRadial (w : List Int) (i : Nat) : Bool :=
  radialWords.any fun row => decide (row.index=i ∧ row.word=w ∧ row.gate=codeAt i)

def gateTotals : Array Nat := words.zipIdx.foldl (fun acc p =>
  if remaining p.1 p.2 then
    let g := codeAt p.2
    acc.set! g (acc[g]?.getD 0+1)
  else acc) (Array.replicate 13 0)

theorem census_checked : gateTotals=analyticByGate ∧ analyticByGate.toList.sum=3009 ∧
    radialWords.length=4 ∧ (radialWords.map Mark.index).Nodup ∧
    (words.zipIdx.all fun p => decide (DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport.special p.2=isRadial p.1 p.2))=true ∧
    radialWords.all (fun row => decide (words[row.index]?=some row.word ∧ row.gate=101 ∧ codeAt row.index=row.gate))=true := by
  native_decide

theorem classified_original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (mem : w∈words)
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) :
    ∃ i,words[i]?=some w ∧ (remaining w i=true ∨ (isRadial w i=true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,plain | ⟨special,whereAlong⟩⟩ := original_word L freq coarse cap mem order H real
  · exact ⟨i,hit,Or.inl plain⟩
  have found : DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport.special i=isRadial w i :=
    of_decide_eq_true (List.all_eq_true.mp census_checked.2.2.2.2.1 (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit))
  exact ⟨i,hit,Or.inr ⟨found ▸ special,whereAlong⟩⟩

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
