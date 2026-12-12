module

public import DiskCovering.N29.Lower.B17.Fan.TightExit
public import DiskCovering.N29.Lower.B17.Fan.OwnerCorners
public import DiskCovering.N29.Lower.Classification.Unit22Branch
meta import DiskCovering.N29.Lower.B17.Fan.TightExit
meta import DiskCovering.N29.Lower.B17.Fan.OwnerCorners
meta import DiskCovering.N29.Lower.Classification.Unit22Branch

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine

def layout (w : List Int) := (insideCheck w && (runs w).all (stepOK w)) &&
  decide (((runs w).flatMap slots).Perm (1::ordinary))
theorem original_layouts : words.zipIdx.all (fun v => !DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight.remaining v.1 v.2 || layout v.1)=true := by native_decide

noncomputable section
def budget (w : List Int) (p : Nat→Point) : Prop :=
  2*(price:ℝ)*Real.pi+((runs w).map (fun s => bill w p (17+s.shell) (1/5) (slots s) false)).sum <
    (upper:ℝ)+221/10000

theorem original_budget {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (rem : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight.remaining T.word i=true) :
    budget T.word (scaled d T.label) := by
  let w := T.word
  let p := scaled d T.label
  have list := List.all_eq_true.mp original_layouts (T.word,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  have ok : layout w=true := by simpa only [rem,Bool.not_true,Bool.false_or] using list
  unfold layout at ok
  obtain ⟨rows,perm⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨inside,shapes⟩ := Bool.and_eq_true_iff.mp rows
  unfold DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight.remaining DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector.remaining DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords.remaining at rem
  have initial := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rem).1).1).1
  have live : needsFan w i=true := by simp [needsFan,w,initial]
  have outer := outer_rows_of_original hit live
  have ring := from_original w D.incidences.recurs L.covering cap T.arcs (Bool.and_eq_true_iff.mp outer).1 T.faces_mem
  have e := exact_ledger ring (runs w) (of_decide_eq_true perm)
  have sum : (runs w).map (fun s => bill w p (17+s.shell) (1/5) (slots s) false)=(runs w).map (charge w p) := by
    apply List.map_congr_left
    intro s mem
    exact original_bill hit live L D.incidences.recurs cap T.order T.arcs T.faces_mem s (List.all_eq_true.mp shapes s mem)
  change 2*(price:ℝ)*Real.pi+_ < _
  rw [sum,←e]
  exact DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight.tighter_inside inside L D.incidences.recurs cap T.faces_mem

end
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
