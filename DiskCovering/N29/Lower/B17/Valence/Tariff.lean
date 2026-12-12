module

public import DiskCovering.N29.Lower.B17.Valence.Port

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Fan.B17Unit22.FanSample Fan.B17Unit22.FanProduct Fan.B17Unit22.FanLedger Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter Fan.B17Unit22.FanFine Exact.Interval Fan.B17Unit22.FanPort

def Pack.edge (t : Pack) (_ : Nat) := matrix 31 #[t.ordinaryEdges] 0
def Pack.radialRow (t : Pack) (i : Fin 128) :=
  (List.finRange 128).all fun b=>t.priceCheck false i b (value (t.edge 2) (coarseOf i) (coarseOf b))

def full (packet : Option Pack) (s : Step) : Matrix 31 :=
  let e := match packet with | none=>Fan.B17Unit22.FanFine.rates | some t=>t.edge
  let port := match packet with | none=>Fan.B17Unit22.FanPort.sharpMatrix | some t=>t.port
  Vector.ofFn fun a=>Vector.ofFn fun b=>max (Fan.B17Unit22.FanCoarse.estimateFor e s a b) (value port a b)

theorem word_edge {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {time : TurnBox 17} {w : List Int} (good : outerRows w=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d time)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) (t : Pack) (bank : t.bankOK=true)
    (checked : ∀ i,t.radialRow i=true) {j : Nat} (jm : j∈1::ordinary) (unmarked : j≠1) (a b : Fin 32)
    (left : Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).1)) a)
    (right : Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).2)) b) :
    (value (t.edge j) a b:ℝ)≤(unit:ℝ)*netFor (t.k:ℝ) w (scaled d label) j := by
  obtain ⟨i,ix,ia⟩ := subbin a left
  obtain ⟨h,hx,ib⟩ := subbin b right
  have rc := List.all_eq_true.mp (checked i) h (List.mem_finRange h)
  have c : t.priceCheck (decide (j=1)) i h (value (t.edge j) a b)=true := by
    have ca : coarseOf i=a := Fin.ext ix
    have cb : coarseOf h=b := Fin.ext hx
    simpa [Pack.edge,ca,cb,unmarked] using rc
  exact edge_leaf t bank good L freq coarse cap order H real jm i h _ c ia ib

end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate
