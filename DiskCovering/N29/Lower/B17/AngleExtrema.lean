module

public import DiskCovering.N29.Lower.B17.AngleCurves

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanFine Fan.B17Unit22.FanSample
structure Both where
  pack : Pack
  marked : Array Int
  deriving Inhabited,DecidableEq
def Both.matrixAt (t : Both) (j : Nat) := if j=1 then matrix 31 #[t.marked] 0 else t.pack.edge j
def Both.quote (t : Both) (j : Nat) : Quote := ⟨t.pack.delta,t.matrixAt j⟩
def Both.row (t : Both) (mark : Bool) (a : Fin 128) :=
  (List.finRange 128).all fun b=>t.pack.priceCheck mark a b (value (t.matrixAt (if mark then 1 else 2)) (coarseOf a) (coarseOf b))
def Both.ready (t : Both) := t.pack.bankOK && (List.finRange 128).all (fun a=>t.row false a && t.row true a)

theorem edge_receipt {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (good : outerRows T.word=true) (t : Both) (source : t.ready=true) {j : Nat} (jm : j∈1::ordinary) (a b : Fin 32)
    (left : Fan.B17Unit22.FanDual.band (length (scaled d T.label (chord j).1)) a) (right : Fan.B17Unit22.FanDual.band (length (scaled d T.label (chord j).2)) b) :
    (value (t.quote j).cost a b:ℝ)≤(unit:ℝ)*(net T.word (scaled d T.label) j+(t.pack.delta:ℝ)*shellAngle T.word (scaled d T.label) j) := by
  obtain ⟨bank,rows⟩:=Bool.and_eq_true_iff.mp source
  obtain ⟨i,ix,ia⟩:=subbin a left
  obtain ⟨k,kx,ka⟩:=subbin b right
  have paid:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows i (List.mem_finRange i))
  have ai : coarseOf i=a := Fin.ext ix
  have bk : coarseOf k=b := Fin.ext kx
  have rc : t.pack.priceCheck (decide (j=1)) i k (value (t.matrixAt j) a b)=true := by
    by_cases jump : j=1
    · simpa [Both.row,Both.matrixAt,ai,bk,jump] using List.all_eq_true.mp paid.2 k (List.mem_finRange k)
    · simpa [Both.row,Both.matrixAt,Valence.B17Unit22.ValenceBudget.FanRate.Pack.edge,ai,bk,jump] using List.all_eq_true.mp paid.1 k (List.mem_finRange k)
  have cost:=edge_leaf t.pack bank good L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem jm i k _ rc ia ka
  have bill : netFor (t.pack.k:ℝ) T.word (scaled d T.label) j =
      net T.word (scaled d T.label) j+(t.pack.delta:ℝ)*shellAngle T.word (scaled d T.label) j := by
    simp only [netFor,net,Valence.B17Unit22.ValenceBudget.FanRate.Pack.k,Rat.cast_sub]
    ring
  rw [←bill]
  exact cost
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema
