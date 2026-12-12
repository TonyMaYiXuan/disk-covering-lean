module

public import DiskCovering.N26.Lower.B15.RimLast.PriceModel

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.TurnPrices
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (index price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open RimLast.Residual.B15RimLast DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Residual.FanTopology DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Exact.Certificate.CompactStream

abbrev Fan := List (List Nat)
abbrev Ring := ChartPrice 25 25

structure Row where
  fan : Fan
  base : Prices 65
  turns : List TurnPrice

def Row.price (r : Row) : Ring := ⟨Minimality.FanAddress.outside r.fan,r.base,r.turns⟩

def readCharge : Reader (Nat × Charge 65) := fun c => do
  let (w,c) ← readNat c
  let (k,c) ← readNat c
  match k with
  | 0 => do
    let (a,c) ← Macro.Residual.B15Macro.index 65 c
    let (b,c) ← Macro.Residual.B15Macro.index 65 c
    return ((w,.rod a b),c)
  | 1 | 2 => do
    let (a,c) ← Macro.Residual.B15Macro.index 65 c
    return ((w,.pinUnit a (k==2)),c)
  | 3 => return ((w,.allFaces),c)
  | 4 => return ((w,.remainingFaces),c)
  | _ => none

def readTurn : Reader TurnPrice := fun c => do
  let (i,c) ← Macro.Residual.B15Macro.index 15 c
  let (t,c) ← Macro.Residual.B15Macro.index 7 c
  let (w,c) ← readNat c
  return (⟨i,t,w⟩,c)

def readRow : Reader Row := fun c => do
  let (f,c) ← readList (readList readNat) c
  let (bs,c) ← readList readCharge c
  let (ts,c) ← readList readTurn c
  return (⟨f,bs,ts⟩,c)

def rows (p : Payload) := (parse p (readList readRow)).getD []

def checked (p : Payload) :=
  match parse p (readList readRow) with
  | some rs => rs.all fun r => r.price.verified
  | none => false

theorem sound {p : Payload} (ok : checked p=true) {r : Row} (hr : r∈rows p) : r.price.verified=true := by
  cases eq : parse p (readList readRow) with
  | none => simp [checked,eq] at ok
  | some rs =>
    simp only [rows,eq,Option.getD_some] at hr
    simp only [checked,eq] at ok
    exact List.all_eq_true.mp ok r hr

theorem excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Classification.ActualCentral.Frame D.center D.rho D.boundary) (hb : D.B=15)
    (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (b : Fin A.rim.size) (hR : R≤workingUpper) (hm : D.m=26) (hk : A.rim.size≤10)
    {data : Payload} (ok : checked data=true) {r : Row} (hr : r∈rows data) (p : Minimality.PhysicalChart.Placement)
    (fits : Minimality.PhysicalChart.fits A.rim.size p (Minimality.FanAddress.outside (Minimality.FanDomain.fans D A hb full b))
      (Minimality.FanAddress.outside r.fan)=true) : False :=
  excludes_chart r.price (sound ok hr) (Minimality.FanTransport.chart D A hb b full hR hk p r.price.faces fits) hm hb hR

end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.TurnPrices
