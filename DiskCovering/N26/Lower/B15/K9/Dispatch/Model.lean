module

public import DiskCovering.N26.Lower.B15.RimLast.OriginalPrices
public import DiskCovering.N26.Lower.Minimality.NineAttached
public import DiskCovering.N26.Lower.Minimality.FanSheets.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K9.Dispatch.Residual.B15NineDispatch
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.Residual.FanTopology

abbrev Fan := List (List Nat)

inductive RouteKind where
  | surface | rim | remaining

structure Route where
  kind : RouteKind
  hit : Minimality.FanSheets.Hit

structure Sheet where
  word : List Nat
  routes : List Route

def modePackets := Priced.Prices.Residual.B15Priced.packets.filter fun p => decide (p.spec.k=9 ∧ p.spec.mode=1)
def modeWords := modePackets.map fun p => p.spec.chart.word

def oriented (f : Fan) (rev : Bool) : Fan := if rev then (f.map List.reverse).reverse else f

def offset (f : Fan) (pl : Minimality.PhysicalChart.Placement) : Nat :=
  if pl.reverse then f.length-1-pl.shellOrigin else f.length-pl.shellOrigin

def rebase (f : Fan) (pl : Minimality.PhysicalChart.Placement) : Fan :=
  (oriented f pl.reverse).rotate (offset f pl)

def Route.check (left : List Fan) (fan : Fan) (r : Route) : Bool :=
  match r.kind with
  | .surface => Minimality.FanSheets.paid 9 fan r.hit
  | .rim =>
    match RimLast.Residual.B15RimLast.catalog.toArray[r.hit.index]? with
    | some p => Minimality.PhysicalChart.fits 9 r.hit.placement (Minimality.FanAddress.outside fan) p.faces
    | none => false
  | .remaining =>
    match left.toArray[r.hit.index]? with
    | some f => decide (fan=rebase f r.hit.placement) &&
        Minimality.PhysicalChart.fits 9 r.hit.placement (Minimality.FanAddress.outside fan) (Minimality.FanAddress.outside f)
    | none => false

def checkPairs (left : List Fan) : List Fan → List Route → Bool
  | [], [] => true
  | f::fs, r::rs => r.check left f && checkPairs left fs rs
  | _, _ => false

def Sheet.check (left : List Fan) (s : Sheet) := checkPairs left (Minimality.FanRefinements.refinements s.word) s.routes

theorem route_of_mem (left : List Fan) {fs : List Fan} {rs : List Route} {f : Fan}
    (hc : checkPairs left fs rs=true) (hm : f∈fs) : ∃ r : Route, r.check left f=true := by
  induction fs generalizing rs with
  | nil => exact (List.not_mem_nil hm).elim
  | cons a tail ih =>
    cases rs with
    | nil => simp [checkPairs] at hc
    | cons r rest =>
      obtain ⟨head,bt⟩ := Bool.and_eq_true_iff.mp hc
      rcases List.mem_cons.mp hm with eq | inside
      · exact ⟨r,eq.symm ▸ head⟩
      · exact ih bt inside

end DiskCovering.N26.Lower.B15.K9.Dispatch.Residual.B15NineDispatch
