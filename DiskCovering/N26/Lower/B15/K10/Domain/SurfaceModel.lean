module

public import DiskCovering.N26.Lower.B15.K10.Domain.Original
public import DiskCovering.N26.Lower.B15.K9.Dispatch.FixedFront

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
open Blocks.Residual.B15TenDomain (openWords)
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.N26.Lower.Minimality K9.Dispatch.Residual.B15NineDispatch Exact.Certificate.CompactStream

def capPackets := Priced.Prices.Residual.B15Priced.packets.filter fun p => decide (p.spec.k=10 ∧ p.spec.mode=2)

structure Locator where
  tag : Nat
  atFace : Minimality.FanSheets.Hit

def readLocator : Reader Locator := fun c => do
  let (tag,c) ← readNat c
  let (h,c) ← Minimality.FanSheets.readHit c
  return (⟨tag,h⟩,c)

def hasEar (fan : Fan) : Bool := fan.any fun s => s.contains 2

def Locator.valid (left : List Fan) (w : List Nat) (f : Fan) (l : Locator) : Bool :=
  let h := l.atFace
  match l.tag with
  | 0 => Minimality.FanSheets.paid 10 f h
  | 1 =>
    match capPackets.toArray[h.index]? with
    | some p => hasEar f && decide (w.rotate h.owner=p.spec.chart.word)
    | none => false
  | 2 =>
    match RimLast.Residual.B15RimLast.ChartPath.words.toArray[h.index]? with
    | some q => Minimality.PhysicalChart.fits 10 h.placement (Minimality.FanAddress.outside f) (Minimality.FanAddress.outside q)
    | none => false
  | 3 =>
    match left.toArray[h.index]? with
    | some q => decide (f=K9.Dispatch.Residual.B15NineDispatch.rebase q h.placement) &&
        Minimality.PhysicalChart.fits 10 h.placement (Minimality.FanAddress.outside f) (Minimality.FanAddress.outside q)
    | none => false
  | _ => false

def pairCheck {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => test a b && pairCheck test as bs
  | _,_ => false

theorem pair_serves {α β : Type} {test : α → β → Bool} {as : List α} {bs : List β}
    (ok : pairCheck test as bs=true) {a : α} (h : a∈as) : ∃ b,test a b=true := by
  induction as generalizing bs with
  | nil => exact (List.not_mem_nil h).elim
  | cons x xs ih =>
    cases bs with
    | nil => simp [pairCheck] at ok
    | cons y ys =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp h with rfl | inside
      · exact ⟨y,head⟩
      · exact ih tail inside

def wordCheck (left : List Fan) (w : List Nat) (ls : List Locator) :=
  pairCheck (fun f l => l.valid left w f) (Minimality.FanRefinements.refinements w) ls

def checkSurface (left : List Fan) (data : Payload) : Bool :=
  match parse data (readList (readList readLocator)) with
  | none => false
  | some ls => pairCheck (wordCheck left) openWords ls

theorem surface_locator {left : List Fan} {data : Payload} {w : List Nat} {f : Fan}
    (hc : checkSurface left data=true) (h : w∈openWords) (hf : f∈Minimality.FanRefinements.refinements w) :
    ∃ l : Locator,l.valid left w f=true := by
  cases eq : parse data (readList (readList readLocator)) with
  | none => simp [checkSurface,eq] at hc
  | some ls =>
    have v : pairCheck (wordCheck left) openWords ls=true := by simpa only [checkSurface,eq] using hc
    obtain ⟨xs,hx⟩ := pair_serves v h
    exact pair_serves hx hf

end DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
