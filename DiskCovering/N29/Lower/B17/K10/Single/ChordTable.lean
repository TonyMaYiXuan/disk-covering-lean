module

public import DiskCovering.N29.Lower.B17.K10.Single.Triangle
public import DiskCovering.N29.Lower.B17.K10.ShellCluster
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
open DiskCovering.Exact.Certificate
open Zero.Classification.SeventeenTen.FanLength.ZeroSource Fan.B17Unit22.FanScalar
open scoped Classical BigOperators Fin.NatCast
abbrev Face:=Fin 22
abbrev Node:=Fin 22
abbrev Ticket:=Array ℤ
def get (t:Ticket) (i:Nat):=t.getD i 0
def tk (t:Ticket):Fin 471:=(get t 0).toNat
def td (t:Ticket) (b:Bool):ℚ:=(get t (if b then 2 else 1):ℚ)/100000
def bound (t:Ticket):ℚ:=(get t 3:ℚ)/100
def rate (t:Ticket):ℚ:=(get t 4:ℚ)/100000
def tv (t:Ticket) (j:Face) (h:Fin 3):Node:=(get t (5+7*j.val+h.val)).toNat
def tw (t:Ticket) (j:Face) (h:Fin 3):ℚ:=(get t (8+7*j.val+h.val):ℚ)/100000
def tc (t:Ticket) (j:Face):ℚ:=(get t (11+7*j.val):ℚ)/1000000
def tf (t:Ticket) (j:Face) (h:Fin 3):ℚ:=let v:=tv t j h;if v=10 then td t false else if v=11 then td t true else if 12≤v.val then 9/20 else 0
def good (t:Ticket):=decide (t.size=159 ∧ 0≤rate t ∧ 0≤bound t ∧
    (∑ j,tc t j)+2*(td t false+td t true)*(if 0≤td t false+td t true then Exact.Interval.ScalarTrigInterval.piBounds.hi else Exact.Interval.ScalarTrigInterval.piBounds.lo)+rate t*(bound t)^2<1161/50) &&
    (List.finRange 22).all (fun j=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked (tw t j) (tf t j) (tc t j))
def parse (p:CompactStream.Payload):List Ticket:=
  ((CompactStream.parse p (CompactStream.readList (CompactStream.readList CompactStream.readInt))).getD []).map List.toArray

open DiskCovering.Exact.Interval (scaleBounds)
open DiskCovering.Exact.Interval.ScalarTrigInterval (piBounds)
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins

private def phaseSamples : Vector Trigs 4097 :=
  Vector.ofFn fun i => read samples ((i.val : ℚ) / 4096)

private def readPhase (u : ℚ) : Trigs :=
  let i := (u * 4096).num.toNat
  if h : i < 4097 then
    if (i : ℚ) / 4096 = u then phaseSamples.get ⟨i, h⟩ else read samples u
  else read samples u

private theorem readPhase_eq (u : ℚ) : readPhase u = read samples u := by
  unfold readPhase
  dsimp only
  split
  · split
    · rename_i h eq
      rw [phaseSamples, Exact.Certificate.FiniteTable.vector_get_ofFn, eq]
    · rfl
  · rfl

private def gradPhase (q : Coeff) (b : Band) : ℚ :=
  let e := slopeAt q (readPhase (b.mid / 2)) (readPhase b.mid)
  (e.lo + e.hi) / 2

private theorem gradPhase_eq (q : Coeff) (b : Band) : gradPhase q b = grad samples q b := by
  simp only [gradPhase, grad, readPhase_eq]

private def pricePhase (q : Coeff) (b : Band) (l : ℚ) : ℚ :=
  bill q (readPhase (b.mid / 2)) (readPhase b.mid) b.mid b.width l

private theorem pricePhase_eq (q : Coeff) (b : Band) (l : ℚ) :
    pricePhase q b l = priceAt samples q b l := by
  simp only [pricePhase, priceAt, readPhase_eq]

private def leafPhase (p : Price.Tariff) (a b : Band) : Bool :=
  let c := third a b
  let l := median (gradPhase p.a a) (gradPhase p.b b) (gradPhase p.c c)
  decide (a.ok ∧ b.ok ∧ c.ok ∧ (scaleBounds piBounds l).hi + pricePhase p.a a l +
    pricePhase p.b b l + pricePhase p.c c l ≤ p.cap)

private theorem leafPhase_eq (p : Price.Tariff) (a b : Band) :
    leafPhase p a b = Price.leaf samples p a b := by
  simp only [leafPhase, Price.leaf, gradPhase_eq, pricePhase_eq]

private def walkPhase (p : Price.Tariff) : Nat → Band → Band → Bool
  | 0, a, b => decide (1 < a.lo + b.lo) || leafPhase p a b
  | n+1, a, b => decide (1 < a.lo + b.lo) || leafPhase p a b ||
      (children a b).all (fun h => walkPhase p n h.1 h.2)

private theorem walkPhase_eq (p : Price.Tariff) (n : Nat) (a b : Band) :
    walkPhase p n a b = Price.walk samples p n a b := by
  induction n generalizing a b with
  | zero => simp only [walkPhase, Price.walk, leafPhase_eq]
  | succ n ih => simp only [walkPhase, Price.walk, leafPhase_eq, ih]

open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight (checked tariff)

@[no_expose] def checkedPhase (w d : Fin 3 → ℚ) (cap : ℚ) : Bool :=
  let p := tariff w d cap
  decide (Price.zeroPrice p * piBounds.hi ≤ p.cap) && walkPhase p 30 Price.fullBand Price.fullBand

theorem checkedPhase_eq (w d : Fin 3 → ℚ) (cap : ℚ) :
    checkedPhase w d cap = checked w d cap := by
  simp only [checkedPhase, checked, walkPhase_eq]

@[no_expose] def goodPhase (t : Ticket) : Bool :=
  decide (t.size=159 ∧ 0≤rate t ∧ 0≤bound t ∧
    (∑ j,tc t j)+2*(td t false+td t true)*(if 0≤td t false+td t true then piBounds.hi else piBounds.lo)+rate t*(bound t)^2<1161/50) &&
  (List.finRange 22).all (fun j => checkedPhase (tw t j) (tf t j) (tc t j))

@[csimp] theorem good_eq_phase : good = goodPhase := by
  funext t
  simp only [good, goodPhase, checkedPhase_eq]

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
