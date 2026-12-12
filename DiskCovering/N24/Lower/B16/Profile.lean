module

public import DiskCovering.N24.Lower.B14.Leaf.Tables
public import DiskCovering.N24.Lower.B16.ActualAnnulus
public import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profile
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B14
open scoped BigOperators

abbrev S := Fin 7
abbrev I := Fin 8

structure Face where
  a : I
  b : I
  c : I
  deriving DecidableEq
structure Cut where
  slope : ℕ
  prices : ℕ
  deriving DecidableEq

def atSite (c : Cut) (i : I) := (c.prices / 16^i.val)%16

def onRim (a b : I) : Bool :=
  decide (a.val<7 ∧ b.val<7 ∧ ((a.val+1)%7=b.val ∨ (b.val+1)%7=a.val))

abbrev Side := I × I × I

def sides (f : Face) : List Side := [(f.a,f.b,f.c),(f.a,f.c,f.b),(f.b,f.c,f.a)].filter
    (fun t => onRim t.1 t.2.1)

def central (tab : PriceTable) (c : Cut) (f : Face) : ℤ :=
  let sides:=sides f
  let p := atSite c
  let rim := sides.map (fun t => tab.triangle (p t.1) (p t.2.1) 4)
  let full := tab.triangle (p f.a) (p f.b) (p f.c)
  let replacements := sides.map (fun t => tab.shared (p t.1) (p t.2.1) (p t.2.2) -
    tab.triangle (p t.1) (p t.2.1) 4)
  rim.sum+replacements.foldl min full

def fan (code : ℕ) (i : S) := (code/17^i.val)%17
def facesPrice (tab : PriceTable) (fs : List Face) (c : Cut) :=
  (fs.map (central tab c)).sum+tab.circle c.slope+∑ i : I,tab.unary (atSite c i)
def paid (tab : PriceTable) (c : Cut) (t y : ℕ) : ℤ :=
  ∑ i : S, ((fan t i : ℤ)*tab.intercept c.slope (atSite c (i.castLE (by decide))) +
    (fan y i : ℤ)*(tab.cut c.slope (atSite c (i.castLE (by decide)))-
      tab.intercept c.slope (atSite c (i.castLE (by decide)))))

structure Row where
  t : ℕ
  y : ℕ
  priceID : ℕ
structure Family where
  core : ℕ
  ears : ℕ
  faces : List Face
  bank : Array Cut

def bounds (f : Family) (p : Row) := decide (p.t < 17^7 ∧ p.y < 17^7 ∧ f.ears ≤ 2 ∧
  (∑ i : S, fan p.t i)+f.ears=16 ∧ (∑ i : S,fan p.y i)=f.ears ∧
  ∀ i : S, 0<fan p.t i ∧ fan p.y i ≤ fan p.t i)

def check (f : Family) (p : Row) := bounds f p &&
  (if p.priceID=0 then decide (f.ears≤1) else match f.bank[p.priceID-1]? with
    | none => false
    | some cut => decide (cut.slope<6 ∧ (∀ i:I,atSite cut i < (if i.val = 7 then 14 else 11)) ∧
        facesPrice B14.Leaf.actual f.faces cut < paid B14.Leaf.actual cut p.t p.y))

/-- Two-ear profiles all pay a checked price. Only profiles with at most one
ear enter the offset-indexed physical face table. -/
theorem unpriced_ears {f : Family} {p : Row} (h : check f p=true) (hz : p.priceID=0) :
    f.ears≤1 := by
  have H:=(Bool.and_eq_true_iff.mp h).2
  simpa only [hz,ite_true,decide_eq_true_eq] using H

theorem selected_prices {f : Family} {p : Row} (h : check f p=true) (hs : p.priceID≠0)
    {cut : Cut} (hc : f.bank[p.priceID-1]?=some cut) :
    cut.slope<6 ∧ ∀ i : I, atSite cut i < (if i.val = 7 then 14 else 11) := by
  have hn := (Bool.and_eq_true_iff.mp h).2
  simp only [hs,ite_false,hc] at hn
  obtain ⟨slope,indices,_⟩ := of_decide_eq_true hn
  exact ⟨slope,indices⟩

theorem refutes_priced {f : Family} {p : Row} (h : check f p=true) (hs : p.priceID≠0)
    {cut : Cut} (hc : f.bank[p.priceID-1]?=some cut)
    (balance : (paid B14.Leaf.actual cut p.t p.y:ℝ) ≤ facesPrice B14.Leaf.actual f.faces cut) : False := by
  have hn := (Bool.and_eq_true_iff.mp h).2
  simp only [hs,ite_false,hc] at hn
  obtain ⟨_,_,hpos⟩ := of_decide_eq_true hn
  exact (not_lt_of_ge balance) (by exact_mod_cast hpos)

def readI : Reader I := fun c => do
  let (v,c) ← readNat c
  if h : v<8 then return (⟨v,h⟩,c) else none
def readFace : Reader Face := fun c => do
  let (a,c) ← readI c
  let (b,c) ← readI c
  let (d,c) ← readI c
  return (⟨a,b,d⟩,c)
def readCut : Reader Cut := fun c => do
  let (s,c) ← readNat c
  let (p,c) ← readNat c
  return (⟨s,p⟩,c)
def readFamily : Reader Family := fun c => do
  let (i,c) ← readNat c
  let (e,c) ← readNat c
  let (fs,c) ← readList readFace c
  let (bs,c) ← readList readCut c
  return (⟨i,e,fs,bs.toArray⟩,c)
def readRow : Reader Row := fun c => do
  let (t,c) ← readNat c
  let (y,c) ← readNat c
  let (i,c) ← readNat c
  return (⟨t,y,i⟩,c)

def accumColsRows : List Int → List Nat → List Nat → Nat → List Row → Option (List Row)
  | [], [], [], _, acc => some acc.reverse
  | dt :: dts, y :: ys, pid :: pids, prev, acc =>
      let tInt : Int := Int.ofNat prev + dt
      if tInt < 0 then none
      else
        let t := tInt.toNat
        accumColsRows dts ys pids t (⟨t, y, pid⟩ :: acc)
  | _, _, _, _, _ => none

def readColsRows : Reader (List Row) := fun c => do
  let (cnt, c) ← readNat c
  let (dts, c) ← readMany readInt cnt c
  let (ys, c) ← readMany readNat cnt c
  let (pids, c) ← readMany readNat cnt c
  match accumColsRows dts ys pids 0 [] with
  | some rows => return (rows, c)
  | none => none

end DiskCovering.N24.Lower.B16.Profile
