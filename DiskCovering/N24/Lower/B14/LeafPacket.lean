module

public import DiskCovering.N24.Lower.B14.LeafLedger
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open Exact.Certificate.CompactStream

structure PackedPrice where
  profile : ℕ
  fanCode : ℕ
  capId : ℕ
  code : ℕ
  deriving DecidableEq

def readPrice : Reader PackedPrice := fun cur => do
  let (profile,c₁) ← readNat cur
  let (fan,c₂) ← readNat c₁
  let (cap,c₃) ← readNat c₂
  let (code,c₄) ← readNat c₃
  return (⟨profile,fan,cap,code⟩,c₄)

def pricesFrom (p : Payload) : Option (List PackedPrice) := parse p (readList readPrice)

def accumPriceCols : List Int → List Int → List Nat → List Int →
    Int → Int → Int → List PackedPrice → Option (List PackedPrice)
  | [], [], [], [], _, _, _, acc => some acc.reverse
  | d0 :: ds0, d1 :: ds1, c2 :: cs2, d3 :: ds3, p0, p1, p3, acc =>
      let n0 := p0 + d0
      let n1 := p1 + d1
      let n3 := p3 + d3
      if n0 < 0 || n1 < 0 || n3 < 0 then none
      else accumPriceCols ds0 ds1 cs2 ds3 n0 n1 n3 (⟨n0.toNat, n1.toNat, c2, n3.toNat⟩ :: acc)
  | _, _, _, _, _, _, _, _ => none

def pricesFromCols (p : Payload) : Option (List PackedPrice) := parse p fun c => do
  let (cnt, c) ← readNat c
  let (ds0, c) ← readMany readInt cnt c
  let (ds1, c) ← readMany readInt cnt c
  let (cs2, c) ← readMany readNat cnt c
  let (ds3, c) ← readMany readInt cnt c
  match accumPriceCols ds0 ds1 cs2 ds3 0 0 0 [] with
  | some rows => return (rows, c)
  | none => none


def PackedPrice.toLeaf (q : PackedPrice) (terms : List CapacityTerm) : LeafRow :=
  { fan := fun i => q.fanCode / 4^i.val % 4
    cap := if h : 0 < q.capId ∧ q.capId ≤ 10 then some ⟨q.capId-1,by omega⟩ else none
    priceCode := q.code
    terms := terms }

def packedCheck (tab : PriceTable) (terms : List CapacityTerm) (q : PackedPrice) : Bool :=
  decide (q.fanCode < 4^10 ∧ q.capId ≤ 10) && leafCheck tab (q.toLeaf terms)

theorem packed_sound {tab : PriceTable} {terms : List CapacityTerm} {q : PackedPrice}
    (hp : packedCheck tab terms q = true) : leafCheck tab (q.toLeaf terms) = true :=
  (Bool.and_eq_true_iff.mp hp).2

/-- Compact lexicographic ranks on the 560 unordered price triples and
924 joint records. The last argument of a joint record is distinguished. -/
def triangleIndex (x y z : ℕ) : ℕ :=
  let a := min x (min y z)
  let c := max x (max y z)
  let b := x+y+z-a-c
  (560 - ((16-a)*(15-a)*(14-a)/6)) +
    ((14-a)*(15-a)-(14-b)*(15-b))/2 + (c-b)
def sharedIndex (x y z : ℕ) : ℕ :=
  let a := min x y
  let b := max x y
  14 * (a*(23-a)/2 + (b-a)) + z

structure SparsePrices where
  unary : Array ℤ
  circle : Array ℤ
  ordinary : Array ℤ
  cut : Array ℤ
  triangle : Array ℤ
  shared : Array ℤ

def readPrices : Reader SparsePrices := fun cur => do
  let (u,c₁) ← readArray readInt cur
  let (c,c₂) ← readArray readInt c₁
  let (o,c₃) ← readArray readInt c₂
  let (t,c₄) ← readArray readInt c₃
  let (a,c₅) ← readArray readInt c₄
  let (h,c₆) ← readArray readInt c₅
  return (⟨u,c,o,t,a,h⟩,c₆)

def SparsePrices.table (s : SparsePrices) : PriceTable :=
  { circle := fun i => s.circle[i]?.getD 0
    unary := fun i => s.unary[i]?.getD 0
    intercept := fun i j => s.ordinary[11*i+j]?.getD 0
    cut := fun i j => s.cut[11*i+j]?.getD 0
    triangle := fun a b c => s.triangle[triangleIndex a b c]?.getD 0
    shared := fun a b c => s.shared[sharedIndex a b c]?.getD 0 }

def SparsePrices.valid (s : SparsePrices) : Bool :=
  decide (s.unary.size=14 ∧ s.circle.size=6 ∧ s.ordinary.size=66 ∧
    s.cut.size=66 ∧ s.triangle.size=560 ∧ s.shared.size=924)

end DiskCovering.N24.Lower.B14
