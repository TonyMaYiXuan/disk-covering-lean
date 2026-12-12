module

public import DiskCovering.N28.Lower.Energy.Network
public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

/-! The reduced Hermitian form of the B15 leaf and B16 unmarked SSO sources.
Both use actual ordered owner and shell cycles. The two cases differ in their
price layout, face rounding, anchor chord term, and area budget. -/
namespace DiskCovering.N28.Lower.Energy.Area.Annulus
open Geometry.Basic (length)

open DiskCovering.N28.Lower.Energy.Area.IntegerGram DiskCovering.N28.Lower.Energy.Area.Forms

inductive Family
  | leaf15 | weak16
  deriving DecidableEq

def Family.owners : Family → Nat
  | .leaf15 => 15
  | .weak16 => 16

def Family.denom : Family → Int
  | .leaf15 => 1000000
  | .weak16 => 10000000

def Family.factor : Family → Int
  | .leaf15 => 1000000000
  | .weak16 => 1

structure Source where
  word : List Nat
  prices : Array Int
  deriving DecidableEq

namespace Weak

def siteAt (i : Nat) : DiskCovering.N28.Lower.Energy.Area.Network.Site := Fin.ofNat 86 i
def cycle (offset n : Nat) : List DiskCovering.N28.Lower.Energy.Area.Network.Arc := List.ofFn fun i : Fin n =>
  ⟨siteAt (offset+i.val),siteAt (offset+(i.val+1)%n),1⟩
def atOwner (s : Source) (i : Fin 16) : List DiskCovering.N28.Lower.Energy.Area.Network.Charge :=
  let base := 32+3*s.word.length
  [.equalPair (siteAt i.val) (siteAt (16+i.val)) (siteAt (16+(i.val+1)%16))
    (s.prices.getD (2*i.val) 0+16) (s.prices.getD (2*i.val+1) 0+16) 1,
   .diagonal (siteAt i.val) (s.prices.getD (base+i.val) 0+16)]

def support (w : List Nat) (j : Fin w.length) : Fin 16 :=
  Fin.ofNat 16 ((w.take (j.val+1)).sum)

def atShell (s : Source) (j : Fin s.word.length) : DiskCovering.N28.Lower.Energy.Area.Network.Charge :=
  let p := 32+3*j.val
  .face (siteAt (32+j.val)) (siteAt (16+(support s.word j).val))
    (siteAt (32+(j.val+1)%s.word.length)) (s.prices.getD p 0+16)
    (s.prices.getD (p+1) 0+16) (s.prices.getD (p+2) 0+16) 1

def triangleCap : ℚ := 129903810568 / 100000000000

def tails (s : Source) : List DiskCovering.N28.Lower.Energy.Area.Network.Charge :=
  let base := 48+3*s.word.length
  [.upperArea (cycle 16 16) (s.prices.getD base 0).toNat (38*triangleCap-27/100),
   .upperArea (cycle 32 s.word.length) (s.prices.getD (base+1) 0).toNat (((22:ℚ)-s.word.length)*triangleCap),
   .winding (cycle 0 16) 2000000]

def list (s : Source) : List DiskCovering.N28.Lower.Energy.Area.Network.Charge :=
  ((List.ofFn (atOwner s)).flatten ++ List.ofFn (atShell s)) ++ tails s

def valid (s : Source) : Bool :=
  let k := s.word.length
  let r := fun i => s.prices.getD i 0
  let b := 32+3*k
  decide (10≤k ∧ k≤11 ∧ s.word.sum=16 ∧ (∀ g∈s.word,g≤3) ∧
    s.prices.size=b+18 ∧ 0≤r (b+16) ∧ 0≤r (b+17) ∧
    (∀ i : Fin 16,0≤r (2*i.val)+r (2*i.val+1)+32) ∧
    ∀ j : Fin k,0<r (32+3*j.val)+r (32+3*j.val+1)+r (32+3*j.val+2)+48)
end Weak

namespace Leaf
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle triangleCap)

def scale := (DiskCovering.N28.Lower.Energy.Area.Annulus.Family.factor .leaf15).toNat

def atOwner (s : Source) (i : Fin 15) : List DiskCovering.N28.Lower.Energy.Area.Network.Charge :=
  let base := 32+3*s.word.length
  [.equalPair (siteAt i.val) (siteAt (15+i.val)) (siteAt (15+(i.val+1)%15))
    (s.prices.getD (2*i.val) 0) (s.prices.getD (2*i.val+1) 0) scale,
   .diagonal (siteAt i.val) ((DiskCovering.N28.Lower.Energy.Area.Annulus.Family.factor .leaf15)*s.prices.getD (base+i.val) 0)]

def support (w : List Nat) (j : Fin w.length) : Fin 15 :=
  Fin.ofNat 15 ((w.take (j.val+1)).sum)

def atShell (s : Source) (i : Fin s.word.length) : DiskCovering.N28.Lower.Energy.Area.Network.Charge :=
  let p := 30+3*i.val
  .face (siteAt (30+i.val)) (siteAt (15+(support s.word i).val))
    (siteAt (30+(i.val+1)%s.word.length)) (s.prices.getD p 0)
    (s.prices.getD (p+1) 0) (s.prices.getD (p+2) 0) scale

def tails (s : Source) : List DiskCovering.N28.Lower.Energy.Area.Network.Charge :=
  let p := 30+3*s.word.length
  [.upperArea (cycle 15 15) (scale*(s.prices.getD p 0).toNat) (39*triangleCap-81/50),
   .upperArea (cycle 30 s.word.length) (scale*(s.prices.getD (p+1) 0).toNat) (((22:ℚ)-s.word.length)*triangleCap),
   .lowerArea (cycle 0 15) (scale*(DiskCovering.N28.Lower.Energy.Area.Annulus.Family.denom .leaf15).toNat) DiskCovering.N28.Lower.Energy.Area.AnchorGaps.lower]

def list (s : Source) : List DiskCovering.N28.Lower.Energy.Area.Network.Charge :=
  (List.ofFn (atOwner s)).flatten ++ List.ofFn (atShell s) ++ tails s

def valid (s : Source) : Bool :=
  let k := s.word.length
  let p := 30+3*k
  let r := fun i => s.prices.getD i 0
  decide (10≤k ∧ k≤11 ∧ s.word.sum=15 ∧ (∀ g∈s.word,g≤3) ∧ s.prices.size=p+17 ∧
    0≤r p ∧ 0≤r (p+1) ∧ (∀ i : Fin 15,0≤r (2*i.val) ∧ 0≤r (2*i.val+1)) ∧
    ∀ i : Fin k,0≤r (30+3*i.val) ∧ 0≤r (30+3*i.val+1) ∧ 0≤r (30+3*i.val+2))
end Leaf

/-- The weak16 word is exposed as a list indexed by the actual boundary
and shell slots. The order, price padding and two area prices follow the
source. Every index lies below 43 by the family length check. -/
def charges (f : Family) (s : Source) : Option (List DiskCovering.N28.Lower.Energy.Area.Network.Charge) :=
  match f with
  | .leaf15 => if Leaf.valid s then some (Leaf.list s) else none
  | .weak16 => if Weak.valid s then some (Weak.list s) else none

/-- The strict rational ceiling is rounded toward the interior of the winding
bound in the offline certificate generator and the offline certificate generator, respectively. -/
def ceiling : Family → ℚ
  | .leaf15 => 3035 / 1000
  | .weak16 => 317417 / 100000

def sourcePrice (f : Family) (s : Source) : ℚ := Id.run do
  let b := f.owners
  let k := s.word.length
  let rods := 2*b + 3*k
  let read := fun i => s.prices.getD i 0
  let pad : Int := if f == .weak16 then 16 else 0
  let legs := ((List.range rods).map fun i => read i + pad).sum
  let diag := ((List.range b).map fun i =>
    (if f == .weak16 then read (rods+i) else read (rods+2+i)) + pad).sum
  let mu := fun i => if f == .weak16 then read (rods+b+i) else read (rods+i)
  let A : ℚ := 129903810568 / 100000000000
  let U : ℚ := 11286249561 / 50000000000
  let co : ℚ := if f == .weak16 then 38*A - 27/100 else 39*A - 81/50
  let budget : ℚ := legs + co*(mu 0 : ℚ) + ((22 : ℚ)-k)*A*(mu 1 : ℚ)
  return (U^2*budget+diag)/(f.denom : ℚ)

structure Row where
  source : Source

abbrev Parser (α : Type) := StateT Exact.Certificate.CompactData.Cursor Option α

def readRow : Parser Row := do
  let word ← Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat
  let prices ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt
  return ⟨⟨word,prices⟩⟩

def decode (p : Exact.Certificate.CompactData.Payload) := Exact.Certificate.CompactData.parse p (Exact.Certificate.CompactData.readList readRow)

def asNetwork (_r : Row) (qs : List DiskCovering.N28.Lower.Energy.Area.Network.Charge) : DiskCovering.N28.Lower.Energy.Area.Network.Row :=
  ⟨0,qs,.schur⟩

def check (f : Family) (r : Row) : Bool :=
  match charges f r.source with
  | none => false
  | some qs => decide (sourcePrice f r.source < ceiling f) && DiskCovering.N28.Lower.Energy.Area.Network.check (asNetwork r qs)

def Valid (f : Family) (r : Row) : Prop :=
  sourcePrice f r.source < ceiling f ∧
  ∃ qs, charges f r.source = some qs ∧
    ∀ z : DiskCovering.N28.Lower.Energy.Area.Network.Site → Point, ¬ (∀ q ∈ qs, q.Physical z)

theorem check_sound (f : Family) (r : Row) (h : check f r = true) : Valid f r := by
  cases ht : charges f r.source with
  | none => simp [check,ht] at h
  | some qs =>
    rw [check,ht] at h
    obtain ⟨hp,hg⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true hp,qs,ht,DiskCovering.N28.Lower.Energy.Area.Network.excludes (asNetwork r qs) hg⟩

def accepts (f : Family) (p : Exact.Certificate.CompactData.Payload) (words : List (List Nat)) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.map (fun r => r.source.word) = words) && rs.all (check f)

structure Block (f : Family) (words : List (List Nat)) extends Exact.Certificate.IndexedBlocks.DecodedBlock decode where
  original_words : rows.map (fun r => r.source.word) = words
  valid_rows : ∀ r ∈ rows, Valid f r

def checked (f : Family) (p : Exact.Certificate.CompactData.Payload) (words : List (List Nat))
    (h : accepts f p words = true) : Block f words := by
  cases hd : decode p with
  | none => simp [accepts,hd] at h
  | some rs =>
    rw [accepts,hd] at h
    obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨⟨p,rs,by simp [hd],by simp [hd]⟩, of_decide_eq_true hw,
      fun r hm => check_sound f r (List.all_eq_true.mp hr r hm)⟩

private def unpackWord (code : Nat) : List Nat :=
  let len := code / 4194304
  let bits := code % 4194304
  List.ofFn fun i : Fin len => (bits / 4 ^ (len - 1 - i.val)) % 4

@[no_expose] def wordsStream (stream : DiskCovering.Exact.Certificate.CompactStream.Payload) : List (List Nat) :=
  match stream.decode with
  | none => []
  | some arr => arr.toList.map fun x => unpackWord x.toNat

@[no_expose] def streamPayload (f : Family) (scale : Int)
    (words : List (List Nat)) (prices : DiskCovering.Exact.Certificate.CompactStream.Payload) :
    Exact.Certificate.CompactData.Payload :=
  let isWeak := match f with | .weak16 => true | .leaf15 => false
  let res := match prices.decode with
    | none => (0, "")
    | some flat => (Lower.NativeKernel.annulusPayloadOfArray isWeak scale words flat).getD (0, "")
  ⟨res.1, res.2⟩

end DiskCovering.N28.Lower.Energy.Area.Annulus
