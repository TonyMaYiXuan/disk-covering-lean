module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N24.Lower.B14.CanonicalGuard
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N24.Lower.B14.GuardDispatch

open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B14.AnnularPacket DiskCovering.N24.Lower.B14.CanonicalGuard

structure Necklace where
  size : ℕ
  digits : ℕ
  outlets : Array ℕ

def readNecklace : Reader Necklace := fun c => do
  let (k,c) ← readNat c
  let (w,c) ← readNat c
  let (es,c) ← readMany readNat 15 c
  return (⟨k,w,es.toArray⟩,c)

def readHard : Reader (ℕ×ℕ) := fun c => do
  let (k,c) ← readNat c
  let (w,c) ← readNat c
  return ((k,w),c)

def entryWord {n : ℕ} (w : Fin n → ℕ) := Nat.ofDigits 4 (List.ofFn w)

def legal {n : ℕ} (w : Fin n → ℕ) : Bool :=
  let t : Ticket := ⟨n,entryWord w,0,0⟩
  let points := (Finset.univ : Finset (Fin n))
  let a (s : Fin n) := DiskCovering.N24.Lower.B14.CanonicalGuard.chunk t s.val
  let b := DiskCovering.N24.Lower.B14.CanonicalGuard.wideChunk (n:=n) t
  decide ((if n=8 then 7 else 6)≤(points.filter (fun i => 0<w i)).card) &&
  points.checkAll (fun i => decide ((b i).card≤6) && points.checkAll (fun j =>
    decide (((a i).card=4 → (a j).card=4 → ¬Disjoint (a i) (a j)) ∧
      ((b i).card=6 → (a j).card=4 → ¬Disjoint (b i) (a j)) ∧
      ((b i).card=6 → (b j).card=6 → ¬Disjoint (b i) (b j)))))

def cutDigit {n : ℕ} (w : Fin n → ℕ) (o : Fin n) (rev : Bool) (j : Fin n) : ℕ :=
  haveI := o.neZero
  w (if rev then o-j else o+j)

def allows (r : Necklace) (ear : ℕ) : Bool :=
  let t : Ticket := ⟨r.size,r.digits,ear,0⟩
  ear == 0 || (List.range r.size).any fun s => (List.range (DiskCovering.N24.Lower.B14.NoAttachment.width t s-1)).any fun h =>
    decide (ear=(DiskCovering.N24.Lower.B14.NoAttachment.startAt t s+h+1)%14+1)

end DiskCovering.N24.Lower.B14.GuardDispatch
