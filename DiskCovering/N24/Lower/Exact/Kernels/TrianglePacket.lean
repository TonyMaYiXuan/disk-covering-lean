module

public import DiskCovering.N24.Lower.Exact.Kernels.TriangleCertificate
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.Kernels.TrianglePacket
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice

structure Keyed where
  family : ℕ
  source : ℕ
  cornerIndex : ℕ
  proof : Certificate

def denom : ℚ := 1000000000000000000000000

def readCorner : Reader Corner := fun c => do
  let (ref,c) ← readNat c
  let (p,c) ← readInt c
  let (slo,c) ← readInt c
  let (shi,c) ← readInt c
  let (clo,c) ← readInt c
  let (chi,c) ← readInt c
  return (⟨(ref:ℚ)/denom,(p:ℚ)/denom,
    ⟨(slo:ℚ)/denom,(shi:ℚ)/denom⟩,⟨(clo:ℚ)/denom,(chi:ℚ)/denom⟩⟩,c)

def readRow : Reader Keyed := fun c => do
  let (f,c) ← readNat c
  let (row,c) ← readNat c
  let (face,c) ← readNat c
  let (a,c) ← readCorner c
  let (b,c) ← readCorner c
  let (d,c) ← readCorner c
  let (m,c) ← readInt c
  let (K,c) ← readInt c
  return (⟨f,row,face,⟨a,b,d,(m:ℚ)/denom,(K:ℚ)/1000000000000⟩⟩,c)

def decode (p : Payload) := Exact.Certificate.CompactStream.parse p (readList readRow)
def check (k : Keyed) := k.proof.check

theorem sound (k : Keyed) (h : check k = true)
    {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hsum : a+b+c=Real.pi) :
    area a b c + (k.proof.a.price:ℝ)*a+(k.proof.b.price:ℝ)*b+(k.proof.c.price:ℝ)*c ≤ (k.proof.upper:ℝ) :=
  certificate_sound k.proof h ha hb hc hsum

end DiskCovering.N24.Lower.Exact.Kernels.TrianglePacket
