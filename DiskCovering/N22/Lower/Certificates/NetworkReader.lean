module

public import DiskCovering.N22.Lower.Certificates.AngleTransport
public import DiskCovering.N22.Lower.Certificates.FaceRodTransport
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N22.Lower.Certificates.NetworkReader

open Exact.Certificate.CompactStream

abbrev Read (α : Type) := StateT Cursor Option α

def bounded (n : ℕ) : Read (Fin n) := do
  let i ← readNat
  if h : i < n then pure ⟨i, h⟩ else failure

def rational : Read ℚ := do
  let a ← readInt
  let b ← readNat
  if b = 0 then failure else pure ((a : ℚ) / b)

def bit : Read Bool := do
  match ← readNat with
  | 0 => pure false
  | 1 => pure true
  | _ => failure

def vector {α : Type} (n : ℕ) (parseOne : Read α) : Read (Fin n → α) := do
  let values ← readMany parseOne n
  let data := values.toArray
  if h : data.size = n then
    return fun i => data[i.val]'(h.symm ▸ i.isLt)
  else failure

def pair {α β : Type} (a : Read α) (b : Read β) : Read (α × β) := do
  return (← a, ← b)

def angle (n : ℕ) (q : Read ℚ) : Read (DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.Pair n) := do
  let bound : Read DiskCovering.Exact.Interval.Bounds := do return ⟨← q, ← q⟩
  return ⟨← q, ← q, ← q, ← q, ← vector n q, ← bound, ← bound, ← bound⟩

def rod (v : ℕ) (q : Read ℚ) : Read (DiskCovering.N22.Lower.Exact.RationalSchurCertificate.Rod v) := do
  return ⟨← bounded v, ← bounded v, ← q⟩

structure Data (v r t n f c s b : ℕ) where
  energy : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f n
  face : Fin s → Fin 3 → Fin c
  boundary : Fin b → Fin n × Fin c
  transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate energy

/-- The record header binds dimensions and the ordinal within the catalog.
The dictionary only contains rationals with strictly positive denominators.
A malformed index, flag, truncated field or trailing word fails decoding. -/
def record (key v r t n f c s b : ℕ) : Read (Data v r t n f c s b) := do
  let header ← readMany readNat 9
  if header != [key, v, r, t, n, f, c, s, b] then failure
  let dictionary ← readArray rational
  let q : Read ℚ := do
    let i ← bounded dictionary.size
    return dictionary[i.val]'i.isLt
  let rods ← vector r (rod v q)
  let pivots ← readList (bounded v)
  let boundaryRods ← vector t (rod v q)
  let angles ← vector t (angle n q)
  let matrix ← vector n (vector n q)
  let factor ← vector n (vector n q)
  let facet ← vector f (vector n q)
  let multiplier ← vector f (vector f q)
  let margin ← q
  let cap ← q
  if cap != 63312864959 / 250000000000 then failure
  let target ← q
  let energy : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f n :=
    ⟨rods, pivots, boundaryRods, angles, matrix, facet, ⟨factor, multiplier, margin⟩, cap, target⟩
  let faces ← vector s (vector 3 (bounded c))
  let edges ← vector b (pair (bounded n) (bounded c))
  let pins ← vector v (vector n q)
  let reflected ← vector t bit
  let lower ← vector t (vector f q)
  let upper ← vector t (vector f q)
  return ⟨energy, faces, edges, ⟨pins, reflected, lower, upper⟩⟩

end DiskCovering.N22.Lower.Certificates.NetworkReader
