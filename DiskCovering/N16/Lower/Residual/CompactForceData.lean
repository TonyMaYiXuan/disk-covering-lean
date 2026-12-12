module

public import DiskCovering.N16.Lower.Residual.ForceCertificate
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N16.Lower.Residual.Forest
open DiskCovering.Exact.Certificate.CompactStream

def readRod : Reader RodForce := fun c => do
  let (source, c) ← readNat c
  let (target, c) ← readNat c
  let (x, c) ← readInt c
  let (y, c) ← readInt c
  let (bound, c) ← readNat c
  return (⟨source, target, ⟨x, y⟩, bound⟩, c)

def readCap : Reader Cap := fun c => do
  let (lam, c) ← readNat c
  let (x, c) ← readInt c
  let (y, c) ← readInt c
  let (offset, c) ← readInt c
  let (bound, c) ← readNat c
  return (⟨lam, ⟨x, y⟩, offset, bound⟩, c)

def readForceCertificate : Reader ForceCertificate := fun c => do
  let (boundary, c) ← readNat c
  let (rods, c) ← readList readRod c
  let (caps, c) ← readList readCap c
  return (⟨boundary, rods, caps⟩, c)

def forceCertificateFromCompact (p : Payload) : ForceCertificate :=
  (parse p readForceCertificate).getD ⟨0, [], []⟩

theorem forceCertificateFromCompact_decoded (p : Payload)
    (h : (forceCertificateFromCompact p).check = true) :
    (parse p readForceCertificate).isSome = true := by
  cases hp : parse p readForceCertificate with
  | none => simp [forceCertificateFromCompact, hp, ForceCertificate.check] at h
  | some _ => rfl

end DiskCovering.N16.Lower.Residual.Forest
