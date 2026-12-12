module

public import DiskCovering.N24.Lower.B14.CentralFootprint

@[expose] public section

namespace DiskCovering.N24.Lower.B14.InnerDispatch

open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B14.CentralWire

structure Route where
  size : ℕ
  digits : ℕ
  routes : Array ℕ

def readMove : Reader (ℕ×Move) := fun c => do
  let (k,c) ← readNat c
  let (b,c) ← readNat c
  let (v,c) ← readMany readNat 24 c
  if b≤1 then return ((k,⟨b==1,v.toArray⟩),c) else none

def readRoute : Reader Route := fun c => do
  let (k,c) ← readNat c
  let (w,c) ← readNat c
  let (rs,c) ← readArray readNat c
  return (⟨k,w,rs⟩,c)

end DiskCovering.N24.Lower.B14.InnerDispatch
