module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B17.HighDegree.Locations
abbrev Locator := ℕ×ℕ
def readLocator : StateT Exact.Certificate.CompactStream.Cursor Option Locator := do
  return (←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readNat)
def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Locator) := Exact.Certificate.CompactStream.parse p
  (Exact.Certificate.CompactStream.readList readLocator)
def bounded (p : Locator) := decide (p.2<2^17)
def check (p : Exact.Certificate.CompactStream.Payload) (n : ℕ) := match decode p with
  | none=>false
  | some a=>decide (a.length=n) && a.all bounded
def provider (p : Exact.Certificate.CompactStream.Payload) (n : ℕ) (h : check p n=true) :
    {l : List Locator // l.all bounded=true}:=by
  refine ⟨(decode p).getD [],?_⟩
  cases eq:decode p with
  | none=>simp [check,eq] at h
  | some a =>
    have verdict : (decide (a.length = n) && a.all bounded) = true := by
      simpa only [check, eq] using h
    exact (Bool.and_eq_true_iff.mp verdict).2
end DiskCovering.N30.Lower.B17.HighDegree.Locations
