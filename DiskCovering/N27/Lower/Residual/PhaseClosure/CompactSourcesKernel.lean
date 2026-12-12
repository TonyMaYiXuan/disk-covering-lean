module

public import DiskCovering.N27.Lower.Residual.Posterior.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesKernel
open Posterior.PhaseClosure.CompactSourcesKernel (Packed)
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

structure Family (n : Nat) where
  count : Nat
  source : Fin count → Data
  auxiliary : Fin count → Data

def firstFamily : Family 15 := ⟨847, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.firstData, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.firstAuxiliary⟩
def secondFamily : Family 15 := ⟨2508, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.secondData, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.secondAuxiliary⟩
def prefixFamily : Family 16 := ⟨1155, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.prefixData, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.prefixAuxiliary⟩
def wheelFamily : Family 16 := ⟨6, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.wheelData, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.wheelAuxiliary⟩
def supportFamily : Family 15 := ⟨194, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.supportData, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.supportAuxiliary⟩

def entry {n : Nat} (family : Family n) : Parser (Nat × Packed n) := do
  let key ← fin family.count
  let c ← Posterior.PhaseClosure.CompactSourcesKernel.record n (family.source key) (family.auxiliary key)
  pure (key.val,c)

def decode {n : Nat} (family : Family n) (code : String) : Option (List (Nat × Packed n)) :=
  parseCompressed (list (entry family)) code

def entryCheck {n : Nat} (family : Family n) (row : Nat × Packed n) : Bool :=
  if h : row.1 < family.count then
    decide (row.2.source = family.source ⟨row.1,h⟩ ∧
      row.2.auxiliary = family.auxiliary ⟨row.1,h⟩) && row.2.check
  else false

def check {n : Nat} (family : Family n) (rows : List (Nat × Packed n)) : Bool :=
  rows.all (entryCheck family)

def RowExcluded {n : Nat} (family : Family n) (row : Nat × Packed n) : Prop :=
  ∀ i : Fin family.count, row.1 = i.val →
    DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n (family.source i) (family.auxiliary i)

theorem entry_excluded {n : Nat} (hn : 0 < n) (family : Family n) (row : Nat × Packed n)
    (hc : entryCheck family row = true) : RowExcluded family row := by
  intro i hi
  have hlt : row.1 < family.count := by simpa only [hi] using i.isLt
  have h : (row.2.source = family.source ⟨row.1,hlt⟩ ∧
      row.2.auxiliary = family.auxiliary ⟨row.1,hlt⟩) ∧ row.2.check = true := by
    simpa only [entryCheck,dite_eq_left hlt,Bool.and_eq_true,decide_eq_true_eq] using hc
  have index : (⟨row.1,hlt⟩ : Fin family.count) = i := Fin.ext hi
  have hs : row.2.source = family.source i := by simpa only [index] using h.1.1
  have ha : row.2.auxiliary = family.auxiliary i := by simpa only [index] using h.1.2
  rw [← hs, ← ha]
  intro R C hcount frame hframe source paths same
  exact row.2.excluded hn h.2 C hcount frame hframe source paths same

theorem checked_member {n : Nat} (hn : 0 < n) (family : Family n)
    (rows : List (Nat × Packed n)) (hc : check family rows = true)
    (row : Nat × Packed n) (hr : row ∈ rows) : RowExcluded family row :=
  entry_excluded hn family row (List.all_eq_true.mp hc row hr)

theorem complete_key {n : Nat} (family : Family n) (rows : List (Nat × Packed n))
    (excluded : ∀ row ∈ rows, RowExcluded family row) (i : Fin family.count)
    (hk : i.val ∈ rows.map Prod.fst) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n (family.source i) (family.auxiliary i) := by
  obtain ⟨row,hrow,hkey⟩ := List.mem_map.mp hk
  intro R C hcount frame hframe source paths same
  exact excluded row hrow i hkey C hcount frame hframe source paths same

/-- Ordered complete original-key coverage, independent of certificate type. -/
theorem complete {n : Nat} (family : Family n) (rows : List (Nat × Packed n))
    (covered : rows.map Prod.fst = List.range family.count)
    (excluded : ∀ row ∈ rows, RowExcluded family row) (i : Fin family.count) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n (family.source i) (family.auxiliary i) := by
  have hm : i.val ∈ rows.map Prod.fst := by rw [covered]; exact List.mem_range.mpr i.isLt
  intro R C hcount frame hframe source paths same
  exact complete_key family rows excluded i hm C hcount frame hframe source paths same

end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesKernel
