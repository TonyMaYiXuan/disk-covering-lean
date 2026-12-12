module

public import DiskCovering.N29.Lower.Residual.Bridge.StrictRepresentative
meta import DiskCovering.N29.Lower.Residual.Bridge.StrictRepresentative

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open DiskCovering.N29.Lower.Classification
open scoped Classical
noncomputable section

/-- A row is only entered after the original address table has identified one of the 1997
signed or mixed-port sources. Four excluded pure rows never require a second calculation. -/
def payable (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) : Bool :=
  if DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.inBank i then
    decide (i=67 ∨ i=114 ∨ i=662 ∨ i=2670 ∨ i=3300) || automatic i
  else true

def checkRange (first count : ℕ) : Bool :=
  (List.range count).all (fun j =>
    if h : first+j<8204 then payable ⟨first+j,h⟩ else true)

@[no_expose] def payableFast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) : Bool :=
  if DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.inBank i then
    decide (i=67 ∨ i=114 ∨ i=662 ∨ i=2670 ∨ i=3300) || automaticFast i
  else true

theorem payable_of_fast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (h : payableFast i = true) : payable i = true := by
  unfold payableFast at h
  unfold payable
  by_cases hb : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.inBank i
  · simp only [hb, ↓reduceIte, Bool.or_eq_true] at h ⊢
    rcases h with hexc | haut
    · exact Or.inl hexc
    · exact Or.inr (automatic_of_fast i haut)
  · simp only [hb, ↓reduceIte] at h ⊢

@[no_expose] def checkRangeFast (first count : ℕ) : Bool :=
  (List.range count).all (fun j =>
    if h : first + j < 8204 then payableFast ⟨first + j, h⟩ else true)

theorem payable_of_checkRangeFast {first count : ℕ} (h : checkRangeFast first count = true)
    (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (hlo : first ≤ i.val) (hhi : i.val < first + count) : payable i = true := by
  unfold checkRangeFast at h
  rw [List.all_eq_true] at h
  have hj : i.val - first ∈ List.range count := List.mem_range.mpr (by omega)
  have h1 := h (i.val - first) hj
  have hk : first + (i.val - first) < 8204 := by omega
  simp only [hk, ↓reduceDIte] at h1
  have heq : (⟨first + (i.val - first), hk⟩ : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) = i := Fin.ext (by dsimp only; omega)
  rw [heq] at h1
  exact payable_of_fast i h1

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
