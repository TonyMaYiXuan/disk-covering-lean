module

public import DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Catalog
meta import DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Catalog
public import DiskCovering.N27.Lower.B15.Elimination.SupportRelabel
meta import DiskCovering.N27.Lower.B15.Elimination.SupportRelabel

@[expose] public section

namespace DiskCovering.N27.Lower.B15.Elimination.AdditionalPath.Residual.FifteenTwoEars
open DiskCovering.N27.Lower.Residual (Data)
open DiskCovering.N27.Lower.Residual
set_option maxRecDepth 200000
def indexCode : String := "BNBANMpvCqvCrvCsvCtvCuvCvvCwvCxvCyvCzvC0vC"
def parsedIndices := DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.parseCompressed
  (DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary.vector 12 (DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.fin 2549)) indexCode
def indices := parsedIndices.getD (fun _ => 0)
theorem indices_checked : parsedIndices.isSome=true := by native_decide
def certificates (i : Fin 12) : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 15 := CompactFarkas.Residual.CompactFarkasB15.entries (indices i)
theorem checked (i : Fin 12) : (certificates i).check=true := CompactFarkas.Residual.CompactFarkasB15.checked (indices i)

open Classification.BoundarySourceRealization
def next (i : Fin 15) : Fin 15 := finRotate 15 i
def prev (i : Fin 15) : Fin 15 := (finRotate 15).symm i
def offset (i : Fin 12) : Fin 15 := ⟨i.val+2,by omega⟩
def faces (i : Fin 12) : Finset (Finset ℕ) :=
  {{14,1},{(prev (offset i)).val,(next (offset i)).val}}
def relabel (base : Fin 15) : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data := ⟨false,base,false,0⟩
def rotation (base : Fin 15) : Fin 15 ≃ Fin 15 := DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.ownerEquiv (relabel base)
def frame (base : Fin 15) : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data 15 := DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.frame (relabel base)
theorem frame_valid (base : Fin 15) : (frame base).Valid :=
  DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.frame_valid (relabel base)

private theorem maps_checked : ∀ base : Fin 15,∀ i : Fin 12,
    (mapping (certificates i).data).check (faceGraph (rotation base) (frame base) (faces i))
      (certificates i).data=true := by native_decide
theorem map_checked (base : Fin 15) (i : Fin 12) :
    (mapping (certificates i).data).check (faceGraph (rotation base) (frame base) (faces i))
      (certificates i).data=true := maps_checked base i

theorem rotation_zero (base : Fin 15) : rotation base 0=base := by
  have h : ∀ base : Fin 15,rotation base 0=base := by native_decide
  exact h base
theorem rotation_next (base i : Fin 15) : rotation base (next i)=next (rotation base i) := by
  have h : ∀ base i : Fin 15,rotation base (next i)=next (rotation base i) := by native_decide
  exact h base i
theorem rotation_prev (base i : Fin 15) : rotation base (prev i)=prev (rotation base i) := by
  have h : ∀ base i : Fin 15,rotation base (prev i)=prev (rotation base i) := by native_decide
  exact h base i
theorem distinct_positions (i j : Fin 15) (h : i≠j) :
    j=next i ∨ i=next j ∨ ∃ p : Fin 12,rotation i (offset p)=j := by
  have complete : ∀ i j : Fin 15,i≠j →
      j=next i ∨ i=next j ∨ ∃ p : Fin 12,rotation i (offset p)=j := by native_decide
  exact complete i j h


end DiskCovering.N27.Lower.B15.Elimination.AdditionalPath.Residual.FifteenTwoEars
