module

public import DiskCovering.N12.Lower.Classification.PartitionEdgeGlue
public import DiskCovering.N12.Lower.Classification.InteriorCardinality

@[expose] public section

/-! Actual bad-child construction for every ordered pair of source
states and every prescribed subset of interior labels. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped Classical

noncomputable section

namespace BadChildren
open DiskCovering.Geometry.Basic (length)

variable {B I : ℕ}

def labelSet (x : BadChildren B I) : Finset (Fin (I-1)) := x.2.1.val

theorem labelSet_card (x : BadChildren B I) : x.labelSet.card = x.1.val :=
  (Finset.mem_powersetCard.mp x.2.1.property).2

theorem split_eq (x : BadChildren B I) : x.1.val+(I-1-x.1.val) = I-1 := by
  have hx := x.1.is_lt
  omega

theorem leftLegal (x : BadChildren B I) : LegalDisk 3 x.1.val x.2.2.1.faces :=
  DiskCovering.N12.Lower.Classification.CountedState.faces_legal (by decide) x.2.2.1

theorem rightLegal (hB : 3 ≤ B) (x : BadChildren B I) :
    LegalDisk B (I-1-x.1.val) x.2.2.2.faces :=
  DiskCovering.N12.Lower.Classification.CountedState.faces_legal hB x.2.2.2

def leftSystem (hB : 3 ≤ B) (x : BadChildren B I) :
    Fin x.2.2.1.faces.length → Finset (Fin ((B+1)+(I-1))) :=
  DiskCovering.N12.Lower.Classification.BadPartitionGlue.leftSystem x.labelSet x.labelSet_card hB x.leftLegal

def rightSystem (hB : 3 ≤ B) (x : BadChildren B I) :
    Fin x.2.2.2.faces.length → Finset (Fin ((B+1)+(I-1))) :=
  DiskCovering.N12.Lower.Classification.BadPartitionGlue.rightSystem x.labelSet x.labelSet_card (x.rightLegal hB)

def gluedSystem (hB : 3 ≤ B) (x : BadChildren B I) :
    Fin x.2.2.1.faces.length ⊕ Fin x.2.2.2.faces.length → Finset (Fin ((B+1)+(I-1))) :=
  DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.unionFaces (x.leftSystem hB) (x.rightSystem hB)

theorem gluedCard (hB : 3 ≤ B) (x : BadChildren B I)
    (f : Fin x.2.2.1.faces.length ⊕ Fin x.2.2.2.faces.length) :
    (x.gluedSystem hB f).card = 3 :=
  DiskCovering.N12.Lower.Classification.BadPartitionGlue.glued_card x.labelSet x.labelSet_card hB x.leftLegal (x.rightLegal hB) f

def gluedFaces (hB : 3 ≤ B) (x : BadChildren B I) : List DiskCovering.N12.Lower.Energy.Metric.Face :=
  DiskCovering.N12.Lower.Classification.ComplexTable.rows (x.gluedSystem hB) (x.gluedCard hB)

theorem gluedLegal (hB : 3 ≤ B) (x : BadChildren B I) :
    LegalDisk (B+1) (I-1) (x.gluedFaces hB) :=
  DiskCovering.N12.Lower.Classification.BadPartitionGlue.legal x.labelSet x.labelSet_card hB x.leftLegal (x.rightLegal hB)

theorem glued_old_edge (hB : 3 ≤ B) (x : BadChildren B I) :
    HasFacePair (x.gluedFaces hB) 0 (B-1) :=
  DiskCovering.N12.Lower.Classification.BadPartitionGlue.old_root_edge_exists x.labelSet x.labelSet_card hB x.leftLegal (x.rightLegal hB)

end BadChildren

/-- The finite bad-child map uses both actual source states and the
requested complete interior-label subset. -/
def badGlue {B I : ℕ} (hB : 3 ≤ B) (_hI : 0 < I) (x : BadChildren B I) :
    BadChildStates B I :=
  ⟨LegalState.ofFaces (x.gluedLegal hB),
    (hasFacePair_perm (LegalState.faces_perm_ofFaces (x.gluedLegal hB)) 0 (B-1)).mpr
      (x.glued_old_edge hB)⟩


end
end DiskCovering.N12.Lower.Classification
