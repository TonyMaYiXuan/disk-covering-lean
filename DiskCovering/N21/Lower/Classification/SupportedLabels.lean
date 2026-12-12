module

public import DiskCovering.N21.Lower.Classification.GuardWordReindex
public import DiskCovering.N21.Lower.Classification.RealVoronoi

@[expose] public section

/-!
One physical labeling of the supported inner cycle.  This transportation
record stores only actual centers, actual common faces and their true
memberships.  Reindexing moves the complete inner cycle and the complete
outer owner frame together, including the reflected support-edge shift.
The actual mixed annulus constructs this record in ResidualBranches.
-/

namespace DiskCovering.N21.Lower.Classification

open DiskCovering.N21.Lower.Classification.GuardWordReindex
open scoped BigOperators
noncomputable section

namespace SupportedLabels

variable {R : ℝ} (D : StrictVoronoiCover R)
    {B k : ℕ} [NeZero B] [NeZero k] (hB : D.B=B)

def owner (frame : Fin B) (reversed : Bool) (i : Fin B) : Fin D.m :=
  D.boundary.owner (Fin.cast hB.symm (ownerIndex frame reversed i))

end SupportedLabels

/-- The original support faces of one actual cycle in one common frame. -/
structure SupportedLabels {R : ℝ} (D : StrictVoronoiCover R)
    {B k : ℕ} [NeZero B] [NeZero k] (hB : D.B=B)
    (s : Fin k→ℕ) where
  inner : Fin k→Fin D.m
  support : Fin k→D.Face
  frame : Fin B
  reversed : Bool
  owner_mem : ∀ i,
    SupportedLabels.owner D hB frame reversed
      (GuardWordGeometry.mark B (NeZero.pos B) s i)∈(support i).val
  first_mem : ∀ i,inner i∈(support i).val
  second_mem : ∀ i,inner (i+1)∈(support i).val

namespace SupportedLabels

variable {R : ℝ} {D : StrictVoronoiCover R}
    {B k : ℕ} [NeZero B] [NeZero k] {hB : D.B=B}
    {s : Fin k→ℕ} (L : SupportedLabels D hB s)

/-- Equality of a finite word retains every physical site and face. -/
def castWord {t : Fin k→ℕ} (h : s=t) : SupportedLabels D hB t where
  inner := L.inner
  support := L.support
  frame := L.frame
  reversed := L.reversed
  owner_mem := by
    intro i
    rw [← h]
    exact L.owner_mem i
  first_mem := L.first_mem
  second_mem := L.second_mem

@[simp] theorem castWord_inner {t : Fin k→ℕ} (h : s=t) (i : Fin k) :
    (L.castWord h).inner i=L.inner i := rfl

@[simp] theorem castWord_support {t : Fin k→ℕ} (h : s=t) (i : Fin k) :
    (L.castWord h).support i=L.support i := rfl

theorem ring_edge_first (o : Fin k) (r : Bool) (i : Fin k) :
    ringIndex o r i=if r then edgeIndex o r i+1 else edgeIndex o r i := by
  cases r <;> simp only [ringIndex,edgeIndex,Bool.false_eq_true,
    ite_false,ite_true]; abel

theorem ring_edge_second (o : Fin k) (r : Bool) (i : Fin k) :
    ringIndex o r (i+1)=if r then edgeIndex o r i else edgeIndex o r i+1 := by
  cases r <;> simp only [ringIndex,edgeIndex,Bool.false_eq_true,
    ite_false,ite_true] <;> abel

/-- Common inner rotation/reflection with its forced owner-frame change.
The equality of every prefix is supplied by the pure, exhaustive word
identity; each face remains literally the original physical face. -/
def reindex (o : Fin k) (r : Bool)
    (hp : DiskCovering.N21.Lower.Classification.GuardWordReindex.Properties (NeZero.pos B) s o r) :
    SupportedLabels D hB (word s o r) where
  inner := fun i=>L.inner (ringIndex o r i)
  support := fun i=>L.support (edgeIndex o r i)
  frame := ownerIndex L.frame L.reversed
    (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark B (NeZero.pos B) s (edgeIndex o r 0))
  reversed := Bool.xor L.reversed r
  owner_mem := by
    intro i
    have hi := L.owner_mem (edgeIndex o r i)
    unfold owner at hi ⊢
    rw [hp.2.2 i,owner_comp] at hi
    exact hi
  first_mem := by
    intro i
    rw [ring_edge_first o r i]
    cases r
    · simpa using L.first_mem (edgeIndex o false i)
    · simpa using L.second_mem (edgeIndex o true i)
  second_mem := by
    intro i
    rw [ring_edge_second o r i]
    cases r
    · simpa using L.second_mem (edgeIndex o false i)
    · simpa using L.first_mem (edgeIndex o true i)

@[simp] theorem reindex_inner (o : Fin k) (r : Bool)
    (hp : DiskCovering.N21.Lower.Classification.GuardWordReindex.Properties (NeZero.pos B) s o r) (i : Fin k) :
    (L.reindex o r hp).inner i=L.inner (ringIndex o r i) := rfl

@[simp] theorem reindex_support (o : Fin k) (r : Bool)
    (hp : DiskCovering.N21.Lower.Classification.GuardWordReindex.Properties (NeZero.pos B) s o r) (i : Fin k) :
    (L.reindex o r hp).support i=L.support (edgeIndex o r i) := rfl

end SupportedLabels
end
end DiskCovering.N21.Lower.Classification
