module

public import DiskCovering.N17.Lower.Classification.Kernel6Certificate
meta import DiskCovering.N17.Lower.Classification.Kernel6Certificate

@[expose] public section

/-! The boundary of the three six-site templates is their cycle, for every
rotation and reflection of the labels.  A materialized array avoids
recomputing a template for every edge; only unordered pairs are checked.
The final theorem is stated using the original triangle-set definition. -/

namespace DiskCovering.N17.Lower.Classification

open Geometry.FiniteComplex.FiniteTriangleFan
open scoped BigOperators Classical

def templateState (kind : Fin 3) (shift : Fin 6) (reflected : Bool) :
    Kernel6Certificate.State := fun j =>
  if ∃ k : Fin 4, vertices (Kernel6Certificate.slots j) =
      (vertices (Kernel6Certificate.template kind k)).image
        (Kernel6Certificate.dihedral shift reflected) then 1 else 0

/-- Materialize each of the 36 actual finite template states once. -/
def templateCheck6 (kind : Fin 3) (shift : Fin 6) (reflected : Bool) : Bool :=
  let values := Array.ofFn (templateState kind shift reflected)
  decide (∀ (u v : Fin 6), u < v →
    (Kernel6Certificate.multiplicity (fun j => values.getD j.val 0) u v = 1 ↔
      u = finRotate 6 v ∨ v = finRotate 6 u))

private theorem templateCheck6_all :
    ∀ (kind : Fin 3) (shift : Fin 6) (reflected : Bool),
      templateCheck6 kind shift reflected = true := by native_decide

theorem templateMultiplicity6_one :
    ∀ (kind : Fin 3) (shift : Fin 6) (reflected : Bool) (u v : Fin 6), u ≠ v →
      (Kernel6Certificate.multiplicity (templateState kind shift reflected) u v = 1 ↔
        u = finRotate 6 v ∨ v = finRotate 6 u) := by
  intro kind shift reflected u v hne
  have hc := templateCheck6_all kind shift reflected
  unfold templateCheck6 at hc
  have sorted := of_decide_eq_true hc
  have heq : (fun j : Fin 20 => (Array.ofFn (templateState kind shift reflected)).getD j.val 0) =
      templateState kind shift reflected := by
    funext j
    simp
  rw [heq] at sorted
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact sorted u v huv
  · have hm : Kernel6Certificate.multiplicity (templateState kind shift reflected) u v =
        Kernel6Certificate.multiplicity (templateState kind shift reflected) v u := by
      unfold Kernel6Certificate.multiplicity
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro j _
      exact and_congr_right' and_comm
    rw [hm, or_comm]
    exact sorted v u hvu

end DiskCovering.N17.Lower.Classification
