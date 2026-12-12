module

public import DiskCovering.N17.Lower.Classification.ActiveRing
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence

@[expose] public section

/-! Move the cut of an actual B12 active-owner ring.

The new ring is reconstructed from the same genuine ears of the same
cover.  Successor uniqueness proves that it is exactly the requested
cyclic permutation, retaining the precise ear-prefix owner formula.
-/

namespace DiskCovering.N17.Lower.Classification.PreparedCover

open Geometry.FiniteComplex.FiniteDirectedCycles Geometry.FiniteComplex.FiniteCyclicRecurrence

noncomputable section

variable {ρ : ℝ} {G : PreparedCover ρ}

namespace ActiveOuterRing

variable (R : G.ActiveOuterRing) (hB : G.boundary.count = 12)
  (p : Equiv.Perm (Fin R.count))
  (hp : ∀ i,p (finRotate R.count i) = finRotate R.count (p i))

def rebase : G.ActiveOuterRing :=
  G.activeOuterRing hB (R.outer (p ⟨0,R.count_pos⟩)) (R.outer_active _)

theorem rebase_count : (R.rebase hB p).count = R.count := by
  rw [(R.rebase hB p).count_eq,R.count_eq]

theorem rebase_start : (R.rebase hB p).start = R.outer (p ⟨0,R.count_pos⟩) := by
  rfl

theorem rebase_outer (hp : ∀ i,p (finRotate R.count i) = finRotate R.count (p i)) (i : Fin R.count) :
    (R.rebase hB p).outer (finCongr (R.rebase_count hB p).symm i) = R.outer (p i) := by
  let Q := R.rebase hB p
  let a : Fin R.count → Fin G.boundary.count :=
    fun j => Q.outer (finCongr (R.rebase_count hB p).symm j)
  let b : Fin R.count → Fin G.boundary.count := fun j => R.outer (p j)
  have ha (j : Fin R.count) : a (finRotate R.count j) = G.activeNext (a j) := by
    dsimp only [a]
    rw [Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,Q.successor]
  have hb (j : Fin R.count) : b (finRotate R.count j) = G.activeNext (b j) := by
    dsimp only [b]
    rw [hp,R.successor]
  have hz : a ⟨0,R.count_pos⟩ = b ⟨0,R.count_pos⟩ := by
    dsimp only [a,b]
    rw [show finCongr (R.rebase_count hB p).symm (⟨0,R.count_pos⟩ : Fin R.count) =
      (⟨0,Q.count_pos⟩ : Fin Q.count) from Fin.ext rfl,Q.first]
    exact R.rebase_start hB p
  exact congrFun (Geometry.FiniteComplex.FiniteCyclicRecurrence.unique R.count_pos G.activeNext a b ha hb hz) i

theorem rebase_ear (hp : ∀ i,p (finRotate R.count i) = finRotate R.count (p i)) (i : Fin R.count) :
    finCongr (R.rebase_count hB p).symm i ∈ (R.rebase hB p).earEdges ↔
      p i ∈ R.earEdges := by
  rw [(R.rebase hB p).earEdges_iff,R.earEdges_iff,R.rebase_outer hB p hp]

theorem rebase_owner_formula (hp : ∀ i,p (finRotate R.count i) = finRotate R.count (p i)) (i : Fin R.count) :
    (R.outer (p i)).val =
      ((R.outer (p ⟨0,R.count_pos⟩)).val + i.val +
        ((R.rebase hB p).earEdges.filter (fun e => e.val < i.val)).card) %
          G.boundary.count := by
  have h := (R.rebase hB p).owner_formula (finCongr (R.rebase_count hB p).symm i)
  rw [R.rebase_outer hB p hp,R.rebase_start hB p] at h
  exact h

end ActiveOuterRing
end
end DiskCovering.N17.Lower.Classification.PreparedCover
