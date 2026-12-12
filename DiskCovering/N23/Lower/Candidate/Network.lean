module

public import DiskCovering.N23.Lower.Candidate.Input
public import DiskCovering.N23.Lower.Candidate.AngleSimplex
public import DiskCovering.Energy.Graph.GraphEnergy

@[expose] public section

/-! Original 61-node incidence, with an explicit reversible change to the
anchor-first indexing used by the shared harmonic checker. The change of
index acts on a single common physical point map. -/
namespace DiskCovering.N23.Lower.Candidate.Network
open Root (candidateAngleCap)
open Geometry.Basic (length vsub)
open scoped BigOperators

abbrev Vertex := Fin 61
abbrev Anchor := Fin 15
abbrev Free := Fin 46
abbrev Rod := Fin 99
abbrev Pair := Fin 105

def rawEdge (e : Rod) : Vertex × Vertex := DiskCovering.N23.Lower.Candidate.Input.rawEdges[e.val]!
def rawAnchor (i : Anchor) : Vertex := ⟨46+i.val, by omega⟩
def rawCenter (i : Fin 23) : Vertex := ⟨i.val, by omega⟩
def rawFace (i : Fin 23) : Vertex := ⟨23+i.val, by omega⟩

/-- Shared checkers index the 15 anchors before the 46 free vertices. -/
def toOriginal (v : Fin (15+46)) : Vertex :=
  if h : v.val < 15 then ⟨46+v.val, by omega⟩ else ⟨v.val-15, by omega⟩

def fromOriginal (v : Vertex) : Fin (15+46) :=
  if h : v.val < 46 then ⟨15+v.val, by omega⟩ else ⟨v.val-46, by omega⟩

theorem to_from (v : Vertex) : toOriginal (fromOriginal v) = v := by
  apply Fin.ext
  by_cases h : v.val < 46
  · have h' : ¬(15 + v.val < 15) := by omega
    rw [fromOriginal, dite_eq_left h, toOriginal, dite_eq_right h']
    change 15 + v.val - 15 = v.val
    omega
  · have h' : v.val - 46 < 15 := by omega
    rw [fromOriginal, dite_eq_right h, toOriginal, dite_eq_left h']
    change 46 + (v.val - 46) = v.val
    omega

theorem from_to (v : Fin (15+46)) : fromOriginal (toOriginal v) = v := by
  apply Fin.ext
  by_cases h : v.val < 15
  · have h' : ¬(46 + v.val < 46) := by omega
    rw [toOriginal, dite_eq_left h, fromOriginal, dite_eq_right h']
    change 46 + v.val - 46 = v.val
    omega
  · have h' : v.val - 15 < 46 := by omega
    rw [toOriginal, dite_eq_right h, fromOriginal, dite_eq_left h']
    change 15 + (v.val - 15) = v.val
    omega

def sourceEquiv : Fin (15+46) ≃ Vertex :=
  ⟨toOriginal, fromOriginal, from_to, to_from⟩

def edges (e : Rod) : Fin (15+46) × Fin (15+46) :=
  (fromOriginal (rawEdge e).1, fromOriginal (rawEdge e).2)

def pairs (i : Pair) : Anchor × Anchor := DiskCovering.N23.Lower.Candidate.Input.anchorPairs[i.val]!
def weight (e : Rod) : ℚ := DiskCovering.N23.Lower.Candidate.Input.weight e
def penalty (e : Rod) : ℚ := DiskCovering.N23.Lower.Candidate.Input.penalty e

def anchors : Finset (Fin (15+46)) := Finset.univ.image (Fin.castAdd 46)

theorem original_anchor (i : Anchor) :
    toOriginal (Fin.castAdd 46 i) = rawAnchor i := by
  apply Fin.ext
  simp only [toOriginal, Fin.val_castAdd, dite_eq_left i.isLt, rawAnchor]

theorem original_edge (e : Rod) :
    (toOriginal (edges e).1, toOriginal (edges e).2) = rawEdge e := by
  simp only [edges, to_from]

theorem weight_positive (e : Rod) : 0 < weight e := DiskCovering.N23.Lower.Candidate.Input.weights_positive e

theorem weights_sum : (∑ e : Rod, weight e) = 1 := DiskCovering.N23.Lower.Candidate.Input.weights_sum

theorem penalty_nonneg (e : Rod) : (0 : ℚ) ≤ penalty e := by
  have h := (DiskCovering.N23.Lower.Candidate.Input.penalty_bounds e).1
  change 1264/10000 ≤ penalty e at h
  linarith

theorem penalty_lt_one (e : Rod) : penalty e < (1 : ℚ) := by
  have h := (DiskCovering.N23.Lower.Candidate.Input.penalty_bounds e).2
  change penalty e ≤ 2181/10000 at h
  linarith

/-- A literal realization of the complete physical angle domain. This record
contains only the given points, their actual circle gaps and actual rod bounds.
It assumes no symmetry, no harmonicity and no candidate contact equations. -/
structure GappedRealization (ρ : ℝ) where
  point : Vertex → Point
  gap : Anchor → ℝ
  gap_nonneg : ∀ i, 0 ≤ gap i
  gap_le : ∀ i, gap i ≤ (candidateAngleCap : ℝ)
  gap_sum : ∑ i, gap i = 1
  anchor : ∀ i, point (rawAnchor i) =
    (Real.cos (2*Real.pi*(∑ j : Anchor, if j < i then gap j else 0)),
     Real.sin (2*Real.pi*(∑ j : Anchor, if j < i then gap j else 0)))
  rods : ∀ e, length (vsub (point (rawEdge e).1) (point (rawEdge e).2)) ≤ ρ

namespace GappedRealization
variable {ρ : ℝ} (R : GappedRealization ρ)

noncomputable def simplex : Anchor → ℝ := DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps R.gap
noncomputable def reindexed : Fin (15+46) → Point := fun v => R.point (toOriginal v)

theorem simplex_mem : DiskCovering.N23.Lower.Candidate.AngleSimplex.Simplex R.simplex :=
  DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps_mem R.gap R.gap_le R.gap_sum

theorem reindexed_anchor (i : Anchor) :
    R.reindexed (Fin.castAdd 46 i) =
      (Real.cos (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle R.simplex i),
       Real.sin (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle R.simplex i)) := by
  rw [reindexed, original_anchor, R.anchor]
  simp only [simplex, DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps_angle]

theorem reindexed_rods (e : Rod) :
    length (vsub (R.reindexed (edges e).1) (R.reindexed (edges e).2)) ≤ ρ := by
  simpa only [reindexed, edges, to_from] using R.rods e

end GappedRealization
end DiskCovering.N23.Lower.Candidate.Network
