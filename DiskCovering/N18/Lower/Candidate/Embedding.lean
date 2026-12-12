module

public import DiskCovering.N18.Lower.Candidate.AnchorBall
public import DiskCovering.N18.Root.Geometry

@[expose] public section

namespace DiskCovering.N18.Lower.Candidate
open Root (radius)
open Geometry.Basic (length sqNorm vsub)
open Residual.Forest
open scoped BigOperators

/-- The actual 22-face candidate, before selecting its 16 active witnesses. -/
def fullGraph : Graph 11 := ⟨[
  [0,1,14],[0,11,14],[1,2,13],[1,13,14],[2,3,13],[3,4,12],
  [3,12,13],[4,5,12],[5,6,12],[6,7,16],[6,12,17],[6,16,17],
  [7,8,16],[8,9,16],[9,10,15],[9,15,16],[10,11,15],[11,14,15],
  [12,13,17],[13,14,17],[14,15,17],[15,16,17]]⟩

def activeFaceIndices : List ℕ := [0,1,2,3,6,7,8,9,10,11,12,15,16,17,19,20]

def embedding (i : Fin 46) : Vertex :=
  if i.val < 30 then vertex i.val
  else vertex (30+activeFaceIndices.getD (i.val-30) 0)

def fullRod (e : Fin 72) : Fin fullGraph.edges.length :=
  ⟨if e.val < 24 then e.val
    else 24+3*(activeFaceIndices.getD ((e.val-24)/3) 0)+(e.val-24)%3,
    by fin_cases e <;> decide +kernel⟩

/-- Each of the three rods of an active face uses the same embedded point.
This is a literal edge comparison, not a graph-count or adjacency-hash test. -/
theorem embedding_rods : ∀ e : Fin 72,
    fullGraph.source (fullRod e) = embedding (Root.rod e).1 ∧
    fullGraph.target (fullRod e) = embedding (Root.rod e).2 := by decide +kernel

theorem embedding_base : embedding 0 = 0 := by decide +kernel

theorem embedding_anchor (i : Fin 12) :
    embedding ⟨i.val,by omega⟩ = vertex i.val := by
  simp [embedding, show i.val < 30 by omega]

theorem referenceAnchor_eq (i : Fin 11) :
    referenceAnchor i = Root.anchor Root.vector i.succ := by
  simp [referenceAnchor,Root.anchor,Root.node]

def pullback {r : ℝ} (R : Realization fullGraph r) : Fin 46 → Point :=
  fun i => R.point (embedding i)

theorem pullback_rods {r : ℝ} (R : Realization fullGraph r) (e : Fin 72) :
    length (vsub (pullback R (Root.rod e).1) (pullback R (Root.rod e).2)) ≤ r := by
  have h := R.rods (fullRod e)
  simpa only [(embedding_rods e).1,(embedding_rods e).2,pullback] using h

theorem pullback_base {r : ℝ} (R : Realization fullGraph r) : pullback R 0 = (1,0) := by
  simpa only [pullback,embedding_base] using R.base

theorem pullback_anchor_unit {r : ℝ} (R : Realization fullGraph r) (i : Fin 12) :
    sqNorm (pullback R ⟨i.val,by omega⟩) = 1 := by
  simp only [pullback,embedding_anchor,R.anchors]
  simp [turnPoint,sqNorm,Real.cos_sq_add_sin_sq]

theorem pullback_anchor_distance {r : ℝ} (R : Realization fullGraph r) :
    (∑ i : Fin 11, sqDist (pullback R ⟨i.val+1,by omega⟩) (referenceAnchor i)) =
      anchorDistance R.point := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [pullback,embedding,
    show i.val+1 < 30 by omega,ite_eq_left]
  rfl

/-- The precise local geometric proposition required to close the candidate.
It quantifies arbitrary free centers and face points; only the eleven moving
anchors are required to lie near the certified same-root configuration. -/
def LocalLowerBound : Prop :=
  ∀ (r : ℝ), 0 ≤ r → r < radius →
  ∀ z : Fin 46 → Point, z 0 = (1,0) →
    (∀ i : Fin 12, sqNorm (z ⟨i.val,by omega⟩) = 1) →
    (∀ e : Fin 72, length (vsub (z (Root.rod e).1) (z (Root.rod e).2)) ≤ r) →
    (∑ i : Fin 11, sqDist (z ⟨i.val+1,by omega⟩) (referenceAnchor i)) ≤
      (isolationRadius : ℝ)^2 → False

theorem local_excludes_full (hlocal : LocalLowerBound) {r : ℝ}
    (R : Realization fullGraph r) (hr0 : 0 ≤ r) (hr : r < radius)
    (hnear : anchorDistance R.point ≤ (isolationRadius : ℝ)^2) : False := by
  apply hlocal r hr0 hr (pullback R) (pullback_base R) (pullback_anchor_unit R)
    (pullback_rods R)
  simpa only [pullback_anchor_distance] using hnear

end DiskCovering.N18.Lower.Candidate
