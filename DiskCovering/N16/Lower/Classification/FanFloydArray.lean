module

public import DiskCovering.N16.Lower.Classification.FanFinite
public import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

/-! The original 16-disk edge data use the shared materialized difference
closure at their original 100000 scale. -/
namespace DiskCovering.N16.Lower.Classification
open DiskCovering.Exact

def fanClosureEdge (e : FanEdge) : Exact.Root.IntegerDifferenceClosure.Edge :=
  ⟨e.source, e.target, e.weight⟩

def fanMatrixGet {B : ℕ} (M : Array (Array ℤ)) (i j : Fin B) : ℤ :=
  Exact.Root.IntegerDifferenceClosure.matrixGet 100000 M i j

@[noinline] def fanFloydArray {B : ℕ} (edges : List FanEdge) : Array (Array ℤ) :=
  Exact.Root.IntegerDifferenceClosure.run (B := B) 100000 (edges.map fanClosureEdge)

noncomputable section

theorem fanFloydArray_sound {B : ℕ} (edges : List FanEdge) (angle : ℕ → ℝ)
    (hbox : ∀ i j : Fin B, angle j.val-angle i.val ≤ 100000)
    (hedges : ∀ e ∈ edges, angle e.target-angle e.source ≤ (e.weight : ℝ)) :
    ∀ i j : Fin B, angle j.val-angle i.val ≤ (fanMatrixGet (fanFloydArray (B := B) edges) i j : ℝ) := by
  apply Exact.Root.IntegerDifferenceClosure.sound 100000 (edges.map fanClosureEdge) angle
  · simpa only [Int.cast_ofNat] using hbox
  · intro e he
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp he
    exact hedges source hsource

end
end DiskCovering.N16.Lower.Classification
