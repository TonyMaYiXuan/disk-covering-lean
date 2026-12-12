module

public import DiskCovering.N12.Lower.Classification.LegalTransport

@[expose] public section

/-!
# The literal rod graph of an actual competitor

Vertex order and edge order agree with the offline certificate generator:
the B anchors, the B+I centers, and one common witness for every face;
two successive rods per anchor, followed by three rods per face row.
Every row of this finite graph is discharged by the same actual geometry.
-/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length)

open Exact.Interval.GapAngleBox

def graphVertexCount (B I : ℕ) (fs : List DiskCovering.N12.Lower.Energy.Metric.Face) : ℕ := B+(B+I)+fs.length

def graphEdges (B I : ℕ) (fs : List DiskCovering.N12.Lower.Energy.Metric.Face) : List (ℕ × ℕ) :=
  (List.ofFn (fun i : Fin B =>
    [(i.val,B+i.val), (i.val,B+(i.val+1)%B)])).flatten ++
  (List.ofFn (fun k : Fin fs.length =>
    let p := B+(B+I)+k.val
    let f := fs.get k
    [(p,B+f.a), (p,B+f.b), (p,B+f.c)])).flatten

def anchorVertex (B I : ℕ) (fs : List DiskCovering.N12.Lower.Energy.Metric.Face) (i : Fin B) :
    Fin (graphVertexCount B I fs) :=
  ⟨i.val, by have h := i.isLt; unfold graphVertexCount; omega⟩

def centerVertex (B I : ℕ) (fs : List DiskCovering.N12.Lower.Energy.Metric.Face) (i : Fin (B+I)) :
    Fin (graphVertexCount B I fs) :=
  ⟨B+i.val, by have h := i.isLt; unfold graphVertexCount; omega⟩

def faceVertex (B I : ℕ) (fs : List DiskCovering.N12.Lower.Energy.Metric.Face) (i : Fin fs.length) :
    Fin (graphVertexCount B I fs) :=
  ⟨B+(B+I)+i.val, by have h := i.isLt; unfold graphVertexCount; omega⟩

theorem graphEdges_bounds (B I : ℕ) (fs : List DiskCovering.N12.Lower.Energy.Metric.Face)
    (hs : ∀ f ∈ fs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (e : ℕ × ℕ) (he : e ∈ graphEdges B I fs) :
    e.1 < graphVertexCount B I fs ∧ e.2 < graphVertexCount B I fs := by
  simp only [graphEdges,List.mem_append,List.mem_flatten,List.mem_ofFn] at he
  rcases he with ⟨l,⟨i,rfl⟩,he⟩ | ⟨l,⟨k,rfl⟩,he⟩
  · have hi := i.isLt
    have hB : 0 < B := by omega
    have hm := Nat.mod_lt (i.val+1) hB
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> dsimp <;> unfold graphVertexCount <;> omega
  · have hf := hs (fs.get k) (List.get_mem fs k)
    simp only [List.get_eq_getElem] at hf
    have hk := k.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp <;> unfold graphVertexCount <;> omega

noncomputable section

namespace ActualCoverData
open Geometry.Basic (length)

variable {target arcCap : ℝ} (D : ActualCoverData target arcCap)

abbrev graphSize : ℕ := graphVertexCount D.B D.I D.faceRows

def graphPoint (v : Fin D.graphSize) : Point :=
  if ha : v.val < D.B then
    D.metricAnchor ⟨v.val,ha⟩
  else if hc : v.val < D.B+(D.B+D.I) then
    D.metricCenter ⟨v.val-D.B,by omega⟩
  else D.rowWitness ⟨v.val-(D.B+(D.B+D.I)),by
    have hv := v.isLt
    unfold graphSize graphVertexCount at hv
    omega⟩

theorem graphPoint_anchor (i : Fin D.B) :
    D.graphPoint (anchorVertex D.B D.I D.faceRows i) = D.metricAnchor i := by
  simp [graphPoint,anchorVertex,i.isLt]

theorem graphPoint_center (i : Fin (D.B+D.I)) :
    D.graphPoint (centerVertex D.B D.I D.faceRows i) = D.metricCenter i := by
  have hi := i.isLt
  have ha : ¬ D.B+i.val < D.B := by omega
  have hc : D.B+i.val < D.B+(D.B+D.I) := by omega
  simp [graphPoint,centerVertex,ha,hc]

theorem graphPoint_face (i : Fin D.faceRows.length) :
    D.graphPoint (faceVertex D.B D.I D.faceRows i) = D.rowWitness i := by
  have hi := i.isLt
  have ha : ¬ D.B+(D.B+D.I)+i.val < D.B := by omega
  have hc : ¬ D.B+(D.B+D.I)+i.val < D.B+(D.B+D.I) := by omega
  simp [graphPoint,faceVertex,ha,hc]

/-- All rods in the literal source graph are actual radius-ρ rods. -/
theorem graphEdge_rods (e : ℕ × ℕ) (he : e ∈ graphEdges D.B D.I D.faceRows)
    (he₁ : e.1 < D.graphSize) (he₂ : e.2 < D.graphSize) :
    sqDist (D.graphPoint ⟨e.1,he₁⟩) (D.graphPoint ⟨e.2,he₂⟩) ≤ D.ρ^2 := by
  simp only [graphEdges,List.mem_append,List.mem_flatten,List.mem_ofFn] at he
  rcases he with ⟨l,⟨i,rfl⟩,he⟩ | ⟨l,⟨k,rfl⟩,he⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · change sqDist (D.graphPoint (anchorVertex D.B D.I D.faceRows i))
        (D.graphPoint (centerVertex D.B D.I D.faceRows (D.boundaryLabel i))) ≤ D.ρ^2
      rw [D.graphPoint_anchor,D.graphPoint_center]
      exact (D.metricAnchor_rods i).1
    · change sqDist (D.graphPoint (anchorVertex D.B D.I D.faceRows i))
        (D.graphPoint (centerVertex D.B D.I D.faceRows
          (D.boundaryLabel (D.cycle.next i)))) ≤ D.ρ^2
      rw [D.graphPoint_anchor,D.graphPoint_center]
      exact (D.metricAnchor_rods i).2
  · have hs := D.faceRows_sorted (D.faceRows.get k) (List.get_mem D.faceRows k)
    have ha : (D.faceRows.get k).a < D.B+D.I := hs.1.trans (hs.2.1.trans hs.2.2)
    have hb : (D.faceRows.get k).b < D.B+D.I := hs.2.1.trans hs.2.2
    have hc : (D.faceRows.get k).c < D.B+D.I := hs.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · change sqDist (D.graphPoint (faceVertex D.B D.I D.faceRows k))
        (D.graphPoint (centerVertex D.B D.I D.faceRows
          ⟨(D.faceRows.get k).a,ha⟩)) ≤ D.ρ^2
      rw [D.graphPoint_face,D.graphPoint_center]
      exact D.rowWitness_rods k (by simp [containsVertex,faceVertices])
    · change sqDist (D.graphPoint (faceVertex D.B D.I D.faceRows k))
        (D.graphPoint (centerVertex D.B D.I D.faceRows
          ⟨(D.faceRows.get k).b,hb⟩)) ≤ D.ρ^2
      rw [D.graphPoint_face,D.graphPoint_center]
      exact D.rowWitness_rods k (by simp [containsVertex,faceVertices])
    · change sqDist (D.graphPoint (faceVertex D.B D.I D.faceRows k))
        (D.graphPoint (centerVertex D.B D.I D.faceRows
          ⟨(D.faceRows.get k).c,hc⟩)) ≤ D.ρ^2
      rw [D.graphPoint_face,D.graphPoint_center]
      exact D.rowWitness_rods k (by simp [containsVertex,faceVertices])

/-- Actual edge points can be indexed by the exact finite graph list. -/
def edge (i : Fin (graphEdges D.B D.I D.faceRows).length) :
    Fin D.graphSize × Fin D.graphSize :=
  let e := (graphEdges D.B D.I D.faceRows).get i
  let h := graphEdges_bounds D.B D.I D.faceRows D.faceRows_sorted e
    (List.get_mem (graphEdges D.B D.I D.faceRows) i)
  (⟨e.1,h.1⟩,⟨e.2,h.2⟩)

theorem edge_rods (i : Fin (graphEdges D.B D.I D.faceRows).length) :
    sqDist (D.graphPoint (D.edge i).1) (D.graphPoint (D.edge i).2) ≤ D.ρ^2 :=
  D.graphEdge_rods _ (List.get_mem (graphEdges D.B D.I D.faceRows) i) _ _

/-- A concrete row certificate's entire edge array is bound to the same
actual graph by one literal list equality. -/
theorem indexed_edges_rods {e : ℕ}
    (edges : Fin e → Fin D.graphSize × Fin D.graphSize)
    (hbind : List.ofFn (fun k => ((edges k).1.val,(edges k).2.val)) =
      graphEdges D.B D.I D.faceRows) :
    ∀ k, sqDist (D.graphPoint (edges k).1) (D.graphPoint (edges k).2) ≤ D.ρ^2 := by
  intro k
  have hk : ((edges k).1.val,(edges k).2.val) ∈ graphEdges D.B D.I D.faceRows := by
    rw [← hbind]
    exact List.mem_ofFn.mpr ⟨k,rfl⟩
  exact D.graphEdge_rods _ hk (edges k).1.isLt (edges k).2.isLt

theorem graph_anchor_chord (i j : Fin D.B) (hij : i ≤ j) :
    sqDist (D.graphPoint (anchorVertex D.B D.I D.faceRows i))
      (D.graphPoint (anchorVertex D.B D.I D.faceRows j)) =
      2*(1-Real.cos (segmentSumR D.metricGap i.val j.val)) := by
  rw [D.graphPoint_anchor,D.graphPoint_anchor]
  exact D.metric_chord i j hij

/-- Original coordinate values are retained in every face row. -/
theorem rowWitness_is_same_face (k : Fin D.faceRows.length) :
    D.rowWitness k = D.metricRotation.apply
      (D.alignment.apply (D.faceSlot k).witness) := rfl

end ActualCoverData


end
end DiskCovering.N12.Lower.Classification
