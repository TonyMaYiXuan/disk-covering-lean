module

public import DiskCovering.N14.Root.Input
public import DiskCovering.Geometry.Rod.IndexedRodTable

@[expose] public section

namespace DiskCovering.N14.Root.RodBinding
open Geometry.Basic (length)

structure Certificate where
  faces : List (List ℕ)
  edges : List (ℕ × ℕ)

def orderedEdges (faces : List (List ℕ)) : List (ℕ × ℕ) :=
  Geometry.Rod.IndexedRodTable.orderedEdges 10 14 faces id (fun a b => (a, b))

def check (c : Certificate) : Bool :=
  decide (c.edges = orderedEdges c.faces ∧
    (∀ f ∈ c.faces, f.length = 3 ∧ ∀ i ∈ f, i < 14) ∧
    c.edges.length = 20 + 3 * c.faces.length)

theorem sound (c : Certificate) (checked : check c = true) :
    c.edges = orderedEdges c.faces ∧
    (∀ f ∈ c.faces, f.length = 3 ∧ ∀ i ∈ f, i < 14) ∧
    c.edges.length = 20 + 3 * c.faces.length := by
  exact of_decide_eq_true checked

def actual : Certificate := ⟨Input.activeFaces, Input.activeEdges⟩

theorem actual_check : check actual = true := by decide +kernel

/-- Actual row order, including both anchor blocks and the original witnesses. -/
theorem active_edges_shared : Input.activeEdges = orderedEdges Input.activeFaces :=
  (sound actual actual_check).1

theorem active_edges_count : Input.activeEdges.length = 44 := by decide +kernel
theorem full_edges_count : (orderedEdges Input.fullFaces).length = 68 := by decide +kernel

end DiskCovering.N14.Root.RodBinding
