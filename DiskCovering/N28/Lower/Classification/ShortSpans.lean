module

public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ShortSpans

private def vertices {k v : Nat} (shell : Fin k → Fin v) (f : Finset (Fin v)) : List (Fin k) :=
  (List.finRange k).filter (fun j => decide (shell j ∈ f))

private theorem mem_vertices {k v : Nat} (shell : Fin k → Fin v) (f : Finset (Fin v)) (j : Fin k) :
    j ∈ vertices shell f ↔ shell j ∈ f := by
  simp [vertices]

@[no_expose] def side {k v : Nat} (shell : Fin k → Fin v) (f : Finset (Fin v)) : Bool :=
  let vs := vertices shell f
  vs.all (fun i => vs.all (fun j => decide
    (i.val < j.val → 7 ≤ j.val - i.val ∨ 7 ≤ k + i.val - j.val)))

theorem side_eq {k v : Nat} (shell : Fin k → Fin v) (f : Finset (Fin v)) :
    side shell f = decide (∀ i j, shell i ∈ f → shell j ∈ f → i.val < j.val →
      7 ≤ j.val - i.val ∨ 7 ≤ k + i.val - j.val) := by
  rw [Bool.eq_iff_iff]
  simp only [side, List.all_eq_true, mem_vertices, decide_eq_true_eq]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

@[no_expose] def face {k v : Nat} (shell : Fin k → Fin v) (f : Finset (Fin v)) : Bool :=
  let vs := vertices shell f
  vs.all (fun i => vs.all (fun j => vs.all (fun l => decide (i.val < j.val → j.val < l.val →
    7 ≤ j.val - i.val ∨ 7 ≤ l.val - j.val ∨ 7 ≤ k + i.val - l.val))))

theorem face_eq {k v : Nat} (shell : Fin k → Fin v) (f : Finset (Fin v)) :
    face shell f = decide (∀ i j l, shell i ∈ f → shell j ∈ f → shell l ∈ f →
      i.val < j.val → j.val < l.val → 7 ≤ j.val - i.val ∨ 7 ≤ l.val - j.val ∨ 7 ≤ k + i.val - l.val) := by
  rw [Bool.eq_iff_iff]
  simp only [face, List.all_eq_true, mem_vertices, decide_eq_true_eq]
  exact ⟨fun h i j l hi hj hl => h i hi j hj l hl, fun h i hi j hj l hl => h i j l hi hj hl⟩

end DiskCovering.N28.Lower.Classification.ShortSpans
