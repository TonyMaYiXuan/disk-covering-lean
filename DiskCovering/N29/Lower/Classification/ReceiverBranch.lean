module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.N29.Lower.Residual.Orbit00Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (sqNorm)

/-- A classified diagonal receiver on this same physical face set and directed
boundary edge set. The start of the order is free. -/
def ReceiverMatch {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) : Prop :=
  ∃ (row : Fin 3) (label : Fin 29 ↪ Fin n),
    Residual.Receiver00.IncidenceMatch row D.labels label

theorem exclude_receiver_match {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (hc : covers n d r) (hu : r ≤ (Root.cap : ℝ)) :
    ¬ ReceiverMatch D := by
  rintro ⟨row,label,hm⟩
  exact Residual.Receiver00.exclude_by_incidence D.incidences.recurs hc hu hm

theorem strict_marks {n : ℕ} (d : Fin n → Point) :
    ∃ mark : Fin n → Rim, ∀ i ∈ positiveOwners d, StrictAt d i (mark i) := by
  classical
  have witnesses : ∀ i : Fin n, ∃ p : Rim, i ∈ positiveOwners d → StrictAt d i p := by
    intro i
    by_cases h : i ∈ positiveOwners d
    · obtain ⟨p,hp⟩ := mem_positiveOwners.mp h
      exact ⟨p,fun _ => hp⟩
    · exact ⟨⟨(1,0),by norm_num [sqNorm]⟩,fun hi => False.elim (h hi)⟩
  choose mark hmark using witnesses
  exact ⟨mark,hmark⟩

end DiskCovering.N29.Lower.Classification
