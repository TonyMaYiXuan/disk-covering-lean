module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.N29.Lower.B17.Unit22Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (length)
open B17.B17Unit22 B17.B17Unit22.SwitchMatrix

/-- The only extra metric restrictions in this marked subdomain concern the
two specified deep physical centers. Faces and cyclic order are combinatorial
data on the original retained diagram. -/
def SwitchMatch {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) : Prop :=
  ∃ (h : (positiveOwners d).card = 17) (label : Fin 29 ↪ Fin n)
    (pack : Packet) (c : PaidWord),
    pack ∈ switchPackets.toList ∧ c ∈ pack.cases ∧
    (∀ i : Fin 17, D.owner (Fin.cast h.symm i) = rimOrder label i) ∧
    (∀ i : Fin 39, labelledTriangle label ((faceSites faces c.word).getD i.val []) ∈ D.labels.1) ∧
    (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3 ∧
    (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2

private theorem transport_arcs {n a b : ℕ} (h : a = b) {o : Fin a → Fin n} {d : Fin n → Point}
    {t : TurnBox a} (H : StrictArcFamily o d t) :
    ∃ u : TurnBox b, StrictArcFamily (fun i => o (Fin.cast h.symm i)) d u := by
  subst b
  exact ⟨t,H⟩

theorem exclude_switch_match {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (hc : covers n d r) (hu : r ≤ (Root.cap : ℝ)) :
    ¬ SwitchMatch D := by
  rintro ⟨h,label,pack,c,hp,hw,order,hfaces,hfar,htotal⟩
  obtain ⟨u,H⟩ := transport_arcs h D.arcs
  rw [show (fun i => D.owner (Fin.cast h.symm i)) = rimOrder label from funext order] at H
  exact exclude_original_switch D.incidences.recurs hc hu hp hw H hfaces hfar htotal

end DiskCovering.N29.Lower.Classification
