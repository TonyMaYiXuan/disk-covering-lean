module

public import DiskCovering.N30.Lower.Classification.CentralBlock
public import DiskCovering.N30.Lower.Classification.OwnerRealizations
public import DiskCovering.Energy.Graph.GraphSchurElimination

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalNetwork
open Energy.Graph (edgeNetwork weightedEnergy)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification.OwnerRealizations Geometry.UnitDiskVoronoi
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- The three disjoint classes of physical points in their original indexing. -/
abbrev Slot := Fin D.B ⊕ (Fin D.m ⊕ D.Face)

/-- Two legs meet every unit switch and three legs meet every original triangular face. -/
abbrev Rod := (Fin D.B × Bool) ⊕ (D.Face × Fin 3)

def node : Slot D → Node D
  | .inl i => .pin i
  | .inr (.inl j) => .site j
  | .inr (.inr f) => .joint f

def ends : Rod D → Slot D × Slot D
  | .inl (i, false) => (.inl i, .inr (.inl (D.boundary.owner i)))
  | .inl (i, true) => (.inl i, .inr (.inl (D.boundary.owner (D.boundary.next i))))
  | .inr (f, k) => (.inr (.inr f), .inr (.inl (f.labels k)))

theorem incident (e : Rod D) :
    Incident D (node D (ends D e).1) (node D (ends D e).2) := by
  rcases e with ⟨i,b⟩ | ⟨f,k⟩
  · cases b with
    | false => exact Incident.before (D := D) i
    | true => exact Incident.after (D := D) i
  · exact Incident.face (D := D) f (f.labels k) (f.labels_mem k)

/-- Every prescribed original incidence can occur in its own score ordering, including a permuted face. -/
theorem realizes_incidence {a b : Node D} (leg : Incident D a b) :
    ∃ e : Rod D, node D (ends D e).1 = a ∧ node D (ends D e).2 = b := by
  cases leg with
  | before i => exact ⟨.inl (i, false), rfl, rfl⟩
  | after i => exact ⟨.inl (i, true), rfl, rfl⟩
  | face f j hj =>
    rcases (f.mem_iff_labels j).mp hj with h | h | h
    · exact ⟨.inr (f, 0), rfl, congrArg (Node.site (D := D)) h.symm⟩
    · exact ⟨.inr (f, 1), rfl, congrArg (Node.site (D := D)) h.symm⟩
    · exact ⟨.inr (f, 2), rfl, congrArg (Node.site (D := D)) h.symm⟩

theorem raw_bound (e : Rod D) :
    sqDist (node D (ends D e).1).point (node D (ends D e).2).point ≤ D.rho^2 :=
  (incident D e).bound

theorem face_count : Fintype.card D.Face + D.B + 2 = 2 * D.m := by
  rw [show Fintype.card D.Face = D.faces.card from Fintype.card_coe _]
  exact (diagram_faces D).2

theorem slot_count : Fintype.card (Slot D) = D.B + (D.m + Fintype.card D.Face) := by
  simp only [Slot, Fintype.card_sum, Fintype.card_fin]

theorem rod_count : Fintype.card (Rod D) = D.B * 2 + Fintype.card D.Face * 3 := by
  simp [Rod]

/-- An original model can order sites and faces in the same order as a finite price. -/
def numbering {b m f : ℕ} (pins : Fin D.B ≃ Fin b) (sites : Fin D.m ≃ Fin m)
    (faces : D.Face ≃ Fin f) : Slot D ≃ Fin (b + (m + f)) :=
  ((Equiv.sumCongr pins (Equiv.sumCongr sites faces)).trans
    (Equiv.sumCongr (Equiv.refl (Fin b)) finSumFinEquiv)).trans finSumFinEquiv

def edges {v : ℕ} (order : Slot D ≃ Fin v) (e : Rod D) : Fin v × Fin v :=
  (order (ends D e).1, order (ends D e).2)

def point {v : ℕ} (order : Slot D ≃ Fin v) (i : Fin v) : Point :=
  (node D (order.symm i)).point

theorem numbered_bound {v : ℕ} (order : Slot D ≃ Fin v) (e : Rod D) :
    sqDist (point D order (edges D order e).1) (point D order (edges D order e).2) ≤ D.rho^2 := by
  simpa only [point, edges, Equiv.symm_apply_apply] using raw_bound D e

/-- The raw budget permits omitted legs, repeated occurrences and zero prices. -/
theorem weighted_bound {v : ℕ} {E : Type*} [Fintype E] (order : Slot D ≃ Fin v)
    (use : E → Rod D) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    weightedEnergy (fun e => edges D order (use e)) w (point D order) ≤ (∑ e, w e) * D.rho^2 := by
  unfold weightedEnergy
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (numbered_bound D order (use e)) (hw e))

theorem network_bound {v : ℕ} {E : Type*} [Fintype E] (order : Slot D ≃ Fin v)
    (use : E → Rod D) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Energy.Graph.networkEnergy (edgeNetwork (fun e => edges D order (use e)) w) (point D order)
      ≤ (∑ e, w e) * D.rho^2 := by
  rw [Energy.Graph.networkEnergy_edgeNetwork]
  exact weighted_bound D order use w hw

end
end DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalNetwork
