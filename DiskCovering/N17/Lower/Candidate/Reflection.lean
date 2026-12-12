module

public import DiskCovering.N17.Root.OriginalData
public import DiskCovering.Geometry.Basic.UnitReflection

@[expose] public section

/-! Reflection of the actual 49-node candidate graph.  These statements
act on an arbitrary realization.  They never identify the reflected
realization with the original one. -/

namespace DiskCovering.N17.Lower.Candidate.Reflection
open Geometry.Basic (sqNorm)

open Root.OriginalData

noncomputable def reflectedPhase (u : Fin 12 → ℝ) (i : Fin 12) : ℝ :=
  u 11-u (anchorReflection i)

noncomputable def reflectedNodes (u : Fin 12 → ℝ) (q : Fin 49 → Point)
    (i : Fin 49) : Point :=
  Geometry.Basic.UnitReflection.apply (Geometry.Circle.CirclePhaseBall.point (u 11)) (q (fullReflection i))

theorem phase_zero (u : Fin 12 → ℝ) : reflectedPhase u 0 = 0 := by
  simp [reflectedPhase, anchorReflection]

theorem phase_last (u : Fin 12 → ℝ) (h0 : u 0 = 0) :
    reflectedPhase u 11 = u 11 := by
  simp [reflectedPhase, anchorReflection, h0]

theorem phase_monotone (u : Fin 12 → ℝ) (hu : Monotone u) :
    Monotone (reflectedPhase u) := by
  intro i j hij
  have hindex : anchorReflection j ≤ anchorReflection i := by
    change 11-j.val ≤ 11-i.val
    have h : i.val ≤ j.val := hij
    omega
  have h := hu hindex
  dsimp [reflectedPhase]
  linarith

theorem anchors_transport (u : Fin 12 → ℝ) (q : Fin 49 → Point)
    (hq : ∀ i, q (anchorNode i) = Geometry.Circle.CirclePhaseBall.point (u i)) (i : Fin 12) :
    reflectedNodes u q (anchorNode i) = Geometry.Circle.CirclePhaseBall.point (reflectedPhase u i) := by
  dsimp only [reflectedNodes]
  rw [reflection_anchors, hq, Geometry.Basic.UnitReflection.phase_formula]
  rfl

theorem rods_transport (u : Fin 12 → ℝ) (q : Fin 49 → Point) (r : ℝ)
    (hq : ∀ e, sqDist (q (fullEdges e).1) (q (fullEdges e).2) ≤ r^2) :
    ∀ e, sqDist (reflectedNodes u q (fullEdges e).1)
      (reflectedNodes u q (fullEdges e).2) ≤ r^2 := by
  intro e
  dsimp only [reflectedNodes]
  rw [Geometry.Basic.UnitReflection.sqDist_apply _ _ _ (Geometry.Basic.UnitReflection.point_unit (u 11))]
  have h := hq (edgeReflection e)
  rw [reflection_edges] at h
  exact h

/-- The relabelling used by the face automorphism preserves actual disk
coverage, followed by the actual plane isometry used for the phases. -/
theorem covering_transport (c : Fin 17 → Point) (r h : ℝ)
    (hc : covers 17 c r) :
    covers 17 (fun i => Geometry.Basic.UnitReflection.apply (Geometry.Circle.CirclePhaseBall.point h)
      (c (centerReflection i))) r := by
  apply (Geometry.Basic.UnitReflection.covers_apply (Geometry.Circle.CirclePhaseBall.point h)
    (Geometry.Basic.UnitReflection.point_unit h) (fun i => c (centerReflection i)) r).2
  refine ⟨hc.1, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := hc.2 p hp
  refine ⟨centerReflection i, ?_⟩
  simpa only [center_reflection_involutive] using hi

theorem norms_transport (u : Fin 12 → ℝ) (q : Fin 49 → Point)
    (hq : ∀ i, sqNorm (q i) ≤ 1) :
    ∀ i, sqNorm (reflectedNodes u q i) ≤ 1 := by
  intro i
  dsimp only [reflectedNodes]
  rw [Geometry.Basic.UnitReflection.sqNorm_apply _ _ (Geometry.Basic.UnitReflection.point_unit (u 11))]
  exact hq _

theorem local_rods_of_full (q : Fin 49 → Point) (r : ℝ)
    (hq : ∀ e, sqDist (q (fullEdges e).1) (q (fullEdges e).2) ≤ r^2) :
    ∀ e, sqDist (q (localNodeToFull (edges e).1))
      (q (localNodeToFull (edges e).2)) ≤ r^2 := by
  intro e
  have h := hq (localEdgeToFull e)
  rw [local_edge_binding] at h
  exact h

def opposite (i : Fin 10) : Fin 10 := ⟨9-i.val, by omega⟩

noncomputable def centered (u : Fin 12 → ℝ) (i : Fin 10) : ℝ :=
  u ⟨i.val+1, by omega⟩-u 11/2

theorem centered_formula (u : Fin 12 → ℝ) (h0 : u 0 = 0) (i : Fin 10) :
    centered (reflectedPhase u) i = -centered u (opposite i) := by
  have hind : anchorReflection (⟨i.val+1, by omega⟩ : Fin 12) =
      (⟨(opposite i).val+1, by omega⟩ : Fin 12) := by
    apply Fin.ext
    dsimp [anchorReflection, opposite]
    omega
  dsimp only [centered]
  rw [phase_last u h0]
  dsimp only [reflectedPhase]
  rw [hind]
  ring

/-- A bound valid for every realization can be applied to a reflected
second realization.  Closure of the actual realization class is explicit;
no fixed-point or same-realization symmetry equation is assumed. -/
theorem universal_bound_transport {X : Type*} (valid : X → Prop)
    (transform : X → X) (u : X → Fin 12 → ℝ)
    (hclosed : ∀ x, valid x → valid (transform x))
    (hzero : ∀ x, valid x → u x 0 = 0)
    (hphase : ∀ x, valid x → u (transform x) = reflectedPhase (u x))
    (i : Fin 10) (lo hi : ℝ)
    (hbound : ∀ x, valid x → lo ≤ centered (u x) i ∧ centered (u x) i ≤ hi) :
    ∀ x, valid x → -hi ≤ centered (u x) (opposite i) ∧
      centered (u x) (opposite i) ≤ -lo := by
  intro x hx
  have h := hbound (transform x) (hclosed x hx)
  rw [hphase x hx, centered_formula (u x) (hzero x hx)] at h
  constructor <;> linarith [h.1, h.2]

end DiskCovering.N17.Lower.Candidate.Reflection
