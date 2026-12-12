module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.FanBoundaryAngle
public import DiskCovering.N16.Lower.Classification.FanAngleLift
public import DiskCovering.N16.Lower.Classification.FanSound
public import DiskCovering.N16.Lower.Classification.TwoCoreAux

@[expose] public section

/-! Negative-cycle certificates exclude the same actual geometric fan. -/

namespace DiskCovering.N16.Lower.Classification
open Root (exactRoot)
open Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Every kind of a checked negative cycle is interpreted using the actual
rods, anchor points, their common cyclic lift, and its arc bounds. -/
theorem fanCycle_actual_excludes (ρ : ℝ) (s : TwoCoreInput ρ)
    (key : FanKey) (cycle : List FanEdge) (fanSourceNode : ℕ → ℕ) (T : Point → Point)
    (u : ℕ → ℝ)
    (hcheck : fanCycleCheck key cycle = true)
    (hsource : ∀ e ∈ auxiliary key.boundary (fanFaces key),
      (fanSourceNode e.1, fanSourceNode e.2) ∈ auxiliary s.B s.faces ∨
      (fanSourceNode e.2, fanSourceNode e.1) ∈ auxiliary s.B s.faces)
    (hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q))
    (hanchor : ∀ i < key.boundary,
      T (twoCoreNode ρ s (fanSourceNode i)) = boundaryPoint (u i))
    (hu0 : ∀ i < key.boundary, 0 ≤ u i)
    (hu1 : ∀ i < key.boundary, u i ≤ 1)
    (horder : ∀ i j, i < key.boundary → j < key.boundary → i ≤ j → u i ≤ u j)
    (hB : 0 < key.boundary) (hclose : u key.boundary = u 0+1)
    (hlinear : ∀ i < key.boundary, u (i+1)-u i ≤ 9974/100000) : False := by
  have hgap (i : ℕ) (hi : i < key.boundary) :=
    fan_lift_cyclic_gap u key.boundary (9974/100000) hclose hlinear i hi
  have hforward (i j : ℕ) (hi : i < key.boundary) (hj : j < key.boundary) :=
    fan_lift_forward_upper u key.boundary (9974/100000) hB hclose hlinear i j hi hj
  let z := fun i => twoCoreNode ρ s (fanSourceNode i)
  have hrods : ∀ e ∈ auxiliary key.boundary (fanFaces key),
      length (vsub (z e.2) (z e.1)) ≤ ρ := by
    intro e he
    rcases hsource e he with hf | hr
    · rw [length_vsub_swap]
      exact twoCoreAuxiliary_rods ρ s _ hf
    · exact twoCoreAuxiliary_rods ρ s _ hr
  have hrUpper : ρ ≤ (Input.forceUpper : ℝ) := by
    have h := s.radius_lt.trans exactRoot.radius_lt_force_upper
    simpa [Input.forceUpper] using le_of_lt h
  apply fanCycleCheck_excludes key cycle (fun i => 100000*u i) hcheck
  intro e he
  have hs := hcheck
  simp only [fanCycleCheck, Bool.and_eq_true] at hs
  have hrows : cycle.all (fanEdgeCheck key.boundary (fanFaces key)) = true := hs.1.1.2
  have hedge := (List.all_eq_true.mp hrows) e he
  by_cases h0 : e.kind = 0
  · exact fanBoundaryEdge_actual_angle_bound key.boundary (fanFaces key) e u
      (Or.inl h0) hedge hu0 hu1 horder hgap
  by_cases h1 : e.kind = 1
  · exact fanBoundaryEdge_actual_angle_bound key.boundary (fanFaces key) e u
      (Or.inr h1) hedge hu0 hu1 horder hgap
  by_cases h2 : e.kind = 2
  · exact fanEdge_actual_angle_bound ρ z s.radius_nonneg hrUpper key.boundary
      (fanFaces key) e T u h2 hedge hrods hisometry hanchor hu0 hu1 horder hforward
  · simp [fanEdgeCheck,h0,h1,h2] at hedge

end
end DiskCovering.N16.Lower.Classification
