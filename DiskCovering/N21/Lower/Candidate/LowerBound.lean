module

public import DiskCovering.N21.Lower.Candidate.AngleEnergy

@[expose] public section

/-! Sharp lower bounds for actual physical realizations of the certified
68-rod network.  Only distances between actual responsibility anchors enter
its response energy, so a competitor may have any common rotation, reflection,
or nonsymmetric placement of its centres and interior witnesses. -/

namespace DiskCovering.N21.Lower.Candidate
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open DiskCovering.Energy Energy.Graph

/-- The exact response of the competitor depends only on the same 78
anchor distances; all free positions disappear through proved zero rows. -/
theorem response_energy_of_anchor_distances
    (z : Fin 47 → Point) (x : Fin 13 → ℝ)
    (ha : ∀ e : Fin 78,
      sqDist (z (Data.anchorNode (Hessian.pairs e).1))
        (z (Data.anchorNode (Hessian.pairs e).2)) =
        2*(1-Real.cos (2*Real.pi*Hessian.span x e))) :
    networkEnergy Response.realResult z = ResponseGeometry.energy x := by
  rw [ResponseGeometry.energy_pairs]
  unfold ResponseGeometry.energy
  apply Finset.sum_congr rfl
  intro e _
  rw [ha e]
  ring

/-- The complete sharp comparison, with each inequality exposed.  The first
is the full closed-domain theorem, the second is Schur minimization, and the
third uses the positive normalized original stress.  No competitor balance,
symmetry, closeness to the root, or strict gap condition is assumed. -/
theorem candidate_energy_chain
    (ρ : ℝ) (z : Fin 47 → Point) (x : Fin 13 → ℝ) (hx : Hessian.Domain x)
    (ha : ∀ e : Fin 78,
      sqDist (z (Data.anchorNode (Hessian.pairs e).1))
        (z (Data.anchorNode (Hessian.pairs e).2)) =
        2*(1-Real.cos (2*Real.pi*Hessian.span x e)))
    (hrod : ∀ k : Fin 68,
      sqDist (z (Data.rod k).1) (z (Data.rod k).2) ≤ ρ^2) :
    radius^2 ≤ networkEnergy Response.realResult z ∧
      networkEnergy Response.realResult z ≤ weightedEnergy Data.rod Stress.weight z ∧
      weightedEnergy Data.rod Stress.weight z ≤ ρ^2 := by
  refine ⟨?_, Response.eliminated_energy_le z, Stress.competitor_energy_le z ρ hrod⟩
  rw [response_energy_of_anchor_distances z x ha]
  exact AngleEnergy.radius_sq_le_energy x hx

/-- A distance-only interface avoids introducing an independent rotation or
independent anchor realization at different rods. -/
theorem lower_bound_for_anchor_distances
    (ρ : ℝ) (hρ : 0 ≤ ρ) (z : Fin 47 → Point)
    (x : Fin 13 → ℝ) (hx : Hessian.Domain x)
    (ha : ∀ e : Fin 78,
      sqDist (z (Data.anchorNode (Hessian.pairs e).1))
        (z (Data.anchorNode (Hessian.pairs e).2)) =
        2*(1-Real.cos (2*Real.pi*Hessian.span x e)))
    (hrod : ∀ k : Fin 68,
      sqDist (z (Data.rod k).1) (z (Data.rod k).2) ≤ ρ^2) :
    radius ≤ ρ := by
  have hc := candidate_energy_chain ρ z x hx ha hrod
  have hs : radius^2 ≤ ρ^2 := hc.1.trans (hc.2.1.trans hc.2.2)
  have hr : 0 < radius := Root.radius_positive
  nlinarith only [hs, hr, hρ]

/-- The fixed-first-anchor form of the sharp 68-rod theorem. -/
theorem lower_bound_for_realization
    (ρ : ℝ) (hρ : 0 ≤ ρ) (z : Fin 47 → Point)
    (x : Fin 13 → ℝ) (hx : Hessian.Domain x)
    (ha : ∀ j, z (Data.anchorNode j)=ResponseGeometry.anchor x j)
    (hrod : ∀ k : Fin 68,
      sqDist (z (Data.rod k).1) (z (Data.rod k).2) ≤ ρ^2) :
    radius ≤ ρ := by
  apply lower_bound_for_anchor_distances ρ hρ z x hx _ hrod
  intro e
  rw [ha, ha]
  exact ResponseGeometry.anchor_distance x hx.2 e

private theorem circle_distance (a b : ℝ) :
    sqDist (Real.cos a,Real.sin a) (Real.cos b,Real.sin b) =
      2*(1-Real.cos (b-a)) := by
  rw [Real.cos_sub]
  dsimp [sqDist]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

/-- A single common phase is allowed for all anchors; it cancels exactly in
every actual response edge, without numerical angle normalization. -/
theorem lower_bound_for_circle_realization
    (ρ : ℝ) (hρ : 0 ≤ ρ) (z : Fin 47 → Point)
    (x : Fin 13 → ℝ) (hx : Hessian.Domain x) (phase : ℝ)
    (ha : ∀ j, z (Data.anchorNode j)=
      (Real.cos (phase+2*Real.pi*ResponseGeometry.gapPrefix x j),
        Real.sin (phase+2*Real.pi*ResponseGeometry.gapPrefix x j)))
    (hrod : ∀ k : Fin 68,
      sqDist (z (Data.rod k).1) (z (Data.rod k).2) ≤ ρ^2) :
    radius ≤ ρ := by
  apply lower_bound_for_anchor_distances ρ hρ z x hx _ hrod
  intro e
  rw [ha, ha, circle_distance]
  have hd : (phase+2*Real.pi*ResponseGeometry.gapPrefix x (Hessian.pairs e).2)-
      (phase+2*Real.pi*ResponseGeometry.gapPrefix x (Hessian.pairs e).1) =
      (2*Real.pi*ResponseGeometry.gapPrefix x (Hessian.pairs e).2)-
      (2*Real.pi*ResponseGeometry.gapPrefix x (Hessian.pairs e).1) := by ring
  rw [hd, ← circle_distance]
  exact ResponseGeometry.anchor_distance x hx.2 e

/-- Actual complete-wheel face witnesses transport through the checked label
map, after which the full cap-domain bound applies.  No candidate-coordinate
or symmetry hypothesis is imposed on the competing centres or witnesses. -/
theorem lower_bound_for_complete_wheel
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (c : Fin 21 → Point) (a : Fin 13 → Point) (v : Fin 27 → Point)
    (x : Fin 13 → ℝ) (hx : Hessian.Domain x)
    (ha : ∀ e : Fin 78, sqDist (a (Hessian.pairs e).1) (a (Hessian.pairs e).2) =
      2*(1-Real.cos (2*Real.pi*Hessian.span x e)))
    (hboundary : ∀ j : Fin 13, ∀ s : Fin 2,
      sqDist (c (Data.boundaryPair j s)) (a j) ≤ ρ^2)
    (hface : ∀ f : Fin 27, ∀ s : Fin 3,
      sqDist (c (Data.fullFace f s)) (v f) ≤ ρ^2) :
    radius ≤ ρ := by
  apply lower_bound_for_anchor_distances ρ hρ
    (Bridge.realization c a (Bridge.retainedWitness v)) x hx
  · intro e
    simpa only [Bridge.realization_anchor] using ha e
  · exact Bridge.rods_of_complete_wheel c a v ρ hboundary hface

/-- Boundary rod hypotheses can be supplied in their actual responsibility
order.  The finite bridge determines the corresponding unordered centre pair
for each of the 13 endpoints. -/
theorem lower_bound_for_responsibility_wheel
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (c : Fin 21 → Point) (a : Fin 13 → Point) (v : Fin 27 → Point)
    (x : Fin 13 → ℝ) (hx : Hessian.Domain x)
    (ha : ∀ e : Fin 78, sqDist (a (Hessian.pairs e).1) (a (Hessian.pairs e).2) =
      2*(1-Real.cos (2*Real.pi*Hessian.span x e)))
    (hprev : ∀ j : Fin 13,
      sqDist (c (Data.outerOrder (Data.previous j))) (a j) ≤ ρ^2)
    (hnext : ∀ j : Fin 13, sqDist (c (Data.outerOrder j)) (a j) ≤ ρ^2)
    (hface : ∀ f : Fin 27, ∀ s : Fin 3,
      sqDist (c (Data.fullFace f s)) (v f) ≤ ρ^2) :
    radius ≤ ρ :=
  lower_bound_for_complete_wheel ρ hρ c a v x hx ha
    (Bridge.boundary_pairs_of_responsibility c a ρ hprev hnext) hface


end DiskCovering.N21.Lower.Candidate
