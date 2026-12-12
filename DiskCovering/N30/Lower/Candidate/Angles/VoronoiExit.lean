module

public import DiskCovering.N30.Lower.Candidate.Angles.ActualFilling
meta import DiskCovering.N30.Lower.Candidate.Angles.ActualFilling

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Angles
open Root (radius radius_lt_upperRadius upperRadius)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress DiskCovering.N30.Lower.Candidate.Bernstein Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators
noncomputable section

variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable (E : Site ≃ Fin D.m) (hB : D.B=16)

def turnGrid (i : Fin 17) := D.boundary.turns (i.cast (congrArg (fun a => a+1) hB.symm))
def switchAngle (j : Anchor) := 2*Real.pi*turnGrid D hB j.succ

theorem switch_turn (j : Anchor) : polar (switchAngle D hB j) = D.boundary.switch (boundaryIndex D hB j) := rfl

theorem grid_period : turnGrid D hB 16 = turnGrid D hB 0+1 := by
  have hl : (16 : Fin 17).cast (congrArg (fun a => a+1) hB.symm)=Fin.last D.B := Fin.ext (by simp [hB])
  rw [turnGrid,hl,D.boundary.period]
  rfl

theorem measured_gap (j : Anchor) :
    cyclicGap (switchAngle D hB) j = 2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (boundaryIndex D hB (j+1)) := by
  have he : ∀ k : Anchor, k.val≠15 → (k+1).castSucc=k.succ := by native_decide
  have hg (k : Anchor) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) (boundaryIndex D hB k) = turnGrid D hB k.succ - turnGrid D hB k.castSucc := rfl
  by_cases hj : j.val=15
  · have hj' : j=(15 : Anchor) := Fin.ext hj
    subst j
    have h1 : (15:Anchor)+1=0 := by decide
    simp only [cyclicGap,switchAngle,h1,ite_eq_left (show (15:Anchor).val=15 by decide),hg]
    change 2*Real.pi*turnGrid D hB 1-2*Real.pi*turnGrid D hB 16+2*Real.pi =
      2*Real.pi*(turnGrid D hB 1-turnGrid D hB 0)
    rw [grid_period]
    ring
  · rw [cyclicGap,ite_eq_right hj,add_zero,switchAngle,switchAngle,hg,he j hj]
    ring

theorem measured_rim (ho : OwnerOrder D E hB) :
    Rim (fun i => D.center (E i)) (switchAngle D hB) D.rho := by
  intro j
  let k := boundaryIndex D hB j
  have h0 := (D.anchor_rods k).2
  have h1 := (D.anchor_rods (D.boundary.next k)).1
  rw [← D.boundary.switch_eq_next_start k] at h1
  change sqDist (D.boundary.switch k) (D.center (D.boundary.owner k))≤D.rho^2 at h0
  simp only [switch_turn, ho j, ho (j+1), ← next_index D hB]
  constructor
  · change sqDist (D.center (D.boundary.owner k)) (D.boundary.switch k) ≤ _
    rw [show sqDist (D.center (D.boundary.owner k)) (D.boundary.switch k)=
        sqDist (D.boundary.switch k) (D.center (D.boundary.owner k)) by dsimp [sqDist]; ring]
    exact h0
  · change sqDist (D.center (D.boundary.owner (D.boundary.next k))) (D.boundary.switch k) ≤ _
    rw [show sqDist (D.center (D.boundary.owner (D.boundary.next k))) (D.boundary.switch k)=
        sqDist (D.boundary.switch k) (D.center (D.boundary.owner (D.boundary.next k))) by dsimp [sqDist]; ring]
    exact h1

/-- A labelled, prepared actual cover has its own 42-face relative filling. The graph
condition uses only actual Voronoi edges. The anchor order and all radii are physical. -/
theorem complete_angle_exit_of_edges (ho : OwnerOrder D E hB) (he : PhysicalEdges D E) : radius≤D.rho := by
  by_cases hu : D.rho ≤ upperRadius
  · refine complete_angle_cech_exit (fun i => D.center (E i)) (switchAngle D hB) D.rho D.radius_nonneg
      ?_ ?_ (measured_rim D E hB ho) (actualChain D E) (actual_boundary D E hB ho he) (chain_support D E)
    · intro j
      rw [measured_gap]
      exact mul_nonneg (by positivity) ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
    · intro j
      rw [measured_gap]
      exact physical_gap_cap D hu _
  · exact radius_lt_upperRadius.le.trans (le_of_lt (lt_of_not_ge hu))

theorem complete_angle_exit_of_separation (ho : OwnerOrder D E hB)
    (hsep : ∀ a b : Site, a≠b → allowed a.val b.val=false →
      4*D.rho^2 < sqDist (D.center (E a)) (D.center (E b))) : radius≤D.rho :=
  complete_angle_exit_of_edges D E hB ho (allowed_of_separation D E hsep)

end
end DiskCovering.N30.Lower.Candidate.Angles
