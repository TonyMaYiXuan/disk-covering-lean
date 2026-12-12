module

public import DiskCovering.N26.Lower.Classification.CandidateMap
public import DiskCovering.N26.Lower.Candidate.Sharp
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.N26.Lower.Candidate.ActualRootAngles

@[expose] public section

namespace DiskCovering.N26.Lower.Classification.CandidateMap
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Candidate
open scoped BigOperators
noncomputable section

theorem physical_step_bound {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hR : R ≤ workingUpper) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i ≤ (Candidate.Response.cap:ℝ) := by
  exact ((Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [Candidate.Response.cap])
    ((D.rho_lt.trans_le hR).trans_le workingUpper_le_sin_physicalCap) i).le

private def flip (p : Point) : Point := (p.1,-p.2)

private theorem flip_unit (t : ℝ) : flip (boundaryPoint t) = boundaryPoint (-t) := by
  simp [flip,boundaryPoint,Real.cos_neg,Real.sin_neg]

private theorem flip_rod (p q : Point) : length (vsub (flip p) (flip q)) = length (vsub p q) := by
  unfold length
  congr 1
  dsimp [flip,vsub,sqNorm]
  ring

private def prefixGap (d : Anchor → ℝ) (k : ℕ) : ℝ := ∑ i, if i.val<k then d i else 0

private theorem prefix_succ (d : Anchor → ℝ) (i : Anchor) :
    prefixGap d (i.val+1) = prefixGap d i.val + d i := by
  have term (a : Anchor) : (if a.val < i.val+1 then d a else 0) =
      (if a.val < i.val then d a else 0) + (if a=i then d a else 0) := by
    by_cases h : a=i
    · simp [h]
    · have hn : a.val≠i.val := fun e => h (Fin.ext e)
      by_cases ht : a.val < i.val
      · simp [ht,h,show a.val < i.val+1 by omega]
      · simp [ht,h,show ¬a.val < i.val+1 by omega]
  unfold prefixGap
  simp_rw [term]
  simp [Finset.sum_add_distrib]

theorem lift_gaps (p : Anchor → Point) (d : Anchor → ℝ) (b : ℝ)
    (start : p 0 = boundaryPoint b)
    (step : ∀ i, p (finRotate 16 i) = rotatePoint (d i) (p i))
    (range : ∀ i, 0≤d i ∧ d i≤(Candidate.Response.cap:ℝ)) (sum : ∑ i,d i=1) :
    ∃ η : Anchor → ℝ, Candidate.Response.PhysicalGaps η ∧ ∀ j, p j=unitAt (η j) := by
  let η : Anchor → ℝ := fun j => 2*Real.pi*(b+prefixGap d j.val)
  refine ⟨η,⟨2*Real.pi*b,d,range,sum,fun j => by
    have atoms : (∑ i, if i.val < j.val then d i else 0) = (∑ i, if i < j then d i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rfl
    dsimp only [η,prefixGap]
    rw [atoms]
    ring⟩,?_⟩
  have go (k : ℕ) (hk : k<16) : p ⟨k,hk⟩ = boundaryPoint (b+prefixGap d k) := by
    induction k with
    | zero => simpa [prefixGap] using start
    | succ k ih =>
      let i : Anchor := ⟨k,by omega⟩
      have hn : finRotate 16 i = ⟨k+1,hk⟩ := by
        apply Fin.ext
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Nat.mod_eq_of_lt hk]
      rw [← hn,step,show p i = _ from ih (by omega),rotatePoint_boundaryPoint,
        show k+1=i.val+1 from rfl,prefix_succ]
      congr 1
      ring
  exact fun j => go j.val j.isLt

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (T : CandidateMap D)
include T

theorem ordered_competitor (hR : R ≤ workingUpper) :
    ∃ (z : Node → Point) (η : Anchor → ℝ), Candidate.Response.PhysicalGaps η ∧
      (∀ j, z (anchorNode j)=unitAt (η j)) ∧
      ∀ e, length (vsub (z (edge e).1) (z (edge e).2)) ≤ D.rho := by
  have physical := physical_step_bound D hR
  have anchor (i : Anchor) : T.point (anchorNode i) = T.pinPoint i := by simp [CandidateMap.point]
  rcases T.cyclic with forward | reverse
  · let d : Anchor → ℝ := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.pin (finRotate 16 i))
    have sum : ∑ i,d i=1 :=
      (Equiv.sum_comp (finRotate 16) (fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.pin i))).trans ((T.pin.sum_comp (Energy.Analytic.RadialStrictVoronoiCover.arc D)).trans (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D))
    obtain ⟨η,hη,hp⟩ := lift_gaps T.pinPoint d (D.boundary.turns (T.pin 0).succ) rfl (by
      intro i
      change D.boundary.switch (T.pin (finRotate 16 i)) =
        rotatePoint ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.pin (finRotate 16 i))) (D.boundary.switch (T.pin i))
      rw [D.boundary.switch_eq_next_start (T.pin i),← forward i,rotatePoint_boundaryPoint]
      unfold DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch Energy.Analytic.RadialStrictVoronoiCover.arc
      congr 1
      ring) (fun i => ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,physical _⟩) sum
    exact ⟨T.point,η,hη,fun j => (anchor j).trans (hp j),T.rod_le⟩
  · let d : Anchor → ℝ := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.pin i)
    obtain ⟨η,hη,hp⟩ := lift_gaps (fun i => flip (T.pinPoint i)) d
      (-(D.boundary.turns (T.pin 0).succ)) (flip_unit _) (by
      intro i
      change flip (D.boundary.switch (T.pin (finRotate 16 i))) =
        rotatePoint ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.pin i)) (flip (D.boundary.switch (T.pin i)))
      rw [D.boundary.switch_eq_next_start (T.pin (finRotate 16 i)),reverse i,flip_unit]
      unfold DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch Energy.Analytic.RadialStrictVoronoiCover.arc
      rw [flip_unit,rotatePoint_boundaryPoint]
      congr 1
      ring) (fun i => ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,physical _⟩) ((T.pin.sum_comp (Energy.Analytic.RadialStrictVoronoiCover.arc D)).trans (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D))
    exact ⟨fun i => flip (T.point i),η,hη,
      fun j => (congrArg flip (anchor j)).trans (hp j),fun e => (flip_rod _ _).le.trans (T.rod_le e)⟩

/-- The same unconditionally checked candidate network is sharp for either
cyclic orientation of a transported original competitor. -/
theorem lower (hR : R ≤ workingUpper) : radius ≤ D.rho := by
  obtain ⟨z,η,hη,hz,rods⟩ := T.ordered_competitor hR
  exact DiskCovering.N26.Lower.Candidate.mapped_sharp η z D.rho hη hz rods

end
end DiskCovering.N26.Lower.Classification.CandidateMap
