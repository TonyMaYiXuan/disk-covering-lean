module

public import DiskCovering.N15.Lower.Classification.FanBounds
public import DiskCovering.Geometry.Radial.FiniteArcCapacity
public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import DiskCovering.N15.Lower.Classification.ActualLinks

@[expose] public section

/-! Same-point geometry for the whole-fan budget, including ear owners.
An arc is charged with its full original responsibility, even if its two
endpoints reach the common inner center through two different actual faces.
-/
namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Circle.CircleArcConvexity

noncomputable section

theorem arcsin_three_majorant_lt_cap :
    Real.arcsin (3*radiusMajorant) < Real.pi*sixRodCap := by
  have hH : 0 ≤ Real.pi*sixRodCap ∧ Real.pi*sixRodCap ≤ Real.pi/2 := by
    constructor <;> norm_num [sixRodCap,sixRodCapRat] <;> linarith [Real.pi_pos]
  have hU : 3*radiusMajorant ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [radiusMajorant_pos,radiusMajorant_lt_one_third]
  by_contra! hn
  have hs := Real.monotoneOn_sin
    (show Real.pi*sixRodCap ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos,hH.1],hH.2⟩)
    (Real.arcsin_mem_Icc (3*radiusMajorant)) hn
  rw [Real.sin_arcsin hU.1 hU.2] at hs
  exact (not_lt_of_ge hs) three_radiusMajorant_lt_sin_sixRodCap

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- A real boundary contact, its actual owner and one actual common face
give a three-rod path to the same inner center. -/
theorem boundary_contact_three_rod (hρ : ρ < radiusMajorant)
    (i b : Fin D.prepared.m) (f : D.prepared.toPreparedCover.Face)
    (hi : i ∈ f.val) (hb : b ∈ f.val) (q : Point)
    (hq : VoronoiCell D.prepared.center b q) :
    sqDist q (D.prepared.center i) ≤ 9*radiusMajorant^2 := by
  let w := D.prepared.toPreparedCover.faceWitness f
  have hqb : length (vsub q (D.prepared.center b)) ≤ ρ :=
    length_le_of_sq_le D.prepared.cover.1 (cell_distance_le D.prepared.cover hq)
  have hwb : length (vsub w (D.prepared.center b)) ≤ ρ :=
    length_le_of_sq_le D.prepared.cover.1 (D.actual_face_rods f hb)
  have hwi : length (vsub w (D.prepared.center i)) ≤ ρ :=
    length_le_of_sq_le D.prepared.cover.1 (D.actual_face_rods f hi)
  have hqw := length_vsub_triangle q (D.prepared.center b) w
  rw [length_vsub_swap (D.prepared.center b) w] at hqw
  have hqi := length_vsub_triangle q w (D.prepared.center i)
  have hl : length (vsub q (D.prepared.center i)) < 3*radiusMajorant := by linarith
  have hsq := length_sq (vsub q (D.prepared.center i))
  have hn := length_nonneg (vsub q (D.prepared.center i))
  change length (vsub q (D.prepared.center i))^2 = sqDist q (D.prepared.center i) at hsq
  nlinarith [radiusMajorant_pos]

/-- A finite set of actual responsibility arcs fits into one three-rod
footprint when all of its real endpoints do.  No common lift, contiguity,
or disjointness beyond the actual owner-cycle theorem is assumed. -/
theorem responsibility_sum_le_of_three_rod_endpoints (hρ : ρ < radiusMajorant)
    (p : Point) (owners : Finset (Fin D.boundaryCount))
    (hleft : ∀ i ∈ owners,sqDist (boundaryPoint (D.cycle.turns i.castSucc)) p ≤
      9*radiusMajorant^2)
    (hright : ∀ i ∈ owners,sqDist (boundaryPoint (D.cycle.turns i.succ)) p ≤
      9*radiusMajorant^2) :
    (∑ i ∈ owners,D.responsibility i) ≤ sixRodCap := by
  let lo : Fin D.boundaryCount → ℝ := fun i => 2*Real.pi*D.cycle.turns i.castSucc
  let hi : Fin D.boundaryCount → ℝ := fun i => 2*Real.pi*D.cycle.turns i.succ
  let r : ℝ := 3*radiusMajorant/2
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    exact div_nonneg (mul_nonneg (by norm_num) radiusMajorant_pos.le) (by norm_num)
  have hrhalf : r < 1/2 := by dsimp [r]; linarith [radiusMajorant_lt_one_third]
  have hρhalf : ρ < 1/2 := hρ.trans
    (radiusMajorant_lt_one_third.trans (by norm_num))
  have hpoint (u : ℝ) : unitPoint (2*Real.pi*u) = boundaryPoint u := by
    simp [unitPoint,polarPoint,boundaryPoint]
  have hord (i : Fin D.boundaryCount) (_hi : i ∈ owners) : lo i < hi i := by
    have hp := D.cycle.arc_span_pos i
    dsimp [lo,hi]
    nlinarith [Real.pi_pos]
  have hshort (i : Fin D.boundaryCount) (_hi : i ∈ owners) : hi i-lo i ≤ Real.pi/3 := by
    have hs := D.cycle.arc_span_lt_one_sixth D.prepared.normalizedCover hρhalf i
    dsimp [lo,hi]
    nlinarith [Real.pi_pos]
  have hends (i : Fin D.boundaryCount) (hiS : i ∈ owners) :
      sqDist p (unitPoint (lo i)) ≤ 4*r^2 ∧ sqDist p (unitPoint (hi i)) ≤ 4*r^2 := by
    have hl := hleft i hiS
    have hr := hright i hiS
    have he (a b : Point) : sqDist a b = sqDist b a := by unfold sqDist; ring
    dsimp [lo,hi]
    rw [hpoint,hpoint,he p (boundaryPoint (D.cycle.turns i.castSucc)),
      he p (boundaryPoint (D.cycle.turns i.succ))]
    dsimp [r]
    constructor <;> nlinarith
  have hdis (i : Fin D.boundaryCount) (hiS : i ∈ owners)
      (j : Fin D.boundaryCount) (hjS : j ∈ owners) (hij : i ≠ j) :
      DiskCovering.Geometry.Radial.BoundaryArcCapacity.CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j) := by
    intro x hx y hy heq
    let u := x/(2*Real.pi)
    let v := y/(2*Real.pi)
    have hpi : 0 < 2*Real.pi := by positivity
    have hu : u ∈ Set.Ioo (D.cycle.turns i.castSucc) (D.cycle.turns i.succ) := by
      dsimp [u]
      constructor
      · apply (lt_div_iff₀ hpi).mpr
        dsimp [lo] at hx
        nlinarith [hx.1]
      · apply (div_lt_iff₀ hpi).mpr
        dsimp [hi] at hx
        nlinarith [hx.2]
    have hv : v ∈ Set.Ioo (D.cycle.turns j.castSucc) (D.cycle.turns j.succ) := by
      dsimp [v]
      constructor
      · apply (lt_div_iff₀ hpi).mpr
        dsimp [lo] at hy
        nlinarith [hy.1]
      · apply (div_lt_iff₀ hpi).mpr
        dsimp [hi] at hy
        nlinarith [hy.2]
    apply D.cycle.open_arcs_point_disjoint hij hu hv
    have huPoint : unitPoint x = boundaryPoint u := by
      rw [unitPoint_eq_boundaryPoint]
    have hvPoint : unitPoint y = boundaryPoint v := by
      rw [unitPoint_eq_boundaryPoint]
    rwa [huPoint,hvPoint] at heq
  have hbudget := DiskCovering.Geometry.Radial.FiniteArcCapacity.sum_arc_lengths_le owners lo hi hr0 hrhalf
    hord hshort (fun i hiS => (hends i hiS).1) (fun i hiS => (hends i hiS).2) hdis
  have hsum : (∑ i ∈ owners,(hi i-lo i)) =
      2*Real.pi*(∑ i ∈ owners,D.responsibility i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [lo,hi,responsibility]
    ring
  rw [hsum] at hbudget
  have hr : 2*r = 3*radiusMajorant := by dsimp [r]; ring
  rw [hr] at hbudget
  have hcap := arcsin_three_majorant_lt_cap
  nlinarith [Real.pi_pos]

theorem fan_steps_of_actual_endpoint_paths (hρ : ρ < radiusMajorant)
    (p : Point) (owners : Finset (Fin D.boundaryCount)) {steps : Nat}
    (hcount : owners.card = steps+1)
    (hleft : ∀ i ∈ owners,sqDist (boundaryPoint (D.cycle.turns i.castSucc)) p ≤
      9*radiusMajorant^2)
    (hright : ∀ i ∈ owners,sqDist (boundaryPoint (D.cycle.turns i.succ)) p ≤
      9*radiusMajorant^2) : steps ≤ D.boundaryCount-7 :=
  whole_fan_step_bound D.responsibility D.responsibility_sum
    (fun i => (D.responsibility_lt_cap hρ i).le) owners hcount
    (D.responsibility_sum_le_of_three_rod_endpoints hρ p owners hleft hright)

theorem owner_left_cell_previous (b : Fin D.boundaryCount) :
    VoronoiCell D.prepared.center (D.cycle.owner (D.boundaryPrev b))
      (boundaryPoint (D.cycle.turns b.castSucc)) := by
  have h := (D.cycle.switch_cells (D.boundaryPrev b)).1
  rw [D.cycle.switch_eq_next_start,D.next_boundaryPrev b] at h
  exact h

theorem owner_right_cell_next (b : Fin D.boundaryCount) :
    VoronoiCell D.prepared.center (D.cycle.owner (D.cycle.next b))
      (boundaryPoint (D.cycle.turns b.succ)) :=
  (D.cycle.switch_cells b).2

/-- Original fan owners either share a real face with the fan center, or
are the middle owner of an ear whose two neighboring owners share real
faces with that same center.  The witnesses may differ at the two ends. -/
def FanOwnerFaces (p : Fin D.prepared.m) (b : Fin D.boundaryCount) : Prop :=
  (∃ f : D.prepared.toPreparedCover.Face,p ∈ f.val ∧ D.cycle.owner b ∈ f.val) ∨
  ((∃ f : D.prepared.toPreparedCover.Face,
      p ∈ f.val ∧ D.cycle.owner (D.boundaryPrev b) ∈ f.val) ∧
   (∃ f : D.prepared.toPreparedCover.Face,
      p ∈ f.val ∧ D.cycle.owner (D.cycle.next b) ∈ f.val))

theorem FanOwnerFaces.endpoint_bounds (hρ : ρ < radiusMajorant)
    {p : Fin D.prepared.m} {b : Fin D.boundaryCount} (h : D.FanOwnerFaces p b) :
    sqDist (boundaryPoint (D.cycle.turns b.castSucc)) (D.prepared.center p) ≤
        9*radiusMajorant^2 ∧
    sqDist (boundaryPoint (D.cycle.turns b.succ)) (D.prepared.center p) ≤
        9*radiusMajorant^2 := by
  rcases h with ⟨f,hp,hb⟩ | ⟨⟨f,hp,hb⟩,⟨g,hp',hb'⟩⟩
  · exact ⟨D.boundary_contact_three_rod hρ p (D.cycle.owner b) f hp hb _
      (D.cycle.arc_endpoints b).1,
      D.boundary_contact_three_rod hρ p (D.cycle.owner b) f hp hb _
        (D.cycle.arc_endpoints b).2⟩
  · exact ⟨D.boundary_contact_three_rod hρ p (D.cycle.owner (D.boundaryPrev b))
        f hp hb _ (D.owner_left_cell_previous b),
      D.boundary_contact_three_rod hρ p (D.cycle.owner (D.cycle.next b))
        g hp' hb' _ (D.owner_right_cell_next b)⟩

/-- The step cap after the real fan/ear face incidences are identified.
The entire original responsibility of each ear middle is still charged. -/
theorem fan_steps_of_actual_faces (hρ : ρ < radiusMajorant)
    (p : Fin D.prepared.m) (owners : Finset (Fin D.boundaryCount)) {steps : Nat}
    (hcount : owners.card = steps+1)
    (hfaces : ∀ b ∈ owners,D.FanOwnerFaces p b) : steps ≤ D.boundaryCount-7 := by
  apply D.fan_steps_of_actual_endpoint_paths hρ (D.prepared.center p) owners hcount
  · intro b hb
    exact (FanOwnerFaces.endpoint_bounds D hρ (hfaces b hb)).1
  · intro b hb
    exact (FanOwnerFaces.endpoint_bounds D hρ (hfaces b hb)).2

end ActualBoundaryData
end
end DiskCovering.N15.Lower.Classification
