module

public import DiskCovering.N26.Lower.B15.RimLast.OriginalTurns
public import DiskCovering.N26.Lower.B15.Physical.Chart
public import DiskCovering.N26.Lower.B15.Macro.Angles

@[expose] public section

namespace DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (planePoint)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi Macro.Residual.B15Macro Macro.Residual.B15Macro.Angles
open scoped BigOperators
noncomputable section

def residue (j : ℤ) : Fin 15 := ⟨(j % 15).toNat, by omega⟩

/-- The starting index is the physical switch between owners i and i+1. -/
def destination (i : Fin 15) (t : Fin 7) : Fin 15 :=
  residue ((i.val : ℤ) + (t.val + 1 : ℕ))

def rotatedSq (t : Fin 7) (p q : Point) : ℝ :=
  (q.1 - ((ArcBudget.C t : ℝ)*p.1 - (ArcBudget.S t : ℝ)*p.2))^2 +
  (q.2 - ((ArcBudget.C t : ℝ)*p.2 + (ArcBudget.S t : ℝ)*p.1))^2

private def phaseLift (θ : Fin 15 → ℝ) (j : ℤ) : ℝ :=
  θ (residue j) / (2*Real.pi) + ((j / 15 : ℤ) : ℝ)

private theorem phase_period (θ : Fin 15 → ℝ) (j : ℤ) :
    phaseLift θ (j+15) = phaseLift θ j + 1 := by
  have hs : residue (j+15) = residue j := by
    apply Fin.ext
    change ((j+15)%15).toNat = (j%15).toNat
    omega
  have hq : (j+15)/15 = j/15+1 := by omega
  unfold phaseLift
  rw [hs,hq,Int.cast_add,Int.cast_one]
  ring

private theorem phase_step (θ : Fin 15 → ℝ) (j : ℤ) :
    phaseLift θ (j+1) - phaseLift θ j =
      turnBetween θ (residue j) (residue (j+1)) := by
  unfold phaseLift turnBetween
  by_cases seam : j%15=14
  · have ltj : residue (j+1) < residue j := by
      change ((j+1)%15).toNat < (j%15).toNat
      omega
    have hq : (j+1)/15=j/15+1 := by omega
    rw [ite_eq_left ltj,hq,Int.cast_add,Int.cast_one]
    ring
  · have nlt : ¬residue (j+1) < residue j := by
      change ¬((j+1)%15).toNat < (j%15).toNat
      omega
    have hq : (j+1)/15=j/15 := by omega
    rw [ite_eq_right nlt,hq]
    ring

private theorem phase_step_bounds {θ : Fin 15 → ℝ} (hθ : PhysicalGaps θ) (j : ℤ) :
    0 ≤ phaseLift θ (j+1) - phaseLift θ j ∧
    phaseLift θ (j+1) - phaseLift θ j ≤ (ArcBudget.arcCap : ℝ) := by
  rw [phase_step]
  have span : (relative (residue j) (residue (j+1))).val = 1 := by
    change (((j+1)%15).toNat+15-(j%15).toNat)%15 = 1
    omega
  obtain ⟨dom,_,_⟩ := physical_cut hθ (residue j) (residue (j+1))
  obtain ⟨lo,hi⟩ := dom
  change ((max 0 (1-(15-((relative (residue j) (residue (j+1))).val:ℚ))*Candidate.Response.cap) : ℚ) : ℝ) ≤ _ at lo
  change _ ≤ ((min 1 (((relative (residue j) (residue (j+1))).val:ℚ)*Candidate.Response.cap) : ℚ) : ℝ) at hi
  rw [span] at lo hi
  norm_num [Candidate.Response.cap,ArcBudget.arcCap] at lo hi ⊢
  constructor <;> linarith

private theorem lift_unit (θ : Fin 15 → ℝ) (j : ℤ) :
    unitAt (2*Real.pi*phaseLift θ j) = unitAt (θ (residue j)) := by
  have angle : 2*Real.pi*phaseLift θ j =
      θ (residue j) + ((j/15:ℤ):ℝ)*(2*Real.pi) := by
    unfold phaseLift
    field_simp [Real.pi_ne_zero]
  rw [angle]
  simp only [unitAt,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

private theorem point_budget {θ : Fin 15 → ℝ} (hθ : PhysicalGaps θ) (i : Fin 15) (t : Fin 7) :
    rotatedSq t (unitAt (θ i)) (unitAt (θ (destination i t))) ≤ (ArcBudget.F t : ℝ) := by
  let j : ℤ := i.val
  have start : residue j = i := by
    apply Fin.ext
    change ((i.val:ℤ)%15).toNat = i.val
    have := i.isLt
    omega
  have h := ArcBudget.lifted_rod (phaseLift θ) (phase_period θ) (phase_step_bounds hθ) j t
  change rotatedSq t (unitAt (2*Real.pi*phaseLift θ j))
      (unitAt (2*Real.pi*phaseLift θ (j+(t.val+1:ℕ)))) ≤ _ at h
  rw [lift_unit,lift_unit,start] at h
  exact h

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {faces : DiskCovering.N26.Lower.Residual.FanTopology.Faces}

def chartPin (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D faces) (i : Fin 15) : Point :=
  planePoint T.reverse (D.boundary.switch (T.pin i))

private theorem negPoint (a : ℝ) : planePoint true (boundaryPoint a) = boundaryPoint (-a) := by
  simp [planePoint,boundaryPoint,Real.cos_neg,Real.sin_neg]

theorem chart_angles (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D faces) (cap : R ≤ workingUpper) :
    ∃ θ : Fin 15 → ℝ, PhysicalGaps θ ∧ ∀ i, chartPin T i = unitAt (θ i) := by
  cases hr : T.reverse with
  | false =>
    have forward : ∀ i,T.pin (finRotate 15 i)=D.boundary.next (T.pin i) := by
      simpa [DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart.pin,hr] using T.cyclic
    obtain ⟨θ,gaps,pins⟩ := ordered_switches T.pin forward cap
    exact ⟨θ,gaps,by simpa [chartPin,hr,planePoint] using pins⟩
  | true =>
    have back : ∀ i,D.boundary.next (T.arc (finRotate 15 i))=T.arc i := by
      simpa only [hr,ite_true] using T.cyclic
    have rev : ∀ i,D.boundary.next (T.pin (finRotate 15 i))=T.pin i := by
      intro i
      simpa [DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart.pin,hr] using back (finRotate 15 i)
    let d : Fin 15 → ℝ := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.pin i)
    apply lift_gaps (chartPin T) d (-(D.boundary.turns (T.pin 0).succ))
    · simpa only [chartPin,hr,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch] using
        negPoint (D.boundary.turns (T.pin 0).succ)
    · intro i
      change planePoint T.reverse (D.boundary.switch (T.pin (finRotate 15 i))) =
        rotatePoint ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.pin i)) (planePoint T.reverse (D.boundary.switch (T.pin i)))
      rw [hr,D.boundary.switch_eq_next_start (T.pin (finRotate 15 i)),rev i,negPoint]
      unfold DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch Energy.Analytic.RadialStrictVoronoiCover.arc
      rw [negPoint,rotatePoint_boundaryPoint]
      congr 1
      ring
    · exact fun i => ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,Classification.CandidateMap.physical_step_bound D cap _⟩
    · exact (T.pin.sum_comp (Energy.Analytic.RadialStrictVoronoiCover.arc D)).trans (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)

/-- For every cut of an actual oriented face chart, all seven charged rods
    have their frozen budgets in the plane used for that very chart. -/
theorem chart_pin_budget (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D faces) (cap : R ≤ workingUpper)
    (i : Fin 15) (t : Fin 7) :
    rotatedSq t (chartPin T i) (chartPin T (destination i t)) ≤ (ArcBudget.F t : ℝ) := by
  obtain ⟨θ,geometry,pins⟩ := chart_angles T cap
  rw [pins,pins]
  exact point_budget geometry i t

end
end DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast
