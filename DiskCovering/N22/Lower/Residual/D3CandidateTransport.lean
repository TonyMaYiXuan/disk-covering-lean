module

public import DiskCovering.N22.Lower.Candidate.JointLower
public import DiskCovering.N22.Lower.Classification.D3Annulus
public import DiskCovering.N22.Lower.Residual.D3InnerEarLower

@[expose] public section

/-!
The sharp candidate network on the sites and pins of a strict competitor.
The radius used throughout this transport is the actual `D.rho`; replacing
it by the rational auxiliary radius would lose the sharp contradiction.
The finite binding record below contains only labels and face incidences.
The circular lift and all distance inequalities are constructed here.
-/

namespace DiskCovering.N22.Lower.Residual.D3CandidateTransport

open DiskCovering.N22.Lower.Residual.Classification DiskCovering.N22.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover}

/-- A literal copy of the candidate incidence graph inside the actual
diagram.  `base` is the owner immediately after candidate anchor zero. -/
structure ActualData (D : StrictVoronoiCover) where
  base : Fin D.B
  site : Fin 22 → Fin D.m
  face : Fin 28 → D.Face
  face_mem : ∀ f k,site (N22.Root.faces f k)∈(face f).val
  owner_before : ∀ e,site (Candidate.Joint.owner e 0)=
    D.boundary.owner (D.ownerPrevious (D.ownerAdvance base e.val))
  owner_after : ∀ e,site (Candidate.Joint.owner e 1)=
    D.boundary.owner (D.ownerAdvance base e.val)

def ActualData.anchor (A : ActualData D) (e : Fin 14) : Point :=
  boundaryPoint (D.liftedBoundaryTurn A.base e.val)

theorem ActualData.anchor_after (A : ActualData D) (e : Fin 14) :
    A.anchor e=boundaryPoint
      (D.boundary.turns (D.ownerAdvance A.base e.val).castSucc) :=
  D.liftedBoundaryTurn_point A.base e.val

theorem ActualData.anchor_before (A : ActualData D) (e : Fin 14) :
    A.anchor e=boundaryPoint
      (D.boundary.turns (D.ownerPrevious (D.ownerAdvance A.base e.val)).succ) := by
  rw [A.anchor_after]
  symm
  change D.boundary.switch (D.ownerPrevious (D.ownerAdvance A.base e.val))=_
  rw [D.boundary.switch_eq_next_start,D.owner_next_previous]

def ActualData.distances (A : ActualData D) : Candidate.Joint.DistanceInterface D.rho where
  center := fun i => D.center (A.site i)
  witness := fun f => D.witness (A.face f)
  anchor := A.anchor
  face_distance := fun f k => D.witness_rods (A.face f) (A.face_mem f k)
  anchor_distance := by
    intro e k
    fin_cases k
    · change sqDist (A.anchor e) (D.center (A.site (Candidate.Joint.owner e 0)))≤D.rho^2
      rw [A.owner_before,A.anchor_before]
      exact (D.anchor_rods (D.ownerPrevious (D.ownerAdvance A.base e.val))).2
    · change sqDist (A.anchor e) (D.center (A.site (Candidate.Joint.owner e 1)))≤D.rho^2
      rw [A.owner_after,A.anchor_after]
      exact (D.anchor_rods (D.ownerAdvance A.base e.val)).1
  anchor_unit := fun e => boundaryPoint_sqNorm _

theorem fourteen_window_sum (hB : D.B=14) (base : Fin D.B) :
    D.ownerWindowSum base 14=1 := by
  have hc := D.ownerWindow_card (Or.inr hB) base (show 14≤D.B by omega)
  have hall : D.ownerWindow base 14=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Fintype.card_fin,hc]
    exact hB.le
  have hs := D.ownerWindow_sum_eq (Or.inr hB) base (show 14≤D.B by omega)
  rw [hall] at hs
  simpa only [(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)] using hs.symm

def ActualData.lift (hB : D.B=14) (A : ActualData D) :
    Candidate.Joint.CyclicLift A.distances.anchor where
  angle := fun i => 2*Real.pi*D.liftedBoundaryTurn A.base i.val
  point := fun i => rfl
  one_turn := by
    have hs := fourteen_window_sum hB A.base
    change 2*Real.pi*D.liftedBoundaryTurn A.base 14=
      2*Real.pi*D.liftedBoundaryTurn A.base 0+2*Real.pi
    rw [D.liftedBoundaryTurn_zero]
    dsimp [DiskCovering.N22.Lower.Classification.StrictVoronoiCover.liftedBoundaryTurn]
    rw [hs]
    ring
  gap_nonneg := by
    intro i
    change 0≤2*Real.pi*D.liftedBoundaryTurn A.base (i.val+1)-
      2*Real.pi*D.liftedBoundaryTurn A.base i.val
    rw [D.liftedBoundaryTurn_succ]
    have hm := mul_nonneg (by positivity : 0≤2*Real.pi)
      ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (D.ownerAdvance A.base i.val)).le
    nlinarith
  gap_upper := by
    intro i
    change 2*Real.pi*D.liftedBoundaryTurn A.base (i.val+1)-
        2*Real.pi*D.liftedBoundaryTurn A.base i.val≤
      2*Real.pi*(Candidate.Joint.Gram.arcCap:ℝ)
    rw [D.liftedBoundaryTurn_succ]
    have hcap := (D.arc_lt_cap (D.ownerAdvance A.base i.val)).le
    have hsame : (boundaryArcCap:ℝ)=(Candidate.Joint.Gram.arcCap:ℝ) := by
      norm_num [boundaryArcCap,Candidate.Joint.Gram.arcCap]
    rw [hsame] at hcap
    have hm := mul_le_mul_of_nonneg_left hcap (by positivity : 0≤2*Real.pi)
    nlinarith

/-- The candidate graph cannot be realized by this strict competitor.
No rational-radius relaxation is used on the 112 actual rods. -/
theorem ActualData.excludes (hB : D.B=14) (A : ActualData D) : False := by
  have h := Candidate.Joint.radius_le_of_cyclicLift D.radius_nonneg
    A.distances (A.lift hB)
  exact (not_le_of_gt D.rho_lt) h

end
end DiskCovering.N22.Lower.Residual.D3CandidateTransport
