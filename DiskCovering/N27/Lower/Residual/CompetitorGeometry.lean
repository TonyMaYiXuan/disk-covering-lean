module

public import DiskCovering.N27.Lower.Residual.SourcePathDomain
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.N27.Lower.Classification.Bundle00

@[expose] public section

/-!
Actual strict competitors supply the phase coordinates used by the residual
certificates.  The first switch is the common gauge origin.  The cyclic
wrap uses the exact period field of the same physical boundary cycle.
A single rotation of centers and all witnesses removes this gauge phase;
every squared rod length is preserved.

Source incidence below refers to actual Voronoi faces and actual boundary
owners. It does not require a supplied continuous energy or angle-domain
certificate.
-/
namespace DiskCovering.N27.Lower.Residual.CompetitorGeometry
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.Geometry.Basic (sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators
noncomputable section

variable {R : ℝ} {n : ℕ}

def cycleIndex (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) : Fin C.ownerCycle.count := Fin.cast hcount.symm i

def turnsAt (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+2)) : ℝ :=
  C.ownerCycle.turns (Fin.cast (congrArg (fun k => k+1) hcount).symm i)

def anchor (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) : Point := C.ownerCycle.switch (cycleIndex C hcount i)

def owner (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) : Fin C.siteCount := C.ownerCycle.owner (cycleIndex C hcount i)

def phaseTurn (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1) : ℝ :=
  turnsAt C hcount 1

def gauge (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) : ℝ := turnsAt C hcount i.succ-phaseTurn C hcount

def coordinates (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin n) : ℝ := gauge C hcount i.succ

theorem gauge_zero (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1) :
    gauge C hcount 0 = 0 := by simp [gauge, phaseTurn]

theorem turns_coordinates (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1) :
    DiskCovering.N27.Lower.Residual.SourcePhysical.turns (coordinates C hcount) = gauge C hcount := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [DiskCovering.N27.Lower.Residual.SourcePhysical.turns] using (gauge_zero C hcount).symm
  · rfl

theorem cycleIndex_next (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) :
    C.ownerCycle.next (cycleIndex C hcount i) = cycleIndex C hcount (SourcePathDomain.Cyclic.next i) := by
  apply Fin.ext
  simp [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, cycleIndex, SourcePathDomain.Cyclic.next, hcount]

theorem anchor_eq_turn (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) : anchor C hcount i = boundaryPoint (turnsAt C hcount i.succ) := by
  change boundaryPoint (C.ownerCycle.turns (cycleIndex C hcount i).succ) = _
  unfold turnsAt
  apply congrArg boundaryPoint
  apply congrArg C.ownerCycle.turns
  apply Fin.ext
  rfl

theorem turnsAt_period (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1) :
    turnsAt C hcount (Fin.last (n+1)) = turnsAt C hcount 0+1 := by
  have hl : Fin.cast (congrArg (fun k => k+1) hcount).symm (Fin.last (n+1)) =
      Fin.last C.ownerCycle.count := by
    apply Fin.ext
    simpa only [Fin.val_cast, Fin.val_last] using hcount.symm
  have hz : Fin.cast (congrArg (fun k => k+1) hcount).symm (0 : Fin (n+2)) =
      (⟨0, by omega⟩ : Fin (C.ownerCycle.count+1)) := by apply Fin.ext; rfl
  simpa only [turnsAt, hl, hz] using C.ownerCycle.period

theorem turnsAt_strict (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1) :
    StrictMono (turnsAt C hcount) := by
  intro i j hij
  apply C.ownerCycle.turns_strict
  exact hij

theorem responsibility_eq_turns (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = n+1) (i : Fin (n+1)) :
    C.responsibilityAngle (cycleIndex C hcount i) =
      2*Real.pi*(turnsAt C hcount i.succ-turnsAt C hcount i.castSucc) := by
  have hs : (cycleIndex C hcount i).succ =
      Fin.cast (congrArg (fun k => k+1) hcount).symm i.succ := by apply Fin.ext; rfl
  have hc : (cycleIndex C hcount i).castSucc =
      Fin.cast (congrArg (fun k => k+1) hcount).symm i.castSucc := by apply Fin.ext; rfl
  simp only [Classification.ActualCompetitor.responsibilityAngle,
    DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc, hs, hc, turnsAt]
  ring

/-- The last gap is owner zero's actual responsibility interval across
its one-period seam; all other gaps are literal consecutive turn differences. -/
theorem gauge_span (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) :
    forwardSpan (gauge C hcount) i (SourcePathDomain.Cyclic.next i) =
      turnsAt C hcount (SourcePathDomain.Cyclic.next i).succ-turnsAt C hcount (SourcePathDomain.Cyclic.next i).castSucc := by
  have hB : 1 < n+1 := by
    have h := C.owners_range.1
    rw [← C.ownerCycle_count, hcount] at h
    omega
  by_cases hi : i.val+1 < n+1
  · have hn : (SourcePathDomain.Cyclic.next i).val = i.val+1 := by
      simp [SourcePathDomain.Cyclic.next, Nat.mod_eq_of_lt hi]
    have hw : ¬ (SourcePathDomain.Cyclic.next i).val < i.val := by omega
    have he : (SourcePathDomain.Cyclic.next i).castSucc = i.succ := by apply Fin.ext; exact hn
    simp only [forwardSpan, gauge, wrap, hw, ite_false, Rat.cast_zero, add_zero, he]
    ring
  · have hiLast : i.val+1 = n+1 := by omega
    have hn : SourcePathDomain.Cyclic.next i = (0 : Fin (n+1)) := by
      apply Fin.ext
      simp [SourcePathDomain.Cyclic.next, hiLast]
    have hl : i.succ = Fin.last (n+1) := by apply Fin.ext; exact hiLast
    have hv : 0 < i.val := by omega
    rw [hn]
    simp only [forwardSpan, gauge, wrap, Fin.val_zero, hv, ite_true,
      Rat.cast_one, hl, turnsAt_period]
    have hz : (0 : Fin (n+1)).succ = (1 : Fin (n+2)) := by apply Fin.ext; rfl
    have hc : (0 : Fin (n+1)).castSucc = (0 : Fin (n+2)) := by apply Fin.ext; rfl
    rw [hz, hc]
    ring

theorem gauge_cyclic_domain (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = n+1) : SourcePathDomain.Cyclic.Domain (gauge C hcount) := by
  intro i
  rw [gauge_span]
  constructor
  · exact (sub_pos.mpr (turnsAt_strict C hcount (show
      (SourcePathDomain.Cyclic.next i).castSucc < (SourcePathDomain.Cyclic.next i).succ by
        change (SourcePathDomain.Cyclic.next i).val < (SourcePathDomain.Cyclic.next i).val+1; omega))).le
  · have h := actual_responsibility_turn_cap C (cycleIndex C hcount (SourcePathDomain.Cyclic.next i))
    rw [responsibility_eq_turns] at h
    have he : 2*Real.pi*(turnsAt C hcount (SourcePathDomain.Cyclic.next i).succ-
        turnsAt C hcount (SourcePathDomain.Cyclic.next i).castSucc)/(2*Real.pi) =
        turnsAt C hcount (SourcePathDomain.Cyclic.next i).succ-turnsAt C hcount (SourcePathDomain.Cyclic.next i).castSucc := by
      field_simp [Real.pi_ne_zero]
    rwa [he] at h

theorem coordinates_cyclic_domain (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = n+1) :
    SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns (coordinates C hcount)) := by
  rw [turns_coordinates]
  exact gauge_cyclic_domain C hcount

theorem anchor_rods (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) :
    sqDist (anchor C hcount i) (C.centers (owner C hcount i)) ≤ C.coveringRadius^2 ∧
    sqDist (anchor C hcount i) (C.centers (owner C hcount (SourcePathDomain.Cyclic.next i))) ≤
      C.coveringRadius^2 := by
  simpa only [cycleIndex_next, anchor, owner] using
    (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.ownerCycle) C.covers_actual (cycleIndex C hcount i)

/-- One map per actual physical point, applied uniformly to the entire source. -/
def rotatePlacement {k : ℕ} (turn : ℝ) (p : Placement k) : Placement k where
  centerMap := p.centerMap
  anchors := fun i => rotatePoint turn (p.anchors i)
  faceWitness := fun f => rotatePoint turn (p.faceWitness f)

def rotateCenters {k : ℕ} (turn : ℝ) (C : Fin k → Point) : Fin k → Point :=
  fun i => rotatePoint turn (C i)

theorem rotated_position {k : ℕ} (turn : ℝ) (p : Placement k) (C : Fin k → Point)
    (v : DiskCovering.N27.Lower.Residual.PathDomain.Vertex) :
    (rotatePlacement turn p).position (rotateCenters turn C) v =
      rotatePoint turn (p.position C v) := by
  rcases v with (i | f) | i <;> rfl

theorem sqDist_rotate (turn : ℝ) (p q : Point) :
    sqDist (rotatePoint turn p) (rotatePoint turn q) = sqDist p q := by
  change sqNorm (vsub (rotatePoint turn p) (rotatePoint turn q)) = sqNorm (vsub p q)
  rw [rotatePoint_vsub, sqNorm_rotatePoint]

theorem premises_rotate {k : ℕ} (d : Data) (turn : ℝ)
    (p : Placement k) (C : Fin k → Point) (s : ℝ) (hp : p.Premises d C s) :
    (rotatePlacement turn p).Premises d (rotateCenters turn C) s := by
  intro e he
  rw [rotated_position, rotated_position, sqDist_rotate]
  exact hp e he

theorem rotated_anchor (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (p : Placement C.siteCount)
    (ha : ∀ i : Fin (n+1), p.anchors i.val = anchor C hcount i) (i : Fin (n+1)) :
    (rotatePlacement (-phaseTurn C hcount) p).anchors i.val =
      unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns (coordinates C hcount) i) := by
  change rotatePoint (-phaseTurn C hcount) (p.anchors i.val) = _
  rw [ha, anchor_eq_turn, rotatePoint_boundaryPoint, turns_coordinates]
  simp [gauge, phaseTurn, unitPoint, DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,
    boundaryPoint, sub_eq_add_neg]

/-- One actual common-cell witness per source hub. This permits two-site
faces and repeated physical labels. `SourceIncidence.GeneralIncidence`
constructs these witnesses from actual discrete adjacency; the special
constructor `ofFaces` retains the original trivalent-face interface.
Every source occurrence uses the same center map. -/
structure Incidence (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (d : Data) where
  center : ℕ → Fin C.siteCount
  witness : ℕ → Point
  arm_binding : ∀ e : d.Rod, d.Required e →
    match d.geometry.rods.get e with
    | (.anchor i, v) => ∃ j : Fin (n+1), i = j.val ∧
        (center v = owner C hcount j ∨ center v = owner C hcount (SourcePathDomain.Cyclic.next j))
    | (.face f, v) => VoronoiCell C.centers (center v) (witness f)

namespace Incidence

variable {C : ActualCompetitor R} {hcount : C.ownerCycle.count = n+1} {d : Data}

/-- Compatibility constructor for a literal map to actual trivalent faces. -/
def ofFaces (center : ℕ → Fin C.siteCount) (face : ℕ → C.Face)
    (binding : ∀ e : d.Rod, d.Required e →
      match d.geometry.rods.get e with
      | (.anchor i, v) => ∃ j : Fin (n+1), i = j.val ∧
          (center v = owner C hcount j ∨ center v = owner C hcount (SourcePathDomain.Cyclic.next j))
      | (.face f, v) => center v ∈ (face f).val) : Incidence C hcount d where
  center := center
  witness := fun f => C.faceWitness (face f)
  arm_binding := by
    intro e he
    have hb := binding e he
    rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
    cases hub with
    | anchor i => simpa only [hr] using hb
    | face f =>
        have hv : center v ∈ (face f).val := by simpa only [hr] using hb
        simpa only [hr] using C.faceWitness_nearest (face f) hv

def placement (I : Incidence C hcount d) : Placement C.siteCount where
  centerMap := I.center
  anchors := fun i => if h : i < n+1 then anchor C hcount ⟨i,h⟩ else (0,0)
  faceWitness := I.witness

theorem anchors (I : Incidence C hcount d) (i : Fin (n+1)) :
    I.placement.anchors i.val = anchor C hcount i := by
  change (if h : i.val < n+1 then anchor C hcount ⟨i.val,h⟩ else (0,0)) = _
  rw [dite_eq_left i.isLt]

theorem premises (I : Incidence C hcount d) :
    I.placement.Premises d C.centers C.coveringRadius := by
  apply I.placement.premises_of_incidence d C.centers C.coveringRadius
    (fun i v => ∃ j : Fin (n+1), i = j.val ∧
      (I.center v = owner C hcount j ∨ I.center v = owner C hcount (SourcePathDomain.Cyclic.next j)))
    (fun f v => VoronoiCell C.centers (I.center v) (I.witness f))
  · intro i v binding
    rcases binding with ⟨j, rfl, hj⟩
    have hh := anchor_rods C hcount j
    rcases hj with hj | hj
    · simpa only [placement, DiskCovering.N27.Lower.Residual.Placement.point, dite_eq_left j.isLt, hj] using hh.1
    · simpa only [placement, DiskCovering.N27.Lower.Residual.Placement.point, dite_eq_left j.isLt, hj] using hh.2
  · intro f v binding
    exact cell_distance_le C.covers_actual binding
  · exact I.arm_binding

end Incidence

/-- Any already established source exclusion on cyclic coordinates applies
to an actual cover through its discrete incidence, with no supplied angle
or LP-domain premise. -/
theorem excluded_of_cyclic_source (d : Data)
    (hexclude : ∀ {k : ℕ} (centers : Fin k → Point) (p : Placement k) (s : ℝ),
      0 ≤ s → s ≤ upperRadius → p.Premises d centers s →
      ∀ x : DiskCovering.N27.Lower.Residual.PhaseLeaf.RVec n, SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) →
      (∀ i : Fin (n+1), p.anchors i.val = unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)) → False)
    (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (I : Incidence C hcount d) : False := by
  let phase := -phaseTurn C hcount
  exact hexclude (rotateCenters phase C.centers) (rotatePlacement phase I.placement)
    C.coveringRadius C.radius_nonneg C.below_upper.le
    (premises_rotate d phase I.placement C.centers C.coveringRadius I.premises)
    (coordinates C hcount) (coordinates_cyclic_domain C hcount)
    (rotated_anchor C hcount I.placement I.anchors)



end
end DiskCovering.N27.Lower.Residual.CompetitorGeometry
