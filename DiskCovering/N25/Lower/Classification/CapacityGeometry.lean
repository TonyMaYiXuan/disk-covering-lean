module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.N25.Lower.Classification.Preparation
public import DiskCovering.N25.Lower.Residual.CapacityWheel

@[expose] public section

/-!
Consumption of the capacity certificates by actual N25 geometry.

A supported star stores only original face incidences and boundary-owner
labels.  All arc domains, chord domains, the complete star phase budget,
the complementary boundary-arc budget, and individual E/J capacities are
proved below.  The last wheel exits retain the geometric total signed turn:
the existence and winding of a required wheel are separate topological
obligations, never numerical certificate fields.
-/

namespace DiskCovering.N25.Lower.Classification.CapacityGeometry
open Root (radius_lt_quarter)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry Geometry.UnitDiskVoronoi.VoronoiStarBudget

open scoped BigOperators

noncomputable section

theorem cover_upper {ρ : ℝ} (C : Prepared25 ρ) : covers C.m C.center Residual.Capacity.upper :=
  Geometry.Radial.RadialNormalization.covers_mono_radius C.cover
    (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le

theorem radius_lt_half {ρ : ℝ} (C : Prepared25 ρ) : ρ<1/2 :=
  C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))

abbrev StarFace {ρ : ℝ} (C : Prepared25 ρ) (z : Fin C.m) := IncidentFace C.center z
abbrev BoundarySite {ρ : ℝ} (C : Prepared25 ρ) :=
  {i : Fin C.m // i∈unitBoundaryCells C.center}

/-- The same physical opposite edge is present in an actual outside face.
Only site labels, original faces, and their membership are recorded. -/
structure SupportedStar {ρ : ℝ} (C : Prepared25 ρ) (z : Fin C.m) where
  support : StarFace C z → BoundarySite C
  outside : StarFace C z → VoronoiFace C.center
  support_mem : ∀ f,(support f).val∈(outside f).val
  left_mem : ∀ f,other f 0∈(outside f).val
  right_mem : ∀ f,other f 1∈(outside f).val
  support_injective : Function.Injective support

/-- The star face determines the orientation; no per-face real angle lift
is selected.  A topology provider can therefore state one exact signed-turn
identity on these same edges. -/
def starTurn {ρ : ℝ} (C : Prepared25 ρ) (z : Fin C.m) (f : StarFace C z) : ℝ :=
  if 0≤cross (ray₀ f) (ray₁ f) then
    Geometry.Basic.SignedAngle.turn (C.center (other f 0)) (C.center (other f 1))
  else Geometry.Basic.SignedAngle.turn (C.center (other f 1)) (C.center (other f 0))

theorem starTurn_le_view {ρ : ℝ} (C : Prepared25 ρ) (z : Fin C.m)
    (f : StarFace C z) :
    starTurn C z f≤viewShare (C.center (other f 0)) (C.center (other f 1)) := by
  unfold starTurn
  split_ifs
  · have h := le_abs_self (Geometry.Basic.SignedAngle.turn (C.center (other f 0)) (C.center (other f 1)))
    rw [Geometry.Basic.SignedAngle.abs_turn] at h
    exact h
  · have h := le_abs_self (Geometry.Basic.SignedAngle.turn (C.center (other f 1)) (C.center (other f 0)))
    rw [Geometry.Basic.SignedAngle.abs_turn,Geometry.Basic.VectorAngle.angle_symm] at h
    exact h

namespace SupportedStar

variable {ρ : ℝ} {C : Prepared25 ρ} {z : Fin C.m} (S : SupportedStar C z)

def arc (f : StarFace C z) : ℝ := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerArc C.boundary) (S.support f)
def chord (_ : SupportedStar C z) (f : StarFace C z) : ℝ := oppositeLength f/Residual.Capacity.upper
def phase (_ : SupportedStar C z) (f : StarFace C z) : ℝ :=
  Real.arcsin (oppositeLength f/(2*Residual.Capacity.upper))/Real.pi

theorem arc_physical (f : StarFace C z) : S.arc f∈physicalDomain Residual.Capacity.upper :=
  (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerArc_physical C.boundary) C.normalizedCover (radius_lt_half C) (cover_upper C) _

theorem chord_mem (f : StarFace C z) : S.chord f∈Set.Icc (0 : ℝ) 2 :=
  Geometry.UnitDiskVoronoi.VoronoiStarBudget.normalized_length_mem C.normalizedCover Residual.Capacity.upper_pos
    (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le f

theorem phase_mem (f : StarFace C z) : S.phase f∈Set.Icc (0 : ℝ) (1/2) :=
  Geometry.UnitDiskVoronoi.VoronoiStarBudget.phase_mem C.normalizedCover Residual.Capacity.upper_pos
    (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le f

theorem phase_sum : (∑ f : StarFace C z,S.phase f)≤2 :=
  Geometry.UnitDiskVoronoi.VoronoiStarBudget.phase_budget C.normalizedCover Residual.Capacity.upper_pos
    (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le z

theorem arc_sum :
    1-((C.boundary.count : ℝ)-(Fintype.card (StarFace C z) : ℝ))*(Residual.CapacityWheel.arcCap : ℝ)≤
      ∑ f : StarFace C z,S.arc f := by
  classical
  let e := Fintype.equivFin (StarFace C z)
  have h := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.support_arc_lower C.boundary (fun i => S.support (e.symm i))
    (S.support_injective.comp e.symm.injective) (A := (Residual.CapacityWheel.arcCap : ℝ)))
    (fun i => by
      have hh := (C.gap_lt_cap i).le
      simpa only [DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare,Residual.CapacityWheel.arcCap,
        DiskCovering.N25.Lower.Classification.AngularCaps.candidate_cap_binding] using hh)
  change 1-((C.boundary.count : ℝ)-(Fintype.card (StarFace C z) : ℝ))*(Residual.CapacityWheel.arcCap : ℝ)≤
    ∑ i,S.arc (e.symm i) at h
  rwa [Equiv.sum_comp e.symm S.arc] at h

theorem view_capacity (f : StarFace C z) (kind : PricedKind) :
    viewShare (C.center (other f 0)) (C.center (other f 1))≤
      lengthCapacity kind (radialT Residual.Capacity.upper (S.arc f)) (S.chord f) := by
  let i := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex C.boundary) (S.support f)
  have hi : C.boundary.owner i∈(S.outside f).val := by
    rw [show C.boundary.owner i=(S.support f).val from (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex C.boundary) _]
    exact S.support_mem f
  exact boundary_face_capacity C.boundary C.normalizedCover (radius_lt_half C)
    (cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq i (S.outside f) hi
    (other f 0) (other f 1) (S.left_mem f) (S.right_mem f) kind

theorem angular_view_capacity (f : StarFace C z) (kind : PricedKind) :
    viewShare (C.center (other f 0)) (C.center (other f 1))≤
      chordCapacity kind Residual.Capacity.upper (S.arc f) (S.phase f) := by
  have h := S.view_capacity f kind
  rw [lengthCapacity_eq_chord kind _ (S.chord_mem f)] at h
  have harg : S.chord f/2=oppositeLength f/(2*Residual.Capacity.upper) := by
    unfold chord
    ring
  rw [harg] at h
  exact h

theorem signed_capacity (f : StarFace C z) (kind : PricedKind) :
    starTurn C z f≤chordCapacity kind Residual.Capacity.upper (S.arc f) (S.phase f) :=
  (starTurn_le_view C z f).trans (S.angular_view_capacity f kind)

theorem coverage_of_turn (hturn : (∑ f : StarFace C z,starTurn C z f)=1) :
    1≤∑ f : StarFace C z,E Residual.Capacity.upper (S.arc f) (S.phase f) := by
  have h := Finset.sum_le_sum (fun f (_ : f∈(Finset.univ : Finset (StarFace C z))) =>
    S.signed_capacity f .E)
  rw [hturn] at h
  exact h

include S in
/-- Seven supported faces with one full turn are impossible for every
prepared 25-cover, using its actual boundary count of at most seventeen. -/
theorem exclude_seven
    (hk : Fintype.card (StarFace C z)=7)
    (hturn : (∑ f : StarFace C z,starTurn C z f)=1) : False := by
  classical
  let e : StarFace C z ≃ Fin 7 := by
    rw [←hk]
    exact Fintype.equivFin (StarFace C z)
  apply Residual.CapacityWheel.exclude_b17 (fun i => S.arc (e.symm i)) (fun i => S.phase (e.symm i))
    (fun i => S.arc_physical (e.symm i)) (fun i => S.phase_mem (e.symm i))
  · rw [Equiv.sum_comp e.symm S.arc]
    have h := S.arc_sum
    rw [hk] at h
    norm_num only [Nat.cast_ofNat] at h
    have hb : (C.boundary.count : ℝ) ≤ 17 := by exact_mod_cast C.boundary_upper
    have hA : (0 : ℝ) ≤ Residual.CapacityWheel.arcCap := by
      have hAq : (0 : ℚ) < Residual.CapacityWheel.arcCap := (DiskCovering.N25.Lower.Classification.AngularCaps.finite_facts 0).1
      exact_mod_cast hAq.le
    have hmul := mul_le_mul_of_nonneg_right
      (show (C.boundary.count : ℝ)-7 ≤ 10 by linarith) hA
    linarith
  · rw [Equiv.sum_comp e.symm S.phase]
    exact S.phase_sum
  · rw [Equiv.sum_comp e.symm (fun f => E Residual.Capacity.upper (S.arc f) (S.phase f))]
    exact S.coverage_of_turn hturn

include S in
theorem exclude_b17 (_hB : C.boundary.count=17)
    (hk : Fintype.card (StarFace C z)=7)
    (hturn : (∑ f : StarFace C z,starTurn C z f)=1) : False :=
  S.exclude_seven hk hturn

include S in
theorem exclude_b14 (hB : C.boundary.count=14)
    (hk : Fintype.card (StarFace C z)=10)
    (hturn : (∑ f : StarFace C z,starTurn C z f)=1) : False := by
  classical
  let e : StarFace C z ≃ Fin 10 := by
    rw [←hk]
    exact Fintype.equivFin (StarFace C z)
  apply Residual.CapacityWheel.exclude_b14 (fun i => S.arc (e.symm i)) (fun i => S.phase (e.symm i))
    (fun i => S.arc_physical (e.symm i)) (fun i => S.phase_mem (e.symm i))
  · rw [Equiv.sum_comp e.symm S.arc]
    have h := S.arc_sum
    rw [hB,hk] at h
    norm_num only [Nat.cast_ofNat] at h
    convert h using 1
  · rw [Equiv.sum_comp e.symm S.phase]
    exact S.phase_sum
  · rw [Equiv.sum_comp e.symm (fun f => E Residual.Capacity.upper (S.arc f) (S.phase f))]
    exact S.coverage_of_turn hturn

end SupportedStar


end
end DiskCovering.N25.Lower.Classification.CapacityGeometry
