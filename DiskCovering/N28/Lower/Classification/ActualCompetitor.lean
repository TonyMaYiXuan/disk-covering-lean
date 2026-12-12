module

public import DiskCovering.N28.Lower.Classification.ActualCentral
public import DiskCovering.N28.Lower.Classification.CapTransport
public import DiskCovering.N28.Lower.Minimality.Scalar

@[expose] public section

/-! An actual strict comparison cover and its original boundary cycle.
The two radii use the same centers. Face and owner counts refer to that
one diagram, and private points use the actual covering radius. -/

namespace DiskCovering.N28.Lower.Classification
open Root (upperRadius upperRadiusQ)
open DiskCovering.Proof (NoStrictCover)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization

noncomputable section

structure ActualCompetitor {n : ℕ} (c : Fin n → Point) (r : ℝ) where
  covering : covers n c r
  strict : r < upperRadius
  diagram : RadialDiagram c upperRadius

namespace ActualCompetitor

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}

theorem exists_of_normalized (hc : covers n c r) (hr : r < upperRadius)
    (h : NormalizedCover c upperRadius) : Nonempty (ActualCompetitor c r) := by
  have hhalf : upperRadius < 1/2 := by norm_num [upperRadius, upperRadiusQ]
  obtain ⟨C⟩ := boundaryCycle_exists h hhalf
  exact ⟨⟨hc, hr, ⟨h, hhalf, C⟩⟩⟩

variable (A : ActualCompetitor c r)

include A in
theorem normalized : NormalizedCover c r := by
  have h := A.diagram.normalized
  refine ⟨A.covering, ?_, h.distinct, h.no_three_collinear, h.no_four_cocircular,
    h.no_boundary_circumcenter⟩
  intro i
  have hs := mul_self_lt_mul_self A.covering.1 A.strict
  nlinarith only [hs, h.radial_wall i]

theorem owner_window : 14 ≤ A.diagram.cycle.count ∧ A.diagram.cycle.count + 10 ≤ n :=
  DiskCovering.N28.Lower.Classification.OwnerWindow.owner_window A.diagram.cycle A.diagram.normalized A.covering A.strict

theorem face_count : (voronoiFaces c).card + A.diagram.cycle.count + 2 = 2 * n :=
  Geometry.Radial.BoundaryFaceOrientation.face_count A.diagram.cycle A.diagram.normalized A.diagram.radius_lt_half

theorem fifteen_le_owners (hn : n ≤ 28) : 15 ≤ A.diagram.cycle.count := by
  by_contra! h
  exact DiskCovering.N28.Lower.Classification.B14.exclude hn A.diagram.cycle A.diagram.normalized (by
    have := A.owner_window.1
    omega)

include A in
theorem radius_floor (hn : n ≤ 28) : (437/2000 : ℝ) ≤ r :=
  le_of_not_gt (Minimality.Scalar.critical_floor hn c r A.covering)

/-- Removing a single actual label would give a cover below the same
comparison radius. Excluding that deletion supplies its private point. -/
theorem private_of_predecessor {m : ℕ} {d : Fin (m+1) → Point}
    (B : ActualCompetitor d r) (exclude : NoStrictCover m upperRadius) :
    PrivateWitnesses d r := by
  intro i
  have h : ¬ ∀ x, inUnitDisk x → ∃ j : Fin m, sqDist x (d (i.succAbove j)) ≤ r^2 := by
    intro h
    exact exclude (fun j => d (i.succAbove j)) r ⟨B.covering.1, h⟩ B.strict
  push Not at h
  obtain ⟨x, hx, hd⟩ := h
  have hother (k : Fin (m+1)) (hk : k ≠ i) : r^2 < sqDist x (d k) := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact hd j
  obtain ⟨k, hk⟩ := B.covering.2 x hx
  have he : k = i := by
    by_contra hne
    exact (not_lt_of_ge hk) (hother k hne)
  exact ⟨x, hx, he ▸ hk, hother⟩

theorem central (hn : n ≤ 28) (hp : PrivateWitnesses c r) :
    Nonempty (DiskCovering.N28.Lower.Classification.ActualCentral.Frame c r A.diagram.cycle) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt A.diagram.count_positive⟩
  exact DiskCovering.N28.Lower.Classification.ActualCentral.exists_frame A.diagram.cycle A.normalized A.strict hp (by
    have := A.fifteen_le_owners hn
    omega)

/-- A classification that handles the actual comparison diagram reaches
the original covering predicate, including the possible wall truncation. -/
theorem no_strict_cover {target : ℝ} (ht : target ≤ upperRadius)
    (classify : ∀ (d : Fin n → Point) (s : ℝ), ActualCompetitor d s →
      target ≤ s ∧ ∀ i, length (d i) < 24/25) : NoStrictCover n target := by
  apply DiskCovering.N28.Lower.Classification.CapTransport.noStrictCover_of_classification ht
  intro d s hs hc h
  obtain ⟨B⟩ := exists_of_normalized hc hs h
  exact classify d s B

end ActualCompetitor
end
end DiskCovering.N28.Lower.Classification
