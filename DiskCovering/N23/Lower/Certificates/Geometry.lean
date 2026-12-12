module

public import DiskCovering.N23.Lower.Certificates.Source
public import DiskCovering.Geometry.Radial.BoundaryPhase
public import DiskCovering.Geometry.Rod.RodAngleCertificate

@[expose] public section

/-! One physical point assignment and one lifted, once-around anchor cycle.
Neither the graph source nor any finite check supplies these hypotheses. -/
namespace DiskCovering.N23.Lower.Certificates.AreaCertificate
open Root (gapCap)
open DiskCovering.Geometry.Basic (sqNorm)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi

noncomputable section

/-- All phase and rod fields refer to one physical assignment.  The node
period records the original cut; it does not permit a new angle vector
after a combinatorial isomorphism. -/
structure Geometry (s : Source) (r : ℝ) where
  point : ℕ → Point
  lift : ℤ → ℝ
  anchorNode : ℤ → ℕ
  anchor_base : ∀ i : Fin s.boundary, anchorNode (i.val : ℤ) = i.val
  anchor_period : ∀ i : ℤ, anchorNode (i + (s.boundary : ℤ)) = anchorNode i
  period : ∀ i : ℤ, lift (i + (s.boundary : ℤ)) = lift i + 1
  first_period : ∀ i : Fin s.boundary, 0 ≤ lift (i.val : ℤ) ∧ lift (i.val : ℤ) ≤ 1
  anchors : ∀ i : ℤ, point (anchorNode i) = boundaryPoint (lift i)
  gaps : ∀ i : ℤ, 0 ≤ lift (i + 1) - lift i ∧
    lift (i + 1) - lift i ≤ (gapCap : ℝ)
  rods : ∀ e ∈ s.rods, sqDist (point e.1) (point e.2) ≤ r^2

def Geometry.angle {s : Source} {r : ℝ} (G : Geometry s r) (i : Fin s.boundary) : ℝ :=
  2 * Real.pi * G.lift (i.val : ℤ)

def Geometry.gap {s : Source} {r : ℝ} (G : Geometry s r) (i : Fin s.boundary) : ℝ :=
  G.lift ((i.val + 1 : ℕ) : ℤ) - G.lift (i.val : ℤ)

theorem Geometry.gap_mem {s : Source} {r : ℝ} (G : Geometry s r)
    (i : Fin s.boundary) :
    0 ≤ DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap G i ∧ DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap G i ≤ (gapCap : ℝ) := by
  simpa only [DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap, Nat.cast_add, Nat.cast_one] using G.gaps (i.val : ℤ)

theorem Geometry.gap_sum {s : Source} {r : ℝ} (G : Geometry s r) :
    (∑ i, DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap G i) = 1 := by
  have hp : G.lift (s.boundary : ℤ) = G.lift 0 + 1 := by
    simpa only [zero_add] using G.period 0
  exact DiskCovering.Geometry.Radial.BoundaryPhase.sum_gap_of_period (turn := fun i => G.lift (i : ℤ)) hp

theorem Geometry.anchor_binding {s : Source} {r : ℝ} (G : Geometry s r)
    (i : Fin s.boundary) :
    G.point i.val = (Real.cos (DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle G i), Real.sin (DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle G i)) := by
  have h := G.anchors (i.val : ℤ)
  rw [G.anchor_base i] at h
  exact h

theorem Geometry.anchor_unit {s : Source} {r : ℝ} (G : Geometry s r)
    (i : Fin s.boundary) : sqNorm (G.point i.val) = 1 := by
  have h := G.anchors (i.val : ℤ)
  rw [G.anchor_base i] at h
  rw [h]
  exact boundaryPoint_sqNorm _

theorem Geometry.angle_gap {s : Source} {r : ℝ} (G : Geometry s r)
    (i : Fin s.boundary) :
    Real.sin (DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle G (next i) - DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle G i) =
      Real.sin (2 * Real.pi * DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap G i) := by
  have hi := i.isLt
  by_cases h : i.val + 1 < s.boundary
  · have hn : (next i).val = i.val + 1 := Nat.mod_eq_of_lt h
    simp only [DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle, DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap, hn]
    congr 1
    ring
  · have he : i.val + 1 = s.boundary := by omega
    have hn : (next i).val = 0 := by simp only [next, he, Nat.mod_self]
    have hp : G.lift (s.boundary : ℤ) = G.lift 0 + 1 := by
      simpa only [zero_add] using G.period 0
    simp only [DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle, DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap, hn, Nat.cast_zero, he, hp]
    rw [show 2 * Real.pi * (G.lift 0 + 1 - G.lift (i.val : ℤ)) =
      (2 * Real.pi * G.lift 0 - 2 * Real.pi * G.lift (i.val : ℤ)) + 2 * Real.pi by ring]
    rw [Real.sin_add_two_pi]

theorem Geometry.angle_cos_gap {s : Source} {r : ℝ} (G : Geometry s r)
    (i : Fin s.boundary) :
    Real.cos (DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle G (next i) - DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle G i) =
      Real.cos (2 * Real.pi * DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap G i) := by
  have hi := i.isLt
  by_cases h : i.val + 1 < s.boundary
  · have hn : (next i).val = i.val + 1 := Nat.mod_eq_of_lt h
    simp only [DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle, DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap, hn]
    congr 1
    ring
  · have he : i.val + 1 = s.boundary := by omega
    have hn : (next i).val = 0 := by simp only [next, he, Nat.mod_self]
    have hp : G.lift (s.boundary : ℤ) = G.lift 0 + 1 := by
      simpa only [zero_add] using G.period 0
    simp only [DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.angle, DiskCovering.N23.Lower.Certificates.AreaCertificate.Geometry.gap, hn, Nat.cast_zero, he, hp]
    rw [show 2 * Real.pi * (G.lift 0 + 1 - G.lift (i.val : ℤ)) =
      (2 * Real.pi * G.lift 0 - 2 * Real.pi * G.lift (i.val : ℤ)) + 2 * Real.pi by ring]
    rw [Real.cos_add_two_pi]

end
end DiskCovering.N23.Lower.Certificates.AreaCertificate
