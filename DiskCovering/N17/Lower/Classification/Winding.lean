module

public import DiskCovering.N17.Lower.Classification.Incidence
public import DiskCovering.Geometry.UnitDiskVoronoi.AngleBoundary
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-! The complete actual III-face boundary has nonzero winding.

For this conclusion the positive face boundary need only agree with the
actual owner cycle up to one global orientation.  Balancedness and exact
edge support prove that fact finitely, so a separate transverse-sign
calculation at every outer switch is unnecessary.  The sign is retained
until the nonzero-winding conclusion, where either sign suffices.
-/

namespace DiskCovering.N17.Lower.Classification.PreparedCover
open Geometry.Basic (length sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi
open Geometry.Basic.AngleIncrement
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem next_eq_finRotate (i : Fin G.boundary.count) :
    G.next i = finRotate G.boundary.count i := by
  apply Fin.ext
  rw [finRotate_val]
  rfl

def startAnchor (i : Fin G.boundary.count) : Point :=
  boundaryPoint (G.boundary.turns i.castSucc)

theorem start_anchor_next (i : Fin G.boundary.count) :
    G.startAnchor (finRotate G.boundary.count i) = G.anchor i := by
  by_cases hi : i.val + 1 < G.boundary.count
  · have he : (finRotate G.boundary.count i).castSucc = i.succ := by
      apply Fin.ext
      rw [Fin.val_castSucc, finRotate_val, Nat.mod_eq_of_lt hi]
      rfl
    simp only [startAnchor, anchor, he]
  · have he : i.val + 1 = G.boundary.count := by have := i.isLt; omega
    have hlast : i.succ = Fin.last G.boundary.count := Fin.ext he
    have hzero : (finRotate G.boundary.count i).castSucc =
        (⟨0, by omega⟩ : Fin (G.boundary.count + 1)) := by
      apply Fin.ext
      rw [Fin.val_castSucc, finRotate_val, he, Nat.mod_self]
    simp only [startAnchor, anchor, hzero, hlast, G.boundary.period,
      boundaryPoint_period_one]

theorem boundary_anchor_winding :
    (∑ i : Fin G.boundary.count,
      signedIncrement (G.startAnchor i)
        (G.startAnchor (finRotate G.boundary.count i))) = 2 * Real.pi := by
  have hstep (i : Fin G.boundary.count) :
      signedIncrement (G.startAnchor i)
        (G.startAnchor (finRotate G.boundary.count i)) = 2 * Real.pi * G.arc i := by
    rw [G.start_anchor_next]
    have hpos : 0 < 2 * Real.pi * G.arc i := by
      exact mul_pos (by positivity) (G.arc_pos i)
    have hsmall : 2 * Real.pi * G.arc i < Real.pi := by
      have hcap := G.arc_lt_cap i
      norm_num [arcTurnCap] at hcap
      nlinarith [Real.pi_pos]
    have hinc := signedIncrement_on_circle_gap
      (u := 2 * Real.pi * G.boundary.turns i.castSucc)
      (gap := 2 * Real.pi * G.arc i) hpos hsmall
    have he : 2 * Real.pi * G.boundary.turns i.castSucc + 2 * Real.pi * G.arc i =
        2 * Real.pi * G.boundary.turns i.succ := by dsimp [arc]; ring
    rw [he] at hinc
    simpa only [startAnchor, anchor, boundaryPoint, circlePoint] using hinc
  simp_rw [hstep]
  rw [← Finset.mul_sum, G.arc_sum, mul_one]

theorem boundary_owner_winding :
    (∑ i : Fin G.boundary.count,
      signedIncrement (G.centers (G.boundary.owner i))
        (G.centers (G.boundary.owner (finRotate G.boundary.count i)))) = 2 * Real.pi := by
  have hunit (i : Fin G.boundary.count) : sqNorm (G.startAnchor i) = 1 :=
    boundaryPoint_sqNorm _
  have hleft (i : Fin G.boundary.count) :
      length (vsub (G.startAnchor i) (G.centers (G.boundary.owner i))) ≤ ρ :=
    G.cell_rod (G.boundary.arc_endpoints i).1
  have hright (i : Fin G.boundary.count) :
      length (vsub (G.startAnchor (finRotate G.boundary.count i))
        (G.centers (G.boundary.owner i))) ≤ ρ := by
    rw [G.start_anchor_next]
    exact (G.anchor_rods i).1
  exact (owner_winding_of_anchor_rods (finRotate G.boundary.count) G.startAnchor
    (fun i => G.centers (G.boundary.owner i)) ρ G.radius_nonneg
    (by linarith [G.radius_lt_half]) hunit hleft hright).trans G.boundary_anchor_winding

def fullBoundary : Finset (Fin 17 × Fin 17) :=
  actualDirectedBoundary (Finset.univ : Finset G.Face)

theorem boundary_angle_sum :
    (∑ e ∈ G.fullBoundary, boundaryAngleWeight G.centers e) = 2 * Real.pi ∨
      (∑ e ∈ G.fullBoundary, boundaryAngleWeight G.centers e) = -(2 * Real.pi) := by
  classical
  let B := G.boundary.count
  let b := G.boundary.owner
  let E := G.fullBoundary
  have hB : 3 ≤ B := by have h := G.boundary_count_ge_eleven; change 11 ≤ B at h; omega
  have hb : Function.Injective b := G.boundary.owner_injective
  have hbal : Balanced E := by
    intro v
    exact actualDirectedBoundary_balanced G.normalized.distinct
      G.normalized.no_three_collinear G.normalized.no_four_cocircular
      G.normalized.no_boundary_circumcenter Finset.univ v
  have hsimple := actualDirectedBoundary_simple G.normalized.no_three_collinear
    (Finset.univ : Finset G.Face)
  have hrev : ∀ u v, (u, v) ∈ E → (v, u) ∉ E := by
    intro u v he
    exact hsimple.2 (u, v) he
  have hsupport : ∀ u v, (u, v) ∈ E → ∃ i : Fin B,
      (u = b i ∧ v = b (finRotate B i)) ∨
        (v = b i ∧ u = b (finRotate B i)) := by
    intro u v he
    have hne := hsimple.1 (u, v) he
    have hunit := (G.directed_boundary_iff_unit hne).mp (Or.inl he)
    obtain ⟨i, hi⟩ := (G.boundaryPair_iff_neighbors hne).mp hunit
    exact ⟨i, by simpa only [G.next_eq_finRotate] using hi⟩
  have hcover : ∀ i : Fin B, (b i, b (finRotate B i)) ∈ E ∨
      (b (finRotate B i), b i) ∈ E := by
    intro i
    have hunit : G.BoundaryPair (G.boundary.owner i) (G.boundary.owner (G.next i)) :=
      ⟨G.anchor i, G.anchor_unit i, G.anchor_left_cell i, G.anchor_right_cell i⟩
    simpa only [G.next_eq_finRotate, E, fullBoundary, b, B] using
      (G.directed_boundary_iff_unit (G.adjacent_owners_ne i)).mpr hunit
  have hw (i : Fin B) : boundaryAngleWeight G.centers (b i, b (finRotate B i)) =
      signedIncrement (G.centers (b i)) (G.centers (b (finRotate B i))) := by
    have hne : b i ≠ b (finRotate B i) := by
      simpa only [G.next_eq_finRotate] using G.adjacent_owners_ne i
    have hfar : ρ ^ 2 < sqNorm (G.anchor i) := by
      rw [G.anchor_unit]
      nlinarith [G.radius_nonneg, G.radius_lt_half]
    have hleft : sqDist (G.centers (b i)) (G.anchor i) ≤ ρ ^ 2 := by
      have h := cell_distance_le G.covering (G.anchor_left_cell i)
      have he : sqDist (G.centers (b i)) (G.anchor i) =
          sqDist (G.anchor i) (G.centers (b i)) := by unfold sqDist; ring
      rwa [he]
    have hright : sqDist (G.centers (b (finRotate B i))) (G.anchor i) ≤ ρ ^ 2 := by
      have h := cell_distance_le G.covering (G.anchor_right_cell i)
      rw [G.next_eq_finRotate] at h
      have he : sqDist (G.centers (b (finRotate B i))) (G.anchor i) =
          sqDist (G.anchor i) (G.centers (b (finRotate B i))) := by unfold sqDist; ring
      rwa [he]
    exact boundaryAngleWeight_eq_signed G.centers _ hne hfar hleft hright
  have hforward : (∑ i : Fin B, boundaryAngleWeight G.centers (b i, b (finRotate B i))) =
      2 * Real.pi := by
    simp_rw [hw]
    exact G.boundary_owner_winding
  have hreverse : (∑ i : Fin B, boundaryAngleWeight G.centers (b (finRotate B i), b i)) =
      -(2 * Real.pi) := by
    calc
      _ = ∑ i : Fin B, -boundaryAngleWeight G.centers (b i, b (finRotate B i)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact boundaryAngleWeight_swap G.centers (b i, b (finRotate B i))
      _ = _ := by rw [Finset.sum_neg_distrib, hforward]
  rcases coherent_cycle_orientation hB b hb E hbal hrev hsupport hcover with hf | hr
  · left
    have hE : E = Finset.univ.image (fun i : Fin B => (b i, b (finRotate B i))) := by
      ext ⟨u, v⟩
      constructor
      · intro he
        obtain ⟨i, hi | hi⟩ := hsupport u v he
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext hi.1.symm hi.2.symm⟩
        · have hback : (b (finRotate B i), b i) ∈ E := by simpa [hi.1, hi.2] using he
          exact (hrev _ _ (hf i) hback).elim
      · rintro he
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
        rw [← hi]
        exact hf i
    have hinj : Function.Injective (fun i : Fin B => (b i, b (finRotate B i))) := by
      intro i j h
      exact hb (congrArg Prod.fst h)
    change (∑ e ∈ E, boundaryAngleWeight G.centers e) = 2 * Real.pi
    rw [hE, Finset.sum_image hinj.injOn]
    exact hforward
  · right
    have hE : E = Finset.univ.image (fun i : Fin B => (b (finRotate B i), b i)) := by
      ext ⟨u, v⟩
      constructor
      · intro he
        obtain ⟨i, hi | hi⟩ := hsupport u v he
        · have hfront : (b i, b (finRotate B i)) ∈ E := by simpa [hi.1, hi.2] using he
          exact (hrev _ _ (hr i) hfront).elim
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext hi.2.symm hi.1.symm⟩
      · rintro he
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
        rw [← hi]
        exact hr i
    have hinj : Function.Injective (fun i : Fin B => (b (finRotate B i), b i)) := by
      intro i j h
      exact hb (congrArg Prod.snd h)
    change (∑ e ∈ E, boundaryAngleWeight G.centers e) = -(2 * Real.pi)
    rw [hE, Finset.sum_image hinj.injOn]
    exact hreverse

def innerBoundary : Finset (Fin 17 × Fin 17) :=
  actualDirectedBoundary (innerVoronoiFaces G.centers)

/-- All cancellations happen as integer oriented edges.  An internal
III–III edge is never required to avoid the origin. -/
theorem inner_boundary_angle_nonzero :
    (∑ e ∈ G.innerBoundary, boundaryAngleWeight G.centers e) ≠ 0 := by
  have hsmall : 3 * ρ < 1 := by
    have h := G.radius_upper.trans structuralUpper_lt_third
    linarith
  have heq := innerVoronoiFaces_boundary_angle_sum G.covering G.normalized.distinct
    G.normalized.no_three_collinear G.normalized.no_four_cocircular
    G.normalized.no_boundary_circumcenter hsmall
  have hw := G.boundary_angle_sum
  change (∑ e ∈ G.fullBoundary, boundaryAngleWeight G.centers e) =
    ∑ e ∈ G.innerBoundary, boundaryAngleWeight G.centers e at heq
  rcases hw with hw | hw <;> rw [heq] at hw <;> rw [hw] <;> nlinarith [Real.pi_pos]

end
end DiskCovering.N17.Lower.Classification.PreparedCover
