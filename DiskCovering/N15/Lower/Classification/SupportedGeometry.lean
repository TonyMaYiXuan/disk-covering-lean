module

public import DiskCovering.N15.Lower.Classification.OwnerRadialBound
public import DiskCovering.N15.Lower.Classification.DiskDirectionCap
public import DiskCovering.N15.Lower.Classification.CircleCoverBudget

@[expose] public section

/-!
Actual supported segments, their single-owner and merged-owner direction
footprints, and the real circle-cover budget.  An edge is supported by a
genuine three-owner Voronoi face; its two endpoints and its boundary guard
use that face's one common witness.  The global input is coverage of rays
by the actual segments, not an assumed F/G inequality.
-/

namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (blend length length_nonneg length_sq sqNorm)

open Geometry.Wheel.RelativeBoundaryAngle Geometry.Wheel.PolarChordDistance
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators

noncomputable section

def InTurnInterval (lo hi : ℝ) (p : Point) : Prop :=
  0 < length p ∧ ∃ v : ℝ, v ∈ Set.Icc lo hi ∧
    p = polarPoint (length p) (2 * Real.pi * v)

/-- A radial lower bound gives one common lifted interval for every point
of the same real disk.  The bound is an exact turn length. -/
theorem disk_turn_interval_with_lower_bound {c : Point} {R t : ℝ}
    (hR : 0 ≤ R) (hRt : R < t) (htc : t ≤ length c) :
    ∃ lo hi : ℝ,
      hi - lo = Real.arcsin (R / t) / Real.pi ∧
      0 ≤ hi - lo ∧ hi - lo ≤ 1 ∧
      ∀ p : Point, sqDist p c ≤ R ^ 2 → InTurnInterval lo hi p := by
  have ht0 : 0 < t := lt_of_le_of_lt hR hRt
  have hc0 : 0 < length c := ht0.trans_le htc
  have hRc : R < length c := hRt.trans_le htc
  obtain ⟨θ, hθ, hc⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase hc0
  let H := Real.arcsin (R / t)
  let lo := (θ - H) / (2 * Real.pi)
  let hi := (θ + H) / (2 * Real.pi)
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have htwoπ : 0 < 2 * Real.pi := by positivity
  have hwidth : hi - lo = H / Real.pi := by
    dsimp [hi, lo]
    field_simp [hπ]
    ring
  have hH0 : 0 ≤ H := by
    have hquot : 0 ≤ R / t := div_nonneg hR ht0.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hquot
  have hHhi : H ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  refine ⟨lo, hi, hwidth, ?_, ?_, ?_⟩
  · rw [hwidth]
    exact div_nonneg hH0 Real.pi_pos.le
  · rw [hwidth]
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_pos]
  · intro p hp
    obtain ⟨hp0, hrepr, hcap⟩ := disk_angleLift_cap hc hR hRc hp
    have hratio : R / length c ≤ R / t := by
      apply (div_le_div_iff₀ hc0 ht0).mpr
      exact mul_le_mul_of_nonneg_left htc hR
    have hbound : |angleLift p θ - θ| ≤ H :=
      hcap.trans (Real.arcsin_le_arcsin hratio)
    have hb := abs_le.mp hbound
    let v := angleLift p θ / (2 * Real.pi)
    refine ⟨hp0, v, ?_, ?_⟩
    · constructor
      · exact (div_le_div_iff_of_pos_right htwoπ).mpr (by linarith [hb.1])
      · exact (div_le_div_iff_of_pos_right htwoπ).mpr (by linarith [hb.2])
    · have he : 2 * Real.pi * v = angleLift p θ := by
        dsimp [v]
        field_simp [hπ]
      rw [he]
      exact hrepr

/-- Only real face incidences are stored.  Neither a capacity inequality
nor a winding or direction-cover conclusion is a field of this record. -/
structure SupportedEdges {ρ : ℝ} (D : ActualBoundaryData ρ) (k : ℕ) where
  source : Fin k → Fin D.prepared.m
  target : Fin k → Fin D.prepared.m
  guard : Fin k → Fin D.boundaryCount
  face : Fin k → D.prepared.toPreparedCover.Face
  source_mem : ∀ e, source e ∈ (face e).val
  target_mem : ∀ e, target e ∈ (face e).val
  guard_mem : ∀ e, D.cycle.owner (guard e) ∈ (face e).val

namespace SupportedEdges
open Geometry.Basic (blend length length_nonneg length_sq sqNorm)

variable {ρ : ℝ} {D : ActualBoundaryData ρ} {k : ℕ} (E : SupportedEdges D k)

def point (e : Fin k) (s : ℝ) : Point :=
  blend s (D.prepared.center (E.source e)) (D.prepared.center (E.target e))

theorem point_within_witness (e : Fin k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    sqDist (E.point e s) (D.prepared.toPreparedCover.faceWitness (E.face e)) ≤ ρ ^ 2 := by
  let x := D.prepared.center (E.source e)
  let y := D.prepared.center (E.target e)
  let w := D.prepared.toPreparedCover.faceWitness (E.face e)
  have hs : sqDist x w ≤ ρ ^ 2 := by
    have h := D.actual_face_rods (E.face e) (E.source_mem e)
    have he : sqDist x w = sqDist w x := by unfold sqDist; ring
    rw [he]
    exact h
  have ht : sqDist y w ≤ ρ ^ 2 := by
    have h := D.actual_face_rods (E.face e) (E.target_mem e)
    have he : sqDist y w = sqDist w y := by unfold sqDist; ring
    rw [he]
    exact h
  have hid : sqDist (E.point e s) w =
      s * sqDist x w + (1 - s) * sqDist y w - s * (1 - s) * sqDist x y := by
    dsimp [point, x, y, sqDist, blend]
    ring
  have hfirst := mul_le_mul_of_nonneg_left hs hs0
  have hsecond := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hs1)
  have hnonneg : 0 ≤ s * (1 - s) * sqDist x y :=
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1))
      (by unfold sqDist; positivity)
  nlinarith

theorem point_within_guard (e : Fin k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    sqDist (E.point e s) (D.prepared.center (D.cycle.owner (E.guard e))) ≤ 4 * ρ ^ 2 := by
  have hp := E.point_within_witness e hs0 hs1
  have hguard : sqDist (D.prepared.center (D.cycle.owner (E.guard e)))
      (D.prepared.toPreparedCover.faceWitness (E.face e)) ≤ ρ ^ 2 := by
    have h := D.actual_face_rods (E.face e) (E.guard_mem e)
    have he : sqDist (D.prepared.center (D.cycle.owner (E.guard e)))
        (D.prepared.toPreparedCover.faceWitness (E.face e)) =
        sqDist (D.prepared.toPreparedCover.faceWitness (E.face e))
          (D.prepared.center (D.cycle.owner (E.guard e))) := by unfold sqDist; ring
    rw [he]
    exact h
  exact Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hp hguard

theorem single_turn_interval (hρ : ρ < radiusMajorant) (e : Fin k) :
    ∃ lo hi : ℝ,
      hi - lo = singleCapacity (D.responsibility (E.guard e)) ∧
      0 ≤ hi - lo ∧ hi - lo ≤ 1 ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → InTurnInterval lo hi (E.point e s) := by
  have ha := D.responsibility_physical hρ (E.guard e)
  have ht := two_radiusMajorant_lt_supportingRadius ha
  have hradial := D.supported_witness_radial hρ (E.face e) (E.guard e) (E.guard_mem e)
  obtain ⟨lo, hi, hwidth, hnonneg, hcap, hpoints⟩ :=
    disk_turn_interval_with_lower_bound
      (c := D.prepared.toPreparedCover.faceWitness (E.face e))
      radiusMajorant_pos.le (by linarith : radiusMajorant <
        supportingRadius (D.responsibility (E.guard e)) - radiusMajorant) hradial.le
  refine ⟨lo, hi, hwidth, hnonneg, hcap, ?_⟩
  intro s hs0 hs1
  apply hpoints
  have hp := E.point_within_witness e hs0 hs1
  have hn := D.prepared.cover.1
  nlinarith [radiusMajorant_pos]

/-- A repeated guard uses one disk centered at the same physical owner.
All its supported segments, contiguous or otherwise, share this one arc. -/
theorem merged_turn_interval (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount) :
    ∃ lo hi : ℝ,
      hi - lo = mergedCapacity (D.responsibility b) ∧
      0 ≤ hi - lo ∧ hi - lo ≤ 1 ∧
      ∀ e : Fin k, E.guard e = b →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → InTurnInterval lo hi (E.point e s) := by
  have ha := D.responsibility_physical hρ b
  obtain ⟨lo, hi, hwidth, hnonneg, hcap, hpoints⟩ :=
    disk_turn_interval_with_lower_bound
      (c := D.prepared.center (D.cycle.owner b))
      (mul_nonneg (by norm_num) radiusMajorant_pos.le)
      (two_radiusMajorant_lt_supportingRadius ha) (D.owner_radial_lower hρ b)
  refine ⟨lo, hi, hwidth, hnonneg, hcap, ?_⟩
  intro e he s hs0 hs1
  apply hpoints
  have hp := E.point_within_guard e hs0 hs1
  rw [he] at hp
  have hn := D.prepared.cover.1
  nlinarith [radiusMajorant_pos]

theorem point_nonzero (hρ : ρ < radiusMajorant) (e : Fin k)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < length (E.point e s) := by
  obtain ⟨lo, hi, hw, h0, h1, hpoints⟩ := E.single_turn_interval hρ e
  exact (hpoints s hs0 hs1).1

private theorem unique_edge_of_single_guard {b : Fin D.boundaryCount}
    (hnot : ¬ 2 ≤ guardMultiplicity E.guard b)
    {e f : Fin k} (he : E.guard e = b) (hf : E.guard f = b) : e = f := by
  classical
  by_contra hne
  have hsub : ({e, f} : Finset (Fin k)) ⊆
      Finset.univ.filter (fun j => E.guard j = b) := by
    intro j hj
    have hj' : j = e ∨ j = f := by simpa using hj
    rcases hj' with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  have hcount := Finset.card_le_card hsub
  have hpair : ({e, f} : Finset (Fin k)).card = 2 := by simp [hne]
  rw [hpair] at hcount
  exact hnot hcount

theorem owner_turn_interval (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount)
    (hb : b ∈ guardOwners E.guard) :
    ∃ lo hi : ℝ,
      hi - lo = guardCapacity E.guard D.responsibility b ∧
      0 ≤ hi - lo ∧ hi - lo ≤ 1 ∧
      ∀ e : Fin k, E.guard e = b →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → InTurnInterval lo hi (E.point e s) := by
  by_cases hrepeat : 2 ≤ guardMultiplicity E.guard b
  · simpa only [guardCapacity, ite_eq_left hrepeat] using E.merged_turn_interval hρ b
  · obtain ⟨e, heuniv, he⟩ := Finset.mem_image.mp hb
    obtain ⟨lo, hi, hw, h0, h1, hp⟩ := E.single_turn_interval hρ e
    refine ⟨lo, hi, ?_, h0, h1, ?_⟩
    · simpa only [guardCapacity, ite_eq_right hrepeat, he] using hw
    · intro f hf s hs0 hs1
      have hfe := E.unique_edge_of_single_guard hrepeat hf he
      subst f
      exact hp s hs0 hs1

/-- This is an explicit statement about rays through the real segments.
It carries no angular budget and no classifier conclusion. -/
def CoversDirections : Prop :=
  ∀ θ : ℝ, ∃ e : Fin k, ∃ s R : ℝ,
    0 ≤ s ∧ s ≤ 1 ∧ 0 < R ∧ E.point e s = polarPoint R θ

private theorem turn_equality_of_positive_polar {p : Point} {R u v : ℝ}
    (hR : 0 < R)
    (hu : p = polarPoint R (2 * Real.pi * u))
    (hv : p = polarPoint (length p) (2 * Real.pi * v)) :
    boundaryPoint v = boundaryPoint u := by
  have hs := congrArg sqNorm hu
  rw [sqNorm_polarPoint, ← length_sq p] at hs
  have hlen : length p = R := by nlinarith [length_nonneg p]
  have he := hv.symm.trans hu
  rw [hlen] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change R * Real.cos (2 * Real.pi * v) = R * Real.cos (2 * Real.pi * u) at hx
  change R * Real.sin (2 * Real.pi * v) = R * Real.sin (2 * Real.pi * u) at hy
  apply Prod.ext
  · change Real.cos (2 * Real.pi * v) = Real.cos (2 * Real.pi * u)
    have hprod : R * (Real.cos (2 * Real.pi * v) - Real.cos (2 * Real.pi * u)) = 0 := by
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hR.ne')
  · change Real.sin (2 * Real.pi * v) = Real.sin (2 * Real.pi * u)
    have hprod : R * (Real.sin (2 * Real.pi * v) - Real.sin (2 * Real.pi * u)) = 0 := by
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hR.ne')

/-- The F/G inequality follows from actual radial coverage and actual
same-face rods.  Repeated owners are merged before the covering budget. -/
theorem direction_cover_capacity (hρ : ρ < radiusMajorant)
    (hcover : E.CoversDirections) :
    (1 : ℝ) ≤ ∑ b ∈ guardOwners E.guard, guardCapacity E.guard D.responsibility b := by
  classical
  have hfamily : ∀ b : Fin D.boundaryCount, ∃ lo hi : ℝ,
      b ∈ guardOwners E.guard →
        hi - lo = guardCapacity E.guard D.responsibility b ∧
        0 ≤ hi - lo ∧ hi - lo ≤ 1 ∧
        ∀ e : Fin k, E.guard e = b →
          ∀ s : ℝ, 0 ≤ s → s ≤ 1 → InTurnInterval lo hi (E.point e s) := by
    intro b
    by_cases hb : b ∈ guardOwners E.guard
    · obtain ⟨lo, hi, h⟩ := E.owner_turn_interval hρ b hb
      exact ⟨lo, hi, fun _ => h⟩
    · exact ⟨0, 0, fun h => False.elim (hb h)⟩
  choose lo hi hspec using hfamily
  have hbudget := circle_arc_cover_budget (guardOwners E.guard) lo hi
    (fun b hb => ⟨(hspec b hb).2.1, (hspec b hb).2.2.1⟩)
    (by
      intro t ht
      obtain ⟨e, s, R, hs0, hs1, hR, hpoint⟩ := hcover (2 * Real.pi * t)
      have hb : E.guard e ∈ guardOwners E.guard :=
        Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
      obtain ⟨hp0, v, hv, hrepr⟩ := (hspec (E.guard e) hb).2.2.2 e rfl s hs0 hs1
      exact ⟨E.guard e, hb, v, hv, turn_equality_of_positive_polar hR hpoint hrepr⟩)
  calc
    1 ≤ ∑ b ∈ guardOwners E.guard, (hi b - lo b) := hbudget
    _ = _ := Finset.sum_congr rfl (fun b hb => (hspec b hb).1)

/-- The real supported-direction theorem now reaches the full exact
five/four-core count conclusion without a separately assumed capacity sum. -/
theorem counts_of_direction_cover (hρ : ρ < radiusMajorant)
    (hk3 : 3 ≤ k) (hkI : k ≤ D.innerCount) (hcover : E.CoversDirections) :
    D.prepared.m = 15 ∧ k = D.innerCount ∧ (guardOwners E.guard).card = k ∧
      ((D.boundaryCount = 10 ∧ D.innerCount = 5) ∨
        (D.boundaryCount = 11 ∧ D.innerCount = 4)) :=
  D.counts_of_supported_direction_cover hρ E.guard hk3 hkI
    (E.direction_cover_capacity hρ hcover)

end SupportedEdges

end
end DiskCovering.N15.Lower.Classification
