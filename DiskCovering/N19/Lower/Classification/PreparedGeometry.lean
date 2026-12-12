module

public import DiskCovering.N19.Lower.Energy.Scalar.BasicBounds
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
public import DiskCovering.Geometry.Circle.UnitCircleCover
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients

@[expose] public section

/-!
Actual geometric preparation for N19, including fewer sites and duplicates.
Projection, radial normalization, perturbation and irredundant restriction
are inherited from the common constructive theorem.  The actual boundary
and interior sets satisfy B ≥ 12, I ≥ 5 and B ≤ 14 at the same N19 radius.

All faces below are the actual clipped Voronoi faces of those same centers.
Their shared witness is their true circumcenter and lies strictly inside
the target disk.  The finite F₂ filling theorem retains original face labels;
it is deliberately not confused with the oriented integer filling required
by `FilledCircle.inner_chain`.
-/

namespace DiskCovering.N19.Lower.Classification.PreparedGeometry
open Root (radius radius_pos radius_sq)
open Geometry.Basic (PreparedCover PreparedRadialCover length length_le_of_sq_le prepare_strict_radial_cover sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N19.Lower.Classification.Model Geometry.UnitDiskVoronoi
open DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

theorem radius_lt_two_sevenths : radius < 2 / 7 := by
  nlinarith [radius_sq, radius_pos]

theorem radius_lt_one_third : radius < 1 / 3 := by
  nlinarith [radius_sq, radius_pos]

/-- A radius below 2/3 cannot cover the unit circle with four disks.
The sites are arbitrary, with no topology or genericity assumption. -/
theorem five_le_of_cover_lt_two_thirds {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < 2 / 3) : 5 ≤ n := by
  have hsqrt0 := Real.sqrt_nonneg (2 : ℝ)
  have hsqrt2 : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsin : r < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    nlinarith
  have harcsin : Real.arcsin r < Real.pi / 4 :=
    (Real.arcsin_lt_iff_lt_sin
      (show r ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith [hc.1], by linarith⟩)
      (show Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).mpr hsin
  have hsmall : Real.arcsin r / Real.pi < 1 / 4 :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  have hnonneg : 0 ≤ Real.arcsin r / Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hc.1
  have hcap := Geometry.Circle.UnitCircleCover.one_le_sum_arcsin c (fun _ => r)
    (fun _ => hc.1) (fun _ => by linarith)
    (fun q hq => hc.2 q ((unitDisk_iff q).mpr hq.le))
  have hcap' : 1 ≤ (n : ℝ) * (Real.arcsin r / Real.pi) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using hcap
  by_contra hnot
  have hn : n ≤ 4 := by omega
  have hnR : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right hnR hnonneg]

/-- The actual interior disks cover a closed central disk with a strict
margin.  Taking its radius as 1-2R avoids any closure argument. -/
theorem interior_count_lower {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (hc : covers n c ρ) (hρ : ρ < radius) :
    5 ≤ (interiorSites c).card := by
  have hR := radius_lt_two_sevenths
  have hL : 0 < 1 - 2 * radius := by linarith [radius_pos]
  have hcentral := central_cover (L := 1 - 2 * radius) hc hL
    (by linarith [radius_pos]) (by linarith)
  apply five_le_of_cover_lt_two_thirds hcentral
  apply (div_lt_iff₀ hL).mpr
  linarith

theorem central_disk_covered_by_interior {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (hc : covers n c ρ) (hρ : ρ < radius)
    {p : Point} (hp : sqDist p (0, 0) ≤ radius ^ 2) :
    ∃ i : Fin n, i ∈ interiorSites c ∧ sqDist p (c i) ≤ ρ ^ 2 := by
  have hpNorm : sqNorm p ≤ radius ^ 2 := by
    simpa only [sqDist, sqNorm, sub_zero] using hp
  have hpLen : length p ≤ radius := length_le_of_sq_le radius_pos.le hpNorm
  obtain ⟨i, hi, hd⟩ := central_point_has_interior_owner hc
    DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le
    (show radius + 2 * ρ < 1 by linarith [radius_lt_one_third]) hpLen
  exact ⟨i, mem_interiorSites.mpr hi, hd⟩

theorem boundary_cycle_count_eq {n : ℕ} {c : Fin n → Point}
    (P : BoundaryCycle c) : P.count = (unitBoundaryCells c).card := by
  classical
  have himage : Finset.univ.image P.owner = unitBoundaryCells c := by
    ext i
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using
      (P.owner_range i).symm
  have hcard := congrArg Finset.card himage
  simpa only [Finset.card_image_of_injective _ P.owner_injective,
    Finset.card_univ, Fintype.card_fin] using hcard

theorem boundary_cycle_arc_lt {n : ℕ} {ρ : ℝ}
    (C : PreparedRadialCover n ρ) (hρ : ρ < radius)
    (P : BoundaryCycle C.center) (i : Fin P.count) : (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare P) i < A := by
  have hhalf : ρ < 1 / 2 := by linarith [radius_lt_one_third]
  have hphysical := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical P) C.normalizedCover hhalf C.cover i
  have ha := Real.arcsin_lt_arcsin (by linarith [C.cover.1] : -1 ≤ ρ)
    hρ DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le
  exact hphysical.2.trans_lt (div_lt_div_of_pos_right ha Real.pi_pos)

theorem boundary_count_lower {n : ℕ} {ρ : ℝ}
    (C : PreparedRadialCover n ρ) (hρ : ρ < radius) :
    12 ≤ (unitBoundaryCells C.center).card := by
  classical
  let P := C.boundaryCycle (by linarith [radius_lt_one_third])
  have hsum : (∑ i : Fin P.count, (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare P) i) < ∑ _i : Fin P.count, A := by
    apply Finset.sum_lt_sum
    · intro i _hi
      exact (boundary_cycle_arc_lt C hρ P i).le
    · exact ⟨⟨0, P.count_pos⟩, Finset.mem_univ _, boundary_cycle_arc_lt C hρ P _⟩
  have hcapacity : 1 < (P.count : ℝ) * A := by
    simpa only [(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum P), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hsum
  have hcount : 12 ≤ P.count := by
    by_contra hnot
    have hle : P.count ≤ 11 := by omega
    have hleR : (P.count : ℝ) ≤ 11 := by exact_mod_cast hle
    have hprod := mul_le_mul_of_nonneg_right hleR DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_pos.le
    nlinarith [DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt]
  rwa [boundary_cycle_count_eq P] at hcount

theorem boundary_count_upper {ρ : ℝ} (C : PreparedRadialCover 19 ρ)
    (hρ : ρ < radius) : (unitBoundaryCells C.center).card ≤ 14 := by
  have hI := interior_count_lower C.cover hρ
  have htotal := boundary_card_add_interior_card C.center
  have hsites := C.within_budget
  omega

theorem centers_strictly_inside {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    (_hρ : 0 < ρ) (i : Fin C.m) : sqDist (C.center i) (0, 0) < 1 := by
  have hw := C.radial_wall i
  simpa only [sqDist, sqNorm, sub_zero] using
    (show sqNorm (C.center i) < 1 by nlinarith [sq_nonneg ρ])

/-- The initial geometric output is constructed from every strict cover,
including duplicate sites and strict covers using fewer effective disks.
The budget remains an inequality until the numerical census proves equality. -/
theorem prepare {centers : Fin 19 → Point} {r : ℝ}
    (hc : covers 19 centers r) (hsmall : r < radius) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < radius ∧
      ∃ C : PreparedRadialCover 19 ρ,
        0 < ρ ∧
        (∀ i, sqDist (C.center i) (0, 0) < 1) ∧
        12 ≤ (unitBoundaryCells C.center).card ∧
        (unitBoundaryCells C.center).card ≤ 14 ∧
        5 ≤ (interiorSites C.center).card ∧
        (unitBoundaryCells C.center).card + (interiorSites C.center).card = C.m := by
  obtain ⟨ρ, hrρ, hρ, ⟨C⟩⟩ :=
    prepare_strict_radial_cover hc hsmall DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one
  have hρpos : 0 < ρ := hc.1.trans_lt hrρ
  exact ⟨ρ, hrρ, hρ, C, hρpos, centers_strictly_inside C hρpos,
    boundary_count_lower C hρ, boundary_count_upper C hρ,
    interior_count_lower C.cover hρ, boundary_card_add_interior_card C.center⟩

/-- The ordered representative is obtained from the actual face's sorted
three labels, so its circumcenter and rods belong to precisely that face. -/
def faceTriple {n : ℕ} {ρ : ℝ} (C : PreparedCover n ρ) (f : C.Face) : Face C.m :=
  (f.labels 0, f.labels 1, f.labels 2)

theorem faceTriple_ordered {n : ℕ} {ρ : ℝ} (C : PreparedCover n ρ) (f : C.Face) :
    orderedFace (faceTriple C f) := by
  exact ⟨f.labels.strictMono (by decide), f.labels.strictMono (by decide)⟩

theorem faceWitness_strictly_inside {n : ℕ} {ρ : ℝ}
    (C : PreparedCover n ρ) (f : C.Face) :
    sqDist (C.faceWitness f) (0, 0) < 1 := by
  have hle : sqNorm (C.faceWitness f) ≤ 1 :=
    (unitDisk_iff _).mp (C.faceWitness_in_disk f)
  have hne : sqNorm (C.faceWitness f) ≠ 1 := by
    intro hunit
    apply C.general_position.no_boundary_three
      (f.labels 0) (f.labels 1) (f.labels 2)
      (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide))
    exact ⟨C.faceWitness f, hunit,
      C.faceWitness_equal_distance f (f.labels_mem 0) (f.labels_mem 1),
      C.faceWitness_equal_distance f (f.labels_mem 0) (f.labels_mem 2)⟩
  have hlt : sqNorm (C.faceWitness f) < 1 := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact False.elim (hne heq)
  simpa only [sqDist, sqNorm, sub_zero] using hlt

theorem faceWitness_nearestTriple {n : ℕ} {ρ : ℝ}
    (C : PreparedCover n ρ) (f : C.Face) :
    nearestTripleAt C.center ρ (faceTriple C f) (C.faceWitness f) := by
  refine ⟨faceWitness_strictly_inside C f, ?_, ?_, ?_, ?_⟩
  · exact C.faceWitness_equal_distance f (f.labels_mem 0) (f.labels_mem 1)
  · exact C.faceWitness_equal_distance f (f.labels_mem 0) (f.labels_mem 2)
  · exact C.faceWitness_rods f (f.labels_mem 0)
  · exact (C.faceWitness_nearest f (f.labels_mem 0)).2

/-- Every closed chain in the full actual diagram has a unique actual
F₂ face filling.  This binds the common theorem to the prepared centers;
it does not assert that the support of the filling is exactly the III faces. -/
theorem actual_cycle_filling {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    (cycle : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.center → ZMod 2)
    (hcycle : (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src
      Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle = 0) :
    ∃! coeff : VoronoiFace C.center → ZMod 2,
      (∑ f, coeff f • Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary f) = cycle := by
  exact Geometry.UnitDiskVoronoi.VoronoiCycleFilling.existsUnique_actual_filling C.normalizedCover cycle hcycle

/-- An actual chain supported only on interior sites is filled by actual
III faces.  Boundary-site coefficient propagation supplies the support
conclusion; no separately asserted interior-disk topology is needed. -/
theorem actual_inner_cycle_filling {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    (cycle : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.center → ZMod 2)
    (hcycle : (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src
      Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle = 0)
    (hsupport : ∀ e : Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.center,
      ¬ e.val ⊆ interiorSites C.center → cycle e = 0) :
    ∃ coeff : VoronoiFace C.center → ZMod 2,
      (∑ f, coeff f • Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary f) = cycle ∧
      ∀ f : VoronoiFace C.center, ¬ f.val ⊆ interiorSites C.center → coeff f = 0 := by
  apply Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.exists_patch_filling C.normalizedCover
    (interiorSites C.center) (Finset.Subset.refl _) ?_ cycle hcycle hsupport
  exact Finset.sdiff_subset

end
end DiskCovering.N19.Lower.Classification.PreparedGeometry
