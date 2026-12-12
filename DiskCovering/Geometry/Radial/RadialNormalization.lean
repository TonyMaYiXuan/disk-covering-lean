module

public import DiskCovering.Geometry.Radial.RadialCapCore
public import DiskCovering.Geometry.Basic.GeneralPosition
public import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi

@[expose] public section

/-!
normalization of actual finite covers.

The radial cap identity, finite general-position perturbation, and cover
stability give normalized geometry from `covers n centers r`. The construction
preserves the number of centers and works for any strict radius ceiling
R < 1.
-/

namespace DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve covers_stable_under_center_moves exists_finite_general_position_perturbation length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_nonneg sqNorm_scale unitDisk_iff vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.Geometry.Circle (CircularCap)

open scoped Topology

noncomputable section

/-- Actual normalized cover data.  Each field is produced by
`strict_cover_has_radial_general_position`; none assumes a wheel or an arc
partition. -/
structure NormalizedCover {n : ℕ} (centers : Fin n → Point) (r : ℝ) : Prop where
  covering : covers n centers r
  radial_wall : ∀ i, sqNorm (centers i) < 1 - r ^ 2
  distinct : Function.Injective centers
  no_three_collinear : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0
  no_four_cocircular : ∀ i j k l,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l)
  no_boundary_circumcenter : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)

theorem core_covers_iff {n : ℕ} (centers : Fin n → Point) (r : ℝ) :
    DiskCovering.Geometry.Radial.RadialCapCore.Covers centers r ↔ covers n centers r := by
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨hr, ?_⟩
    intro x hx
    exact hc x ((unitDisk_iff x).mp hx)
  · rintro ⟨hr, hc⟩
    refine ⟨hr, ?_⟩
    intro x hx
    exact hc x ((unitDisk_iff x).mpr hx)

theorem core_cell_iff {n : ℕ} (centers : Fin n → Point) (i : Fin n) (x : Point) :
    DiskCovering.Geometry.Radial.RadialCapCore.Cell centers i x ↔ VoronoiCell centers i x := by
  constructor
  · rintro ⟨hx, hnear⟩
    exact ⟨(unitDisk_iff x).mpr hx, hnear⟩
  · rintro ⟨hx, hnear⟩
    exact ⟨(unitDisk_iff x).mp hx, hnear⟩

/-- The elementary radial-wall cap theorem replaces the irredundancy-based
cap theorem for the normalized finite cover. -/
theorem radial_cell_contains_cap {n : ℕ}
    {centers : Fin n → Point} {ρ : ℝ}
    (hc : covers n centers ρ) (hρ : ρ ^ 2 < 1)
    (hwall : ∀ j, sqNorm (centers j) ≤ 1 - ρ ^ 2)
    (i : Fin n) {A C : Point} (hAunit : sqNorm A = 1) (hCunit : sqNorm C = 1)
    (hA : VoronoiCell centers i A) (hC : VoronoiCell centers i C)
    {x : Point} (hx : CircularCap A C x) : VoronoiCell centers i x := by
  apply (core_cell_iff centers i x).mp
  exact DiskCovering.Geometry.Radial.RadialCapCore.radial_cap_cell centers i ρ A C hρ hwall
    hAunit hCunit ((core_cell_iff centers i A).mpr hA)
    ((core_cell_iff centers i C).mpr hC)
    (cell_distance_le hc hA) (cell_distance_le hc hC)
    ((unitDisk_iff x).mp hx.1) hx.2

/-- A distinct center strictly inside the target disk is an interior point
of its own clipped Voronoi cell.  Cover irredundancy is unnecessary. -/
theorem interior_center_fullDimensional {n : ℕ}
    (centers : Fin n → Point) (hinj : Function.Injective centers)
    (hinside : ∀ j, sqNorm (centers j) < 1) (i : Fin n) :
    (interior {p : Point | VoronoiCell centers i p}).Nonempty := by
  classical
  let U : Set Point := {p | sqNorm p < 1} ∩
    ⋂ j : Fin n, {p | j = i ∨ sqDist p (centers i) < sqDist p (centers j)}
  have hnorm : Continuous (fun p : Point => sqNorm p) := by fun_prop [sqNorm]
  have hdist (j : Fin n) : Continuous (fun p : Point => sqDist p (centers j)) := by
    fun_prop [sqDist, vsub, sqNorm]
  have hUopen : IsOpen U := by
    apply IsOpen.inter (isOpen_Iio.preimage hnorm)
    apply isOpen_iInter_of_finite
    intro j
    by_cases hji : j = i
    · simp [hji]
    · simpa [hji] using isOpen_lt (hdist i) (hdist j)
  have hself : centers i ∈ U := by
    refine ⟨hinside i, Set.mem_iInter.mpr ?_⟩
    intro j
    by_cases hji : j = i
    · exact Or.inl hji
    · right
      have hij : centers i ≠ centers j := by
        intro heq
        exact hji (hinj heq).symm
      have hpos := DiskCovering.Geometry.Radial.RadialCapCore.sqDist_pos_of_ne hij
      simpa [sqDist, vsub, sqNorm, DiskCovering.Geometry.Radial.RadialCapCore.sqDist] using hpos
  have hsubset : U ⊆ {p : Point | VoronoiCell centers i p} := by
    intro p hp
    refine ⟨(unitDisk_iff p).mpr hp.1.le, ?_⟩
    intro j
    rcases Set.mem_iInter.mp hp.2 j with hji | hlt
    · simp [hji]
    · exact hlt.le
  have hUnhds : U ∈ 𝓝 (centers i) := hUopen.mem_nhds hself
  have hcellNhds : {p : Point | VoronoiCell centers i p} ∈ 𝓝 (centers i) :=
    Filter.mem_of_superset hUnhds hsubset
  exact ⟨centers i, mem_interior_iff_mem_nhds.mpr hcellNhds⟩

private theorem length_vsmul_of_nonneg (a : ℝ) (p : Point) (ha : 0 ≤ a) :
    length (vsmul a p) = a * length p := by
  unfold length
  rw [sqNorm_scale, Real.sqrt_mul (sq_nonneg a) (sqNorm p),
    Real.sqrt_sq_eq_abs, abs_of_nonneg ha]

/-- Monotonicity of the actual covering predicate in its nonnegative radius. -/
theorem covers_mono_radius {n : ℕ} {centers : Fin n → Point} {r R : ℝ}
    (hc : covers n centers r) (hrR : r ≤ R) : covers n centers R := by
  have hR0 : 0 ≤ R := hc.1.trans hrR
  have hsq : r ^ 2 ≤ R ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hrR)
      (show 0 ≤ R + r by linarith [hc.1])
    nlinarith
  refine ⟨hR0, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hc.2 x hx
  exact ⟨i, hi.trans hsq⟩

/-- Fixed-ceiling normalization of a genuine strict finite cover.

Reflection is performed at the *fixed target* R.  A small common contraction
then creates radial slack inside sqrt(1-R²), after which the existing finite
GP perturbation uses independent radial and covering margins.  Thus the
output retains a strict covering radius σ < R while its center bound is
measured against R itself.  This is the interface required by the wheel
support inequality at the exact candidate radius.

No positive-count, private-point, symmetry, wheel, or arc-partition premise
is needed.  A covering witness at the origin supplies the finite index used
by the reflected-cover minimum. -/
theorem strict_cover_has_fixed_radial_general_position
    {n : ℕ} {centers : Fin n → Point} {r R : ℝ}
    (hc : covers n centers r) (hrR : r < R) (hR : R < 1) :
    ∃ (σ : ℝ) (moved : Fin n → Point),
      r < σ ∧ σ < R ∧ covers n moved σ ∧ NormalizedCover moved R := by
  have hR0 : 0 < R := hc.1.trans_lt hrR
  have hRsq : R ^ 2 < 1 := by
    have hprod : 0 < (1 - R) * (1 + R) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  obtain ⟨r', hrr', hr'R, hreflectCover, hreflectWall⟩ :=
    DiskCovering.Geometry.Radial.RadialCapCore.finite_reflected_cover centers r R
      ((core_covers_iff centers r).mpr hc) hrR hRsq
  let old : Fin n → Point := fun i => DiskCovering.Geometry.Radial.RadialCapCore.radialReflect R (centers i)
  have holdCover : covers n old r' :=
    (core_covers_iff old r').mp hreflectCover
  have holdWall : ∀ i, sqNorm (old i) ≤ 1 - R ^ 2 := hreflectWall
  let L := Real.sqrt (1 - R ^ 2)
  have hLpos : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have hLsq : L ^ 2 = 1 - R ^ 2 := Real.sq_sqrt (by linarith)
  have hLone : L ≤ 1 := by
    have hL0 := hLpos.le
    nlinarith [sq_nonneg R]
  have holdLength : ∀ i, length (old i) ≤ L := by
    intro i
    exact Real.sqrt_le_sqrt (holdWall i)
  let ε := (R - r') / 4
  have hεpos : 0 < ε := by dsimp [ε]; linarith
  have hεsmall : ε < 1/4 := by dsimp [ε]; linarith [holdCover.1]
  let t := 1 - ε
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  let inner : Fin n → Point := fun i => vsmul t (old i)
  have hinnerLength : ∀ i, length (inner i) ≤ t * L := by
    intro i
    change length (vsmul t (old i)) ≤ t * L
    rw [length_vsmul_of_nonneg t (old i) ht0]
    exact mul_le_mul_of_nonneg_left (holdLength i) ht0
  have hinnerUnit : ∀ i, inUnitDisk (inner i) := by
    intro i
    have hlen : length (inner i) ≤ 1 := by
      have hscale : t * L ≤ L := by
        exact mul_le_of_le_one_left hLpos.le ht1.le
      exact (hinnerLength i).trans (hscale.trans hLone)
    apply (unitDisk_iff (inner i)).mpr
    have hnonneg := length_nonneg (inner i)
    nlinarith [length_sq (inner i)]
  have hinnerMove : ∀ i, length (vsub (old i) (inner i)) ≤ ε := by
    intro i
    have hvec : vsub (old i) (inner i) = vsmul ε (old i) := by
      apply Prod.ext <;> dsimp [inner, t, vsub, vsmul] <;> ring
    rw [hvec, length_vsmul_of_nonneg ε (old i) hεpos.le]
    have hle := (holdLength i).trans hLone
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hεpos.le
  let τ := r' + ε
  have hτR : τ < R := by dsimp [τ, ε]; linarith
  have hrτ : r < τ := by dsimp [τ]; linarith
  have hinnerCover : covers n inner τ :=
    covers_stable_under_center_moves holdCover hεpos.le hinnerMove (by exact le_rfl)
  let σ := (τ + R) / 2
  have hτσ : τ < σ := by dsimp [σ]; linarith
  have hσR : σ < R := by dsimp [σ]; linarith
  have hσ0 : 0 ≤ σ := hinnerCover.1.trans hτσ.le
  let δ := min (σ - τ) (ε * L) / 2
  have hεL : 0 < ε * L := mul_pos hεpos hLpos
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (lt_min (sub_pos.mpr hτσ) hεL) (by norm_num)
  have hδcover : δ ≤ (σ - τ) / 2 := by
    dsimp [δ]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδwall : δ ≤ ε * L / 2 := by
    dsimp [δ]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨moved, hmovedUnit, hmove, hinj, hthree, hfour, hboundary⟩ :=
    DiskCovering.Geometry.Basic.exists_finite_general_position_perturbation inner hinnerUnit δ hδ
  have hmovedCover : covers n moved σ :=
    covers_stable_under_center_moves hinnerCover hδ.le
      (fun i => (hmove i).le) (by linarith)
  have hmovedWall : ∀ i, sqNorm (moved i) < 1 - R ^ 2 := by
    intro i
    have htriangle : length (moved i) ≤
        length (inner i) + length (vsub (inner i) (moved i)) := by
      simpa [length, vsub, sqNorm] using
        DiskCovering.Geometry.Basic.length_vsub_triangle (0, 0) (inner i) (moved i)
    have hnewLength : length (moved i) < L := by
      have hinner := hinnerLength i
      dsimp [t] at hinner
      nlinarith [hmove i]
    have hnew0 := length_nonneg (moved i)
    have hprod : 0 < (L - length (moved i)) * (L + length (moved i)) :=
      mul_pos (sub_pos.mpr hnewLength) (by linarith)
    nlinarith [length_sq (moved i)]
  have hmovedTarget : covers n moved R := covers_mono_radius hmovedCover hσR.le
  exact ⟨σ, moved, hrτ.trans hτσ, hσR, hmovedCover,
    ⟨hmovedTarget, hmovedWall, hinj, hthree, hfour, hboundary⟩⟩

/-- The variable-radius version follows from the stronger fixed-ceiling
normalization.  Consumers that work at the exact candidate radius must use
`strict_cover_has_fixed_radial_general_position` above. -/
theorem strict_cover_has_radial_general_position
    {n : ℕ} {centers : Fin n → Point} {r R : ℝ}
    (hc : covers n centers r) (hrR : r < R) (hR : R < 1) :
    ∃ (σ : ℝ) (moved : Fin n → Point),
      r < σ ∧ σ < R ∧ NormalizedCover moved σ := by
  obtain ⟨σ, moved, hrσ, hσR, hcover, hnorm⟩ :=
    strict_cover_has_fixed_radial_general_position hc hrR hR
  have hσsq : σ ^ 2 < R ^ 2 := by
    have hprod : 0 < (R - σ) * (R + σ) :=
      mul_pos (sub_pos.mpr hσR) (by linarith [hcover.1])
    nlinarith
  refine ⟨σ, moved, hrσ, hσR, ⟨hcover, ?_, hnorm.distinct,
    hnorm.no_three_collinear, hnorm.no_four_cocircular,
    hnorm.no_boundary_circumcenter⟩⟩
  intro i
  linarith [hnorm.radial_wall i]

/-- The complete short circular cap between any two contacts with one
normalized Voronoi cell belongs to that cell. -/
theorem NormalizedCover.no_return {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (i : Fin n)
    {A C : Point} (hAunit : sqNorm A = 1) (hCunit : sqNorm C = 1)
    (hA : VoronoiCell centers i A) (hC : VoronoiCell centers i C)
    {x : Point} (hx : CircularCap A C x) : VoronoiCell centers i x := by
  have hr : r ^ 2 < 1 := by
    nlinarith [h.radial_wall i, sqNorm_nonneg (centers i)]
  exact radial_cell_contains_cap h.covering hr (fun j => (h.radial_wall j).le)
    i hAunit hCunit hA hC hx

/-- Every normalized site lies in the genuine topological interior of its
own clipped Voronoi cell.  This discharges full dimensionality without
private witnesses or deletion of original labels. -/
theorem NormalizedCover.cell_interior_nonempty
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (i : Fin n) :
    (interior {p : Point | VoronoiCell centers i p}).Nonempty := by
  exact interior_center_fullDimensional centers h.distinct
    (fun j => by nlinarith [h.radial_wall j, sq_nonneg r]) i

end
end DiskCovering.Geometry.Radial.RadialNormalization
