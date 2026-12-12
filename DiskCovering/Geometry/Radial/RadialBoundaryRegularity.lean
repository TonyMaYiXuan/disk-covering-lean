module

public import DiskCovering.Geometry.Radial.RadialBoundaryArc

@[expose] public section

/-!
nondegenerate boundary arcs from actual GP covers.

The new work here eliminates a singleton boundary cell using the existing
common transversality theorem for a two-owner boundary tie.  No list of arcs,
positive-area condition, or combinatorial diagram is an input.  The strict
radius witness may be smaller than the fixed normalization radius.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryDistanceDifference boundaryPoint boundaryPoint_chord_sq boundaryPoint_short_arc_cap boundaryPoint_sqNorm boundary_contact_pair_at_most_two exists_strict_side_of_boundary_tie)
open DiskCovering.Geometry.Basic (sqNorm sqNorm_nonneg unitDisk_iff vadd vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)
open DiskCovering.Geometry.Circle (CircularCap)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryArc
open scoped Topology

noncomputable section

private theorem strict_comparisons_persist {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (u : ℝ)
    (active : Fin n → Prop)
    (hstrict : ∀ k, active k →
      sqDist (boundaryPoint u) (centers i) <
        sqDist (boundaryPoint u) (centers k)) :
    ∀ᶠ v in 𝓝 u, ∀ k, active k →
      sqDist (boundaryPoint v) (centers i) <
        sqDist (boundaryPoint v) (centers k) := by
  classical
  let U : Set ℝ := ⋂ k : Fin n,
    {v | ¬ active k ∨ sqDist (boundaryPoint v) (centers i) <
      sqDist (boundaryPoint v) (centers k)}
  have hdist (k : Fin n) :
      Continuous (fun v => sqDist (boundaryPoint v) (centers k)) := by
    fun_prop [boundaryPoint, sqDist, sqNorm, vsub]
  have hUopen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro k
    by_cases hk : active k
    · simpa [hk] using isOpen_lt (hdist i) (hdist k)
    · simp [hk]
  have hu : u ∈ U := by
    apply Set.mem_iInter.mpr
    intro k
    by_cases hk : active k
    · exact Or.inr (hstrict k hk)
    · exact Or.inl hk
  have hUnear : ∀ᶠ v in 𝓝 u, v ∈ U := hUopen.mem_nhds hu
  filter_upwards [hUnear] with v hv
  intro k hk
  rcases Set.mem_iInter.mp hv k with hnot | hlt
  · exact False.elim (hnot hk)
  · exact hlt

/-- Every point of a boundary-owning cell has another boundary contact.
The conclusion is derived from actual general position and the centers'
radial bound, including the case where the original contact is a tie. -/
theorem boundary_owner_has_other_point
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (i : Fin n) (u : ℝ)
    (hu : VoronoiCell centers i (boundaryPoint u)) :
    ∃ v, boundaryPoint v ≠ boundaryPoint u ∧
      VoronoiCell centers i (boundaryPoint v) := by
  classical
  have hunit : ∀ k, inUnitDisk (centers k) := by
    intro k
    apply (unitDisk_iff (centers k)).mpr
    nlinarith [h.radial_wall k, sq_nonneg r]
  have hunitAt (v : ℝ) : inUnitDisk (boundaryPoint v) := by
    rw [unitDisk_iff, boundaryPoint_sqNorm]
  by_cases htie : ∃ j, j ≠ i ∧
      sqDist (boundaryPoint u) (centers i) =
        sqDist (boundaryPoint u) (centers j)
  · obtain ⟨j, hji, hijDist⟩ := htie
    have hstrict : ∀ k, (k ≠ i ∧ k ≠ j) →
        sqDist (boundaryPoint u) (centers i) <
          sqDist (boundaryPoint u) (centers k) := by
      intro k hk
      by_contra hnot
      have hikDist : sqDist (boundaryPoint u) (centers i) =
          sqDist (boundaryPoint u) (centers k) :=
        le_antisymm (hu.2 k) (le_of_not_gt hnot)
      exact h.no_boundary_circumcenter i j k (Ne.symm hji)
        (Ne.symm hk.2) (Ne.symm hk.1)
        ⟨boundaryPoint u, boundaryPoint_sqNorm u, hijDist, hikDist⟩
    have hnear := strict_comparisons_persist centers i u
      (fun k => k ≠ i ∧ k ≠ j) hstrict
    have htie0 : boundaryDistanceDifference centers i j u = 0 := by
      simp [boundaryDistanceDifference, hijDist]
    obtain ⟨v, _, hvneg, hvother⟩ := exists_strict_side_of_boundary_tie
      centers i j u (Ne.symm hji) h.distinct hunit (1/4) (by norm_num)
      htie0
      (fun v => ∀ k, (k ≠ i ∧ k ≠ j) →
        sqDist (boundaryPoint v) (centers i) <
          sqDist (boundaryPoint v) (centers k)) hnear
    have hv : VoronoiCell centers i (boundaryPoint v) := by
      refine ⟨hunitAt v, ?_⟩
      intro k
      by_cases hki : k = i
      · simp [hki]
      by_cases hkj : k = j
      · subst k
        exact le_of_lt (sub_neg.mp hvneg)
      · exact (hvother k ⟨hki, hkj⟩).le
    refine ⟨v, ?_, hv⟩
    intro hpoint
    have hvalue : boundaryDistanceDifference centers i j v = 0 := by
      simpa only [boundaryDistanceDifference, hpoint] using htie0
    linarith
  · have hstrict : ∀ k, k ≠ i →
        sqDist (boundaryPoint u) (centers i) <
          sqDist (boundaryPoint u) (centers k) := by
      intro k hki
      by_contra hnot
      have heq : sqDist (boundaryPoint u) (centers i) =
          sqDist (boundaryPoint u) (centers k) :=
        le_antisymm (hu.2 k) (le_of_not_gt hnot)
      exact htie ⟨k, hki, heq⟩
    have hnear := strict_comparisons_persist centers i u
      (fun k => k ≠ i) hstrict
    have hright : ∀ᶠ v in nhdsWithin u (Set.Ioi u),
        (∀ k, k ≠ i → sqDist (boundaryPoint v) (centers i) <
          sqDist (boundaryPoint v) (centers k)) ∧ u < v ∧ v < u + 1/2 := by
      have hupper : ∀ᶠ v in 𝓝 u, v < u + 1/2 :=
        Iio_mem_nhds (by linarith)
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin, hupper.filter_mono nhdsWithin_le_nhds]
        with v hv hgt hlt
      exact ⟨hv, hgt, hlt⟩
    have : Filter.NeBot (nhdsWithin u (Set.Ioi u)) := inferInstance
    obtain ⟨v, hv, huv, hvupper⟩ := hright.exists
    have hvCell : VoronoiCell centers i (boundaryPoint v) := by
      refine ⟨hunitAt v, ?_⟩
      intro k
      by_cases hki : k = i
      · simp [hki]
      · exact (hv k hki).le
    refine ⟨v, ?_, hvCell⟩
    intro hpoint
    have hdist : sqDist (boundaryPoint v) (boundaryPoint u) = 0 := by
      rw [hpoint]
      simp [sqDist]
    rw [boundaryPoint_chord_sq] at hdist
    have hsin : Real.sin (Real.pi * (v-u)) = 0 := by
      nlinarith [sq_nonneg (Real.sin (Real.pi * (v-u)))]
    have hlow : -Real.pi < Real.pi * (v-u) := by
      nlinarith [Real.pi_pos, huv]
    have hhigh : Real.pi * (v-u) < Real.pi := by
      nlinarith [Real.pi_pos, hvupper]
    have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt hlow hhigh).mp hsin
    nlinarith [Real.pi_pos, huv]

/-- Each boundary-owning cell of the actual normalized GP cover has one
nondegenerate closed arc.  Every owned point of the unit circle appears in
this same lift, so the statement is stronger than local no-return. -/
theorem single_positive_boundary_arc
    {n : ℕ} {centers : Fin n → Point} {r η : ℝ}
    (h : NormalizedCover centers r) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hr : r < Real.sin (Real.pi * η))
    (i : Fin n) (hi : i ∈ unitBoundaryCells centers) :
    ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
      VoronoiCell centers i (boundaryPoint anchor) ∧ lo < upper ∧
      upper - lo < η ∧ liftedCellTurns centers i anchor η = Set.Icc lo upper ∧
      ∀ p, sqNorm p = 1 → VoronoiCell centers i p →
        ∃ v ∈ Set.Icc lo upper, boundaryPoint v = p := by
  obtain ⟨anchor, lo, upper, hanchor, hcell, hle, hspan, heq, hrep⟩ :=
    single_boundary_arc h hηpos hηQuarter hr i hi
  obtain ⟨v, hvne, hvcell⟩ := boundary_owner_has_other_point h i anchor hcell
  obtain ⟨a, ha, haeq⟩ := hrep (boundaryPoint anchor)
    (boundaryPoint_sqNorm anchor) hcell
  obtain ⟨b, hb, hbeq⟩ := hrep (boundaryPoint v)
    (boundaryPoint_sqNorm v) hvcell
  have hlt : lo < upper := by
    by_contra hnot
    have hequal : lo = upper := le_antisymm hle (le_of_not_gt hnot)
    have haeqlo : a = lo := by linarith [ha.1, ha.2]
    have hbeqlo : b = lo := by linarith [hb.1, hb.2]
    apply hvne
    calc
      boundaryPoint v = boundaryPoint b := hbeq.symm
      _ = boundaryPoint a := by rw [hbeqlo, haeqlo]
      _ = boundaryPoint anchor := haeq
  exact ⟨anchor, lo, upper, hanchor, hcell, hlt, hspan, heq, hrep⟩

/-- The sine of the half-angle of any short boundary ownership arc is
bounded by the radius of an actual cover.  In particular, the input cover
may be the strict witness σ < R returned by fixed-ceiling normalization. -/
theorem boundary_arc_sine_le
    {n : ℕ} {centers : Fin n → Point} {σ : ℝ}
    (hcover : covers n centers σ) (i : Fin n) {u v : ℝ}
    (huv : u ≤ v) (hspan : v-u ≤ 1/2)
    (hu : VoronoiCell centers i (boundaryPoint u))
    (hv : VoronoiCell centers i (boundaryPoint v)) :
    Real.sin (Real.pi * (v-u)) ≤ σ := by
  have hp := cell_distance_le hcover hu
  have hq := cell_distance_le hcover hv
  have hnonneg := sqNorm_nonneg
    (vadd (vsub (boundaryPoint u) (centers i))
      (vsub (boundaryPoint v) (centers i)))
  have hchord : sqDist (boundaryPoint u) (boundaryPoint v) ≤ 4 * σ^2 := by
    unfold sqNorm vadd vsub at hnonneg
    unfold sqDist at hp hq ⊢
    nlinarith
  rw [boundaryPoint_chord_sq,
    show u-v = -(v-u) by ring, mul_neg, Real.sin_neg] at hchord
  have hsinNonneg : 0 ≤ Real.sin (Real.pi * (v-u)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr huv))
      (by nlinarith [Real.pi_pos, hspan])
  nlinarith [hcover.1]

/-- The usual circle parametrization is injective on a real turn interval
of length strictly less than one. -/
theorem boundaryPoint_ne_of_lt_of_lt_one {u v : ℝ}
    (huv : u < v) (hspan : v-u < 1) : boundaryPoint u ≠ boundaryPoint v := by
  intro hpoint
  have hdist : sqDist (boundaryPoint u) (boundaryPoint v) = 0 := by
    rw [hpoint]
    simp [sqDist]
  rw [boundaryPoint_chord_sq] at hdist
  have hsin : Real.sin (Real.pi * (u-v)) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * (u-v)))]
  have hlow : -Real.pi < Real.pi * (u-v) := by
    nlinarith [Real.pi_pos, hspan]
  have hhigh : Real.pi * (u-v) < Real.pi := by
    nlinarith [Real.pi_pos, huv]
  have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt hlow hhigh).mp hsin
  nlinarith [Real.pi_pos, huv]

/-- Equality of circle points at arbitrary real turns gives an integral
period difference.  No canonical [0,1] representatives are assumed. -/
theorem boundaryPoint_eq_implies_int_turn {u v : ℝ}
    (heq : boundaryPoint u = boundaryPoint v) :
    ∃ k : ℤ, u-v = (k : ℝ) := by
  let α := 2*Real.pi*u
  let β := 2*Real.pi*v
  have hcomponents : Real.cos α = Real.cos β ∧ Real.sin α = Real.sin β := by
    change (Real.cos α, Real.sin α) = (Real.cos β, Real.sin β) at heq
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hcosdiff : Real.cos (α-β) = 1 := by
    rw [Real.cos_sub, hcomponents.1, hcomponents.2]
    nlinarith [Real.sin_sq_add_cos_sq β]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (α-β)).mp hcosdiff
  refine ⟨k, ?_⟩
  have hnonzero : 2*Real.pi ≠ 0 := by positivity
  dsimp [α, β] at hk
  calc
    u-v = (2*Real.pi*u - 2*Real.pi*v)/(2*Real.pi) := by
      field_simp [hnonzero]
    _ = ((k : ℝ)*(2*Real.pi))/(2*Real.pi) := by rw [hk]
    _ = (k : ℝ) := by field_simp [hnonzero]

private theorem distinct_cells_cannot_own_short_arc
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i j : Fin n} (hij : i ≠ j)
    {u v : ℝ} (huv : u < v) (hspan : v-u ≤ 1/2)
    (hiu : VoronoiCell centers i (boundaryPoint u))
    (hju : VoronoiCell centers j (boundaryPoint u))
    (hiv : VoronoiCell centers i (boundaryPoint v))
    (hjv : VoronoiCell centers j (boundaryPoint v)) : False := by
  let w := (u+v)/2
  have huw : u < w := by dsimp [w]; linarith
  have hwv : w < v := by dsimp [w]; linarith
  have hcap : CircularCap (boundaryPoint u) (boundaryPoint v) (boundaryPoint w) :=
    boundaryPoint_short_arc_cap huw.le hwv.le hspan
  have hiw := h.no_return i (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm v)
    hiu hiv hcap
  have hjw := h.no_return j (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm v)
    hju hjv hcap
  exact boundary_contact_pair_at_most_two centers (h.distinct.ne hij)
    (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm v) (boundaryPoint_sqNorm w)
    (boundaryPoint_ne_of_lt_of_lt_one huv (by linarith))
    (boundaryPoint_ne_of_lt_of_lt_one huw (by dsimp [w]; linarith))
    (Ne.symm (boundaryPoint_ne_of_lt_of_lt_one hwv (by dsimp [w]; linarith)))
    hiu hju hiv hjv hiw hjw

/-- Any two distinct cells of a normalized cover below radius 1/2 have at
most one common point on the unit circle.  Two contacts would force a shared
short arc by no-return, contradicting the exact two-point bisector bound. -/
theorem boundary_pair_contact_unique
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (hr : r < 1/2)
    {i j : Fin n} (hij : i ≠ j) {p q : Point}
    (hp : sqNorm p = 1) (hq : sqNorm q = 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q) : p = q := by
  classical
  have hi : i ∈ unitBoundaryCells centers := by
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hp, hip⟩
  obtain ⟨anchor, lo, upper, _, _, _, hspan, _, hrep⟩ :=
    single_boundary_arc_of_lt_half h hr i hi
  obtain ⟨u, hu, hup⟩ := hrep p hp hip
  obtain ⟨v, hv, hvq⟩ := hrep q hq hiq
  have hiu : VoronoiCell centers i (boundaryPoint u) := by rw [hup]; exact hip
  have hju : VoronoiCell centers j (boundaryPoint u) := by rw [hup]; exact hjp
  have hiv : VoronoiCell centers i (boundaryPoint v) := by rw [hvq]; exact hiq
  have hjv : VoronoiCell centers j (boundaryPoint v) := by rw [hvq]; exact hjq
  by_cases huv : u < v
  · exact False.elim (distinct_cells_cannot_own_short_arc h hij huv
      (by linarith [hu.1, hv.2]) hiu hju hiv hjv)
  by_cases hvu : v < u
  · exact False.elim (distinct_cells_cannot_own_short_arc h hij hvu
      (by linarith [hv.1, hu.2]) hiv hjv hiu hju)
  have heq : u = v := le_antisymm (le_of_not_gt hvu) (le_of_not_gt huv)
  exact hup.symm.trans ((congrArg boundaryPoint heq).trans hvq)

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
