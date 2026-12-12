module

public import DiskCovering.N16.Lower.Classification.FaceSides

@[expose] public section

/-! Nondegeneracy of actual common Voronoi cells, including an edge first
encountered at a three-owner vertex. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve cross dot sqNorm unitDisk_iff vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

private def tripleSafeDomain {m : ℕ} (centers : Fin m → Point)
    (i j k : Fin m) : Set Point :=
  {p | sqNorm p < 1 ∧ ∀ l, l = i ∨ l = j ∨ l = k ∨
    sqDist p (centers i) < sqDist p (centers l)}

private theorem tripleSafeDomain_isOpen {m : ℕ}
    (centers : Fin m → Point) (i j k : Fin m) :
    IsOpen (tripleSafeDomain centers i j k) := by
  have hnorm : Continuous (fun p : Point => sqNorm p) := by fun_prop [sqNorm]
  have hdist (l : Fin m) : Continuous (fun p : Point => sqDist p (centers l)) := by
    fun_prop [sqDist]
  have hdisk : IsOpen {p : Point | sqNorm p < 1} := isOpen_lt hnorm continuous_const
  have howner (l : Fin m) : IsOpen {p : Point | l = i ∨ l = j ∨ l = k ∨
      sqDist p (centers i) < sqDist p (centers l)} := by
    by_cases hli : l = i
    · simp [hli]
    · by_cases hlj : l = j
      · simp [hlj]
      · by_cases hlk : l = k
        · simp [hlk]
        · simpa [hli, hlj, hlk] using isOpen_lt (hdist i) (hdist l)
  have heq : tripleSafeDomain centers i j k =
      {p : Point | sqNorm p < 1} ∩
        ⋂ l : Fin m, {p : Point | l = i ∨ l = j ∨ l = k ∨
          sqDist p (centers i) < sqDist p (centers l)} := by
    ext p
    simp [tripleSafeDomain]
  rw [heq]
  exact hdisk.inter (isOpen_iInter_of_finite howner)

/-- A three-owner vertex has a nearby strictly interior point on the same
pair bisector with exactly the two selected owners. -/
theorem triple_tie_has_nearby_two_owner_point {m : ℕ}
    (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {p : Point} (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hkp : VoronoiCell centers k p) :
    ∃ q, q ≠ p ∧ sqNorm q < 1 ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      ∀ l, VoronoiCell centers l q → l = i ∨ l = j := by
  have htriple := triple_voronoi_tie_is_trivalent_interior centers
    hnoThree hnoFour hnoBoundary hij hjk hik hip hjp hkp
  have hpSafe : p ∈ tripleSafeDomain centers i j k := by
    refine ⟨htriple.1, ?_⟩
    intro l
    by_cases hli : l = i
    · exact Or.inl hli
    by_cases hlj : l = j
    · exact Or.inr (Or.inl hlj)
    by_cases hlk : l = k
    · exact Or.inr (Or.inr (Or.inl hlk))
    have hnot : ¬ VoronoiCell centers l p := by
      intro hl
      rcases htriple.2.2 l hl with h | h | h
      · exact hli h
      · exact hlj h
      · exact hlk h
    exact Or.inr (Or.inr (Or.inr (voronoi_strictly_farther_of_not_owner hip hnot)))
  let n := pairNormal (centers i) (centers j)
  let h := dot (vsub (centers k) (centers i)) n
  have hne : h ≠ 0 := by
    have heq : h = SitePerturbationCurve.orientation (centers i) (centers j) (centers k) := by
      dsimp [h, n, dot, vsub, pairNormal, Geometry.UnitDiskVoronoi.pairNormal, SitePerturbationCurve.orientation,
        Geometry.Basic.PerturbationCurve.orientation, cross]
      ring
    rw [heq]
    exact hnoThree i j k hij hjk hik
  let path : ℝ → Point := fun t => vadd (vsmul (-(t*h)) n) p
  have hpath : Continuous path := by
    dsimp [path]
    fun_prop [vadd, vsmul]
  have hopen : IsOpen (path ⁻¹' tripleSafeDomain centers i j k) :=
    (tripleSafeDomain_isOpen centers i j k).preimage hpath
  have hzero : (0 : ℝ) ∈ path ⁻¹' tripleSafeDomain centers i j k := by
    have hpath0 : path 0 = p := by simp [path, vadd, vsmul]
    simpa [hpath0] using hpSafe
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hopen) 0 hzero
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    change dist t 0 < ε
    dsimp [t]
    rw [Real.dist_eq, abs_of_nonneg (by positivity)]
    linarith
  let q := path t
  have hqSafe : q ∈ tripleSafeDomain centers i j k := hball htball
  have hpij : sqDist p (centers i) = sqDist p (centers j) :=
    le_antisymm (hip.2 j) (hjp.2 i)
  have hpik : sqDist p (centers i) = sqDist p (centers k) :=
    le_antisymm (hip.2 k) (hkp.2 i)
  have hqij : sqDist q (centers i) = sqDist q (centers j) := by
    have hid : sqDist q (centers i) - sqDist q (centers j) =
        sqDist p (centers i) - sqDist p (centers j) := by
      dsimp [q, path, h, n, vadd, vsmul, vsub, pairNormal, Geometry.UnitDiskVoronoi.pairNormal, dot, sqDist]
      ring
    linarith
  have hqik : sqDist q (centers i) < sqDist q (centers k) := by
    have hid : sqDist q (centers k) - sqDist q (centers i) =
        sqDist p (centers k) - sqDist p (centers i) + 2*t*h^2 := by
      dsimp [q, path, h, n, vadd, vsmul, vsub, pairNormal, Geometry.UnitDiskVoronoi.pairNormal, dot, sqDist]
      ring
    have hpositive : 0 < 2*t*h^2 := mul_pos (by linarith) (sq_pos_of_ne_zero hne)
    linarith
  have hqDisk : inUnitDisk q := (unitDisk_iff q).mpr hqSafe.1.le
  have hstrict (l : Fin m) (hli : l ≠ i) (hlj : l ≠ j) :
      sqDist q (centers i) < sqDist q (centers l) := by
    by_cases hlk : l = k
    · simpa [hlk] using hqik
    rcases hqSafe.2 l with he | he | he | hlt
    · exact (hli he).elim
    · exact (hlj he).elim
    · exact (hlk he).elim
    · exact hlt
  have hqi : VoronoiCell centers i q := by
    refine ⟨hqDisk, ?_⟩
    intro l
    by_cases hli : l = i
    · simp [hli]
    by_cases hlj : l = j
    · simpa [hlj] using hqij.le
    · exact (hstrict l hli hlj).le
  have hqj : VoronoiCell centers j q := by
    refine ⟨hqDisk, ?_⟩
    intro l
    rw [← hqij]
    exact hqi.2 l
  have hqp : q ≠ p := by
    intro heq
    rw [heq, hpik] at hqik
    exact (lt_irrefl _) hqik
  refine ⟨q, hqp, hqSafe.1, hqi, hqj, ?_⟩
  intro l hl
  by_cases hli : l = i
  · exact Or.inl hli
  by_cases hlj : l = j
  · exact Or.inr hlj
  exact False.elim ((not_lt_of_ge (hl.2 i)) (hstrict l hli hlj))

/-- Every actual adjacent pair has a nontrivial common Voronoi segment.
The shared point may lie on the unit circle, have two owners in the interior,
or be a trivalent vertex. -/
theorem actual_pair_cell_nontrivial {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ p q, p ≠ q ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p ∧
      VoronoiCell centers i q ∧ VoronoiCell centers j q := by
  obtain ⟨p, hip, hjp⟩ := hne
  by_cases hpBoundary : sqNorm p = 1
  · have howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j := by
      intro k hk
      by_cases hki : k = i
      · exact Or.inl hki
      by_cases hkj : k = j
      · exact Or.inr hkj
      exact False.elim (no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter
        centers hnoBoundary hpBoundary hij (Ne.symm hkj) (Ne.symm hki) hip hjp hk)
    obtain ⟨q, hqInside, hqi, hqj, _⟩ :=
      boundary_pair_tie_has_interior_shared_point centers hinj hcenters
        hij hpBoundary hip hjp howners
    have hpq : p ≠ q := by
      intro heq
      rw [← heq, hpBoundary] at hqInside
      exact (lt_irrefl _) hqInside
    exact ⟨p, q, hpq, hip, hjp, hqi, hqj⟩
  · have hpInside : sqNorm p < 1 :=
      lt_of_le_of_ne ((unitDisk_iff p).mp hip.1) hpBoundary
    by_cases hthird : ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k p
    · obtain ⟨k, hki, hkj, hkp⟩ := hthird
      obtain ⟨q, hqp, _, hqi, hqj, _⟩ :=
        triple_tie_has_nearby_two_owner_point centers hnoThree hnoFour hnoBoundary
          hij (Ne.symm hkj) (Ne.symm hki) hip hjp hkp
      exact ⟨p, q, hqp.symm, hip, hjp, hqi, hqj⟩
    · have howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j := by
        intro k hk
        by_cases hki : k = i
        · exact Or.inl hki
        by_cases hkj : k = j
        · exact Or.inr hkj
        exact False.elim (hthird ⟨k, hki, hkj, hk⟩)
      obtain ⟨q, hqp, hqi, hqj⟩ :=
        shared_pair_two_owner_interior_point_extends centers hinj hij hpInside hip hjp howners
      exact ⟨p, q, hqp.symm, hip, hjp, hqi, hqj⟩

end DiskCovering.N16.Lower.Classification
