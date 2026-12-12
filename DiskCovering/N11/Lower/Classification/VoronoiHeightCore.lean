module

public import DiskCovering.N11.Lower.Classification.VoronoiLinearCore
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
Geometric lemmas for generic height extrema on clipped Voronoi cells.  The
file proves uniqueness of a cell minimizer under a concrete finite
generic-direction condition, directly from the cell inequalities.  Maxima
follow by negating the direction; no cell-count or Euler hypothesis appears.
-/

namespace DiskCovering.N11.Lower.Classification.RadialCapCore

open scoped Topology
noncomputable section

def heightLinear (u : Point) : Point →ₗ[ℝ] ℝ where
  toFun := dot u
  map_add' p q := by dsimp [dot]; ring
  map_smul' a p := by dsimp [dot]; ring

/-- One height simultaneously avoids any prescribed finite list of
nonzero directions.  This covers all bisector and switch-tangent bad
directions without a new general-position perturbation. -/
theorem exists_generic_height {m : ℕ} (direction : Fin m → Point)
    (hnonzero : ∀ j, sqNorm (direction j) ≠ 0) :
    ∃ u : Point, 0 < sqNorm u ∧ ∀ j, dot u (direction j) ≠ 0 := by
  classical
  let bad : Finset ℝ := Finset.univ.image
    (fun j : Fin m => -(direction j).1 / (direction j).2)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨(1, t), ?_, ?_⟩
  · dsimp [sqNorm]
    nlinarith [sq_nonneg t]
  · intro j hz
    by_cases hdy : (direction j).2 = 0
    · have hdx : (direction j).1 = 0 := by simpa [dot, hdy] using hz
      exact hnonzero j (by simp [sqNorm, hdx, hdy])
    · have hteq : t = -(direction j).1 / (direction j).2 := by
        apply (eq_div_iff hdy).mpr
        dsimp [dot] at hz
        linarith
      apply ht
      rw [hteq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

theorem cell_convex {n : ℕ} (centers : Fin n → Point) (i : Fin n) :
    Convex ℝ {x : Point | Cell centers i x} := by
  apply convex_iff_add_mem.mpr
  intro p hp q hq a b ha hb hab
  change Cell centers i (a * p.1 + b * q.1, a * p.2 + b * q.2)
  rw [show a = 1 - b by linarith]
  exact cell_blend centers i hp hq hb (by linarith)

theorem cell_height_localMin_global {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (u p : Point)
    (hp : Cell centers i p)
    (hlocal : IsLocalMinOn (dot u) {x | Cell centers i x} p) :
    IsMinOn (dot u) {x | Cell centers i x} p :=
  IsMinOn.of_isLocalMinOn_of_convexOn hp hlocal
    ((heightLinear u).convexOn (cell_convex centers i))

theorem cell_height_localMax_global {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (u p : Point)
    (hp : Cell centers i p)
    (hlocal : IsLocalMaxOn (dot u) {x | Cell centers i x} p) :
    IsMaxOn (dot u) {x | Cell centers i x} p :=
  IsMaxOn.of_isLocalMaxOn_of_concaveOn hp hlocal
    ((heightLinear u).concaveOn (cell_convex centers i))

theorem unitDisk_strict_midpoint {A B : Point}
    (hA : sqNorm A ≤ 1) (hB : sqNorm B ≤ 1) (hAB : A ≠ B) :
    sqNorm (blend (1 / 2) A B) < 1 := by
  have hd : 0 < sqDist A B := sqDist_pos_of_ne hAB
  rw [sqNorm_blend]
  nlinarith

theorem cell_midpoint_tie_endpoints {n : ℕ}
    (centers : Fin n → Point) (i j : Fin n) {A B : Point}
    (hA : Cell centers i A) (hB : Cell centers i B)
    (htie : sqDist (blend (1 / 2) A B) (centers i) =
      sqDist (blend (1 / 2) A B) (centers j)) :
    sqDist A (centers i) = sqDist A (centers j) ∧
      sqDist B (centers i) = sqDist B (centers j) := by
  have hid := sqDist_difference_blend (1 / 2) A B (centers i) (centers j)
  constructor <;> linarith [hA.2 j, hB.2 j]

theorem strict_cell_comparisons_nhds {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (p : Point)
    (hp : sqNorm p < 1)
    (hstrict : ∀ j, j ≠ i → sqDist p (centers i) < sqDist p (centers j)) :
    {x : Point | Cell centers i x} ∈ 𝓝 p := by
  classical
  let U : Set Point := {x | sqNorm x < 1} ∩
    ⋂ j : Fin n, {x | j = i ∨ sqDist x (centers i) < sqDist x (centers j)}
  have hnorm : Continuous (fun x : Point => sqNorm x) := by fun_prop [sqNorm]
  have hdist (j : Fin n) : Continuous (fun x : Point => sqDist x (centers j)) := by
    fun_prop [sqDist]
  have hopen : IsOpen U := by
    apply IsOpen.inter (isOpen_Iio.preimage hnorm)
    apply isOpen_iInter_of_finite
    intro j
    by_cases hji : j = i
    · simp [hji]
    · simpa [hji] using isOpen_lt (hdist i) (hdist j)
  have hmem : p ∈ U := by
    refine ⟨hp, Set.mem_iInter.mpr ?_⟩
    intro j
    by_cases hji : j = i
    · exact Or.inl hji
    · exact Or.inr (hstrict j hji)
  have hsubset : U ⊆ {x : Point | Cell centers i x} := by
    intro x hx
    refine ⟨hx.1.le, ?_⟩
    intro j
    rcases Set.mem_iInter.mp hx.2 j with hji | hlt
    · simp [hji]
    · exact hlt.le
  exact Filter.mem_of_superset (hopen.mem_nhds hmem) hsubset

theorem nonzero_height_no_localMin (u p : Point) (hu : 0 < sqNorm u) :
    ¬ IsLocalMin (dot u) p := by
  intro hlocal
  have hglobal := IsMinOn.of_isLocalMin_of_convex_univ hlocal
    ((heightLinear u).convexOn convex_univ)
  have hbad := hglobal (subPoint p u)
  have hid : dot u (subPoint p u) = dot u p - sqNorm u := by
    dsimp [dot, subPoint, sqNorm]
    ring
  rw [hid] at hbad
  linarith

/-- An interior point of the target disk minimizing a nonzero height on
its Voronoi cell must lie on an active bisector. -/
theorem cell_minimizer_has_active_bisector {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (u p : Point)
    (hp : Cell centers i p) (hpinside : sqNorm p < 1) (hu : 0 < sqNorm u)
    (hmin : IsMinOn (dot u) {x | Cell centers i x} p) :
    ∃ j, j ≠ i ∧ sqDist p (centers i) = sqDist p (centers j) := by
  classical
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ j, j ≠ i → sqDist p (centers i) < sqDist p (centers j) := by
    intro j hji
    exact lt_of_le_of_ne (hp.2 j) (hnone j hji)
  exact nonzero_height_no_localMin u p hu
    (hmin.isLocalMin (strict_cell_comparisons_nhds centers i p hpinside hstrict))

def cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

theorem two_linear_coordinates_injective
    (u v : Point) (huv : cross u v ≠ 0) {A B : Point}
    (hu : dot u A = dot u B) (hv : dot v A = dot v B) : A = B := by
  have hx : cross u v * (A.1 - B.1) = 0 := by
    dsimp [cross, dot] at hu hv ⊢
    linear_combination v.2 * hu - u.2 * hv
  have hy : cross u v * (A.2 - B.2) = 0 := by
    dsimp [cross, dot] at hu hv ⊢
    linear_combination u.1 * hv - v.1 * hu
  apply Prod.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left huv)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left huv)

/-- Concrete uniqueness result used by the 2*n extrema count.  The
generic condition says the height is nonconstant on every possible
bisector line involving this cell; only finitely many directions are
forbidden.  No Voronoi-stratum enumeration is assumed in this proof. -/
theorem cell_minimizer_unique {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (u : Point)
    (hu : 0 < sqNorm u)
    (hgeneric : ∀ j, j ≠ i → cross u (subPoint (centers j) (centers i)) ≠ 0)
    {A B : Point} (hA : Cell centers i A) (hB : Cell centers i B)
    (hAmin : IsMinOn (dot u) {x | Cell centers i x} A)
    (hBmin : IsMinOn (dot u) {x | Cell centers i x} B) : A = B := by
  by_contra hAB
  let M := blend (1 / 2) A B
  have hM : Cell centers i M := cell_blend centers i hA hB (by norm_num) (by norm_num)
  have hMinside : sqNorm M < 1 := unitDisk_strict_midpoint hA.1 hB.1 hAB
  have hheight : dot u A = dot u B := le_antisymm (hAmin hB) (hBmin hA)
  have hMmin : IsMinOn (dot u) {x | Cell centers i x} M := by
    intro x hx
    have hmid : dot u M = dot u A := by
      dsimp [M]
      rw [dot_blend]
      nlinarith [hheight]
    rw [hmid]
    exact hAmin hx
  obtain ⟨j, hji, htie⟩ := cell_minimizer_has_active_bisector
    centers i u M hM hMinside hu hMmin
  obtain ⟨hAtie, hBtie⟩ := cell_midpoint_tie_endpoints centers i j hA hB htie
  have hAL := (equidistance_iff_bisector A (centers i) (centers j)).mp hAtie
  have hBL := (equidistance_iff_bisector B (centers i) (centers j)).mp hBtie
  exact hAB (two_linear_coordinates_injective u (subPoint (centers j) (centers i))
    (hgeneric j hji) hheight (by linarith))

theorem cell_maximizer_unique {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (u : Point)
    (hu : 0 < sqNorm u)
    (hgeneric : ∀ j, j ≠ i → cross u (subPoint (centers j) (centers i)) ≠ 0)
    {A B : Point} (hA : Cell centers i A) (hB : Cell centers i B)
    (hAmax : IsMaxOn (dot u) {x | Cell centers i x} A)
    (hBmax : IsMaxOn (dot u) {x | Cell centers i x} B) : A = B := by
  have hnegNorm : 0 < sqNorm (scale (-1) u) := by
    simpa only [sqNorm_scale, neg_one_sq, one_mul] using hu
  have hnegGeneric : ∀ j, j ≠ i →
      cross (scale (-1) u) (subPoint (centers j) (centers i)) ≠ 0 := by
    intro j hji
    have h := hgeneric j hji
    have hscale : cross (scale (-1) u) (subPoint (centers j) (centers i)) =
        -cross u (subPoint (centers j) (centers i)) := by
      dsimp [cross, scale]
      ring
    rw [hscale]
    simpa using h
  have hAmin' : IsMinOn (dot (scale (-1) u))
      {x | Cell centers i x} A := by
    intro x hx
    have h := hAmax hx
    change dot u x ≤ dot u A at h
    change dot (scale (-1) u) A ≤ dot (scale (-1) u) x
    rw [dot_scale_left, dot_scale_left]
    linarith
  have hBmin' : IsMinOn (dot (scale (-1) u))
      {x | Cell centers i x} B := by
    intro x hx
    have h := hBmax hx
    change dot u x ≤ dot u B at h
    change dot (scale (-1) u) B ≤ dot (scale (-1) u) x
    rw [dot_scale_left, dot_scale_left]
    linarith
  exact cell_minimizer_unique centers i (scale (-1) u) hnegNorm
    hnegGeneric hA hB hAmin' hBmin'

end
end DiskCovering.N11.Lower.Classification.RadialCapCore
