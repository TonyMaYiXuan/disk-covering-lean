module

public import DiskCovering.N14.Lower.Geometry.AffineCornerHull
public import DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph

@[expose] public section

/-! Three actual center edges exclude every boundary owner from their
strict triangular interior. The three dual corners are real circumcenters;
the proof does not assume their independence or invent a Voronoi vertex. -/

namespace DiskCovering.N14.Lower.Geometry.TriangleVoronoiBarrier
open DiskCovering.Geometry.Basic (PerturbationCurve PreparedCover circumcenter cross dot sqDist_pos sqNorm unitDisk_iff vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

private theorem distance_difference_affine {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (v : ι → Point) (a z : Point)
    (hmass : ∑ i, weight i = 1) :
    (∑ i, weight i * (sqDist (v i) a - sqDist (v i) z)) =
      sqDist (∑ i, weight i • v i) a - sqDist (∑ i, weight i • v i) z := by
  let p : Point := ∑ i, weight i • v i
  have hx : ∑ i, weight i * (v i).1 = p.1 := by
    simp [p, Prod.fst_sum]
  have hy : ∑ i, weight i * (v i).2 = p.2 := by
    simp [p, Prod.snd_sum]
  have ht (i : ι) : weight i * (sqDist (v i) a - sqDist (v i) z) =
      weight i * (sqNorm a - sqNorm z) +
        2 * (z.1 - a.1) * (weight i * (v i).1) +
        2 * (z.2 - a.2) * (weight i * (v i).2) := by
    dsimp [sqDist, sqNorm]
    ring
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hmass, hx, hy]
  change _ = sqDist p a - sqDist p z
  dsimp [sqDist, sqNorm]
  ring

private theorem point_eq_of_three_differences (a b c z p q : Point)
    (harea : DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b c ≠ 0)
    (h0 : sqDist p a - sqDist p z = sqDist q a - sqDist q z)
    (h1 : sqDist p b - sqDist p z = sqDist q b - sqDist q z)
    (h2 : sqDist p c - sqDist p z = sqDist q c - sqDist q z) : p = q := by
  have hu : dot (vsub p q) (vsub b a) = 0 := by
    dsimp [sqDist, dot, vsub] at h0 h1 ⊢
    linear_combination (1 / 2 : ℝ) * h0 - (1 / 2 : ℝ) * h1
  have hv : dot (vsub p q) (vsub c a) = 0 := by
    dsimp [sqDist, dot, vsub] at h0 h2 ⊢
    linear_combination (1 / 2 : ℝ) * h0 - (1 / 2 : ℝ) * h2
  have hx : (p.1 - q.1) * DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b c = 0 := by
    dsimp [dot, vsub, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2] at hu hv ⊢
    linear_combination (c.2 - a.2) * hu - (b.2 - a.2) * hv
  have hy : (p.2 - q.2) * DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b c = 0 := by
    dsimp [dot, vsub, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2] at hu hv ⊢
    linear_combination (b.1 - a.1) * hv - (c.1 - a.1) * hu
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right harea))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right harea))

/-- The strict interior point is represented by its genuine positive
barycentric coordinates. Each witness is only required to favor the opposite
two vertices over z; no common radius or equidistance of these witnesses is
silently added. -/
theorem triangle_barrier (a b c : Point) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v < 1)
    (harea : DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b c ≠ 0)
    (w : Fin 3 → Point)
    (hw : ∀ k i : Fin 3, i ≠ k →
      sqDist (w k) (![a, b, c] i) ≤
        sqDist (w k) (DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3 u v a b c))
    (p : Point)
    (hp : ∀ i : Fin 3,
      sqDist p (DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3 u v a b c) ≤ sqDist p (![a, b, c] i)) :
    p ∈ convexHull ℝ (↑(Finset.univ.image w) : Set Point) := by
  classical
  let z := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3 u v a b c
  let vertex : Fin 3 → Point := ![a, b, c]
  let lam : Fin 3 → ℝ := ![1 - u - v, u, v]
  let D : ℝ := (1 - u - v) * sqNorm a + u * sqNorm b + v * sqNorm c - sqNorm z
  have hlam : ∀ i, 0 < lam i := by
    intro i
    fin_cases i <;> norm_num [lam]
    · linarith
    · exact hu
    · exact hv
  have hza : a ≠ z := by
    intro he
    have hid : DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b z =
        v * DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b c := by
      dsimp [z, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2]
      ring
    rw [← he] at hid
    have hz : DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b a = 0 := by
      dsimp [DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2]
      ring
    rw [hz] at hid
    exact (mul_ne_zero hv.ne' harea) hid.symm
  have hD : 0 < D := by
    have hid := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.variance_height_defect u v a b c
    have ha := mul_pos (show 0 < 1 - u - v by linarith) (sqDist_pos hza)
    have hb := mul_nonneg hu.le (show 0 ≤ sqDist b z by unfold sqDist; positivity)
    have hc := mul_nonneg hv.le (show 0 ≤ sqDist c z by unfold sqDist; positivity)
    change (1 - u - v) * sqDist a z + u * sqDist b z + v * sqDist c z = D at hid
    linarith
  let dual : Point → Fin 3 → ℝ := fun x i =>
    lam i / D * (sqDist x (vertex i) - sqDist x z)
  have hdual_sum (x : Point) : (∑ i, dual x i) = 1 := by
    have hid := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.dual_normalization_without_division u v a b c x
    change (1 - u - v) * (sqDist x a - sqDist x z) +
      u * (sqDist x b - sqDist x z) + v * (sqDist x c - sqDist x z) = D at hid
    simp only [Fin.sum_univ_succ, dual, lam, vertex, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
    field_simp [hD.ne']
    nlinarith only [hid]
  have harea0 : cross (vsub b z) (vsub c z) ≠ 0 := by
    have hid : cross (vsub b z) (vsub c z) =
        (1 - u - v) * DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b c := by
      dsimp [cross, vsub, z, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2]
      ring
    rw [hid]
    exact mul_ne_zero (by linarith) harea
  have harea1 : cross (vsub a z) (vsub c z) ≠ 0 := by
    have hid : cross (vsub a z) (vsub c z) =
        -u * DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b c := by
      dsimp [cross, vsub, z, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2]
      ring
    rw [hid]
    exact mul_ne_zero (neg_ne_zero.mpr hu.ne') harea
  have harea2 : cross (vsub a z) (vsub b z) ≠ 0 := by
    have hid : cross (vsub a z) (vsub b z) =
        v * DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 a b c := by
      dsimp [cross, vsub, z, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2]
      ring
    rw [hid]
    exact mul_ne_zero hv.ne' harea
  let corner : Fin 3 → Point :=
    ![circumcenter z b c, circumcenter z a c, circumcenter z a b]
  have hcorner0 := DiskCovering.Geometry.Basic.PerturbationCurve.circum_equidistant z b c harea0
  have hcorner1 := DiskCovering.Geometry.Basic.PerturbationCurve.circum_equidistant z a c harea1
  have hcorner2 := DiskCovering.Geometry.Basic.PerturbationCurve.circum_equidistant z a b harea2
  have hz01 : dual (corner 0) 1 = 0 := by
    dsimp [dual, corner, vertex, lam]
    rw [← hcorner0.1]
    ring
  have hz02 : dual (corner 0) 2 = 0 := by
    dsimp [dual, corner, vertex, lam]
    rw [← hcorner0.2]
    ring
  have hz10 : dual (corner 1) 0 = 0 := by
    dsimp [dual, corner, vertex, lam]
    rw [← hcorner1.1]
    ring
  have hz12 : dual (corner 1) 2 = 0 := by
    dsimp [dual, corner, vertex, lam]
    rw [← hcorner1.2]
    ring
  have hz20 : dual (corner 2) 0 = 0 := by
    dsimp [dual, corner, vertex, lam]
    rw [← hcorner2.1]
    ring
  have hz21 : dual (corner 2) 1 = 0 := by
    dsimp [dual, corner, vertex, lam]
    rw [← hcorner2.2]
    ring
  have hone0 : dual (corner 0) 0 = 1 := by
    have h := hdual_sum (corner 0)
    simpa [Fin.sum_univ_succ, hz01, hz02] using h
  have hone1 : dual (corner 1) 1 = 1 := by
    have h := hdual_sum (corner 1)
    simpa [Fin.sum_univ_succ, hz10, hz12] using h
  have hone2 : dual (corner 2) 2 = 1 := by
    have h := hdual_sum (corner 2)
    simpa [Fin.sum_univ_succ, hz20, hz21] using h
  have hkronecker (i j : Fin 3) : dual (corner i) j = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [hz01, hz02, hz10, hz12, hz20, hz21, hone0, hone1, hone2]
  have hdual_affine (t : Fin 3 → ℝ) (hmt : ∑ i, t i = 1) (x : Fin 3 → Point)
      (j : Fin 3) :
      (∑ i, t i * dual (x i) j) = dual (∑ i, t i • x i) j := by
    have hid := distance_difference_affine t x (vertex j) z hmt
    dsimp only [dual]
    calc
      _ = (lam j / D) * ∑ i, t i * (sqDist (x i) (vertex j) - sqDist (x i) z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hid]
  have hdual_injective : Function.Injective dual := by
    intro x y hxy
    have hd (i : Fin 3) : sqDist x (vertex i) - sqDist x z =
        sqDist y (vertex i) - sqDist y z := by
      have h := congrFun hxy i
      exact (mul_left_cancel₀ (div_ne_zero (hlam i).ne' hD.ne')) h
    exact point_eq_of_three_differences a b c z x y harea (hd 0) (hd 1) (hd 2)
  have hreconstruct (x : Point) : (∑ i, dual x i • corner i) = x := by
    apply hdual_injective
    funext j
    rw [← hdual_affine (dual x) (hdual_sum x) corner j]
    simp only [hkronecker, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcorner_mem : p ∈ convexHull ℝ (↑(Finset.univ.image corner) : Set Point) := by
    apply mem_convexHull_of_exists_fintype (dual p) corner
    · intro i
      exact mul_nonneg (div_nonneg (hlam i).le hD.le) (sub_nonneg.mpr (hp i))
    · exact hdual_sum p
    · intro i
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · exact hreconstruct p
  apply DiskCovering.N14.Lower.Geometry.AffineCornerHull.enclosing corner w (fun k i => dual (w k) i)
    (fun k => hdual_sum (w k)) (fun k => (hreconstruct (w k)).symm) ?_ hcorner_mem
  intro k i hik
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hlam i).le hD.le)
    (sub_nonpos.mpr (hw k i hik))

/-- Every true pair has a nearest-point witness strictly inside the unit
disk. At a boundary tie the shared library moves into the real shared cell;
no arbitrary boundary anchor is used as an interior witness. -/
theorem adjacent_has_interior_witness {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j : Fin C.m}
    (hij : VoronoiAdjacent C.center i j) :
    ∃ w, sqNorm w < 1 ∧ VoronoiCell C.center i w ∧ VoronoiCell C.center j w := by
  obtain ⟨hne, p, hi, hj⟩ := hij
  have hp := (unitDisk_iff p).mp hi.1
  by_cases hplt : sqNorm p < 1
  · exact ⟨p, hplt, hi, hj⟩
  · have hpeq : sqNorm p = 1 := le_antisymm hp (le_of_not_gt hplt)
    have howners : ∀ k, VoronoiCell C.center k p → k = i ∨ k = j := by
      intro k hk
      by_cases hki : k = i
      · exact Or.inl hki
      by_cases hkj : k = j
      · exact Or.inr hkj
      exact (no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter C.center
        C.general_position.no_boundary_three hpeq hne (Ne.symm hkj) (Ne.symm hki)
        hi hj hk).elim
    obtain ⟨w, hw, hwi, hwj, _⟩ := boundary_pair_tie_has_interior_shared_point
      C.center C.general_position.injective C.normalized hne hpeq hi hj howners
    exact ⟨w, hw, hwi, hwj⟩

/-- An actual three-edge cycle has no boundary-owning center in its strict
interior. This is S4a, now consuming the original center labels and the true
nearest-cell witnesses of all three edges. -/
theorem no_outer_inside_actual_triangle {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j k z : Fin C.m}
    (hij : VoronoiAdjacent C.center i j)
    (hjk : VoronoiAdjacent C.center j k)
    (hki : VoronoiAdjacent C.center k i)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u + v < 1)
    (hz : C.center z = DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3 u v (C.center i) (C.center j) (C.center k)) :
    z ∉ C.boundaryOwners := by
  obtain ⟨w0, hw0, hw0j, hw0k⟩ := adjacent_has_interior_witness C hjk
  obtain ⟨w1, hw1, hw1k, hw1i⟩ := adjacent_has_interior_witness C hki
  obtain ⟨w2, hw2, hw2i, hw2j⟩ := adjacent_has_interior_witness C hij
  have harea : DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center i) (C.center j) (C.center k) ≠ 0 := by
    simpa [DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2, DiskCovering.Geometry.Basic.PerturbationCurve.orientation, cross, vsub]
      using C.general_position.no_three i j k hij.1 hjk.1 (Ne.symm hki.1)
  intro hzboundary
  obtain ⟨p, hpunit, hpz⟩ : ∃ p, sqNorm p = 1 ∧ VoronoiCell C.center z p := by
    simpa only [DiskCovering.Geometry.Basic.PreparedCover.boundaryOwners, unitBoundaryCells, Finset.mem_filter,
      Finset.mem_univ, true_and] using hzboundary
  let w : Fin 3 → Point := ![w0, w1, w2]
  have hw : ∀ a b : Fin 3, b ≠ a →
      sqDist (w a) (![C.center i, C.center j, C.center k] b) ≤
        sqDist (w a) (DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3 u v (C.center i) (C.center j) (C.center k)) := by
    intro a b hba
    rw [← hz]
    fin_cases a <;> fin_cases b
    · exact (hba rfl).elim
    · exact hw0j.2 z
    · exact hw0k.2 z
    · exact hw1i.2 z
    · exact (hba rfl).elim
    · exact hw1k.2 z
    · exact hw2i.2 z
    · exact hw2j.2 z
    · exact (hba rfl).elim
  have hp : ∀ a : Fin 3,
      sqDist p (DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3 u v (C.center i) (C.center j) (C.center k)) ≤
        sqDist p (![C.center i, C.center j, C.center k] a) := by
    intro a
    rw [← hz]
    fin_cases a
    · exact hpz.2 i
    · exact hpz.2 j
    · exact hpz.2 k
  have hphull := triangle_barrier (C.center i) (C.center j) (C.center k)
    u v hu hv huv harea w hw p hp
  have hstrict : sqNorm p < 1 := DiskCovering.N14.Lower.Geometry.AffineCornerHull.hull_strictly_inside
    (Finset.univ.image w) (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      fin_cases a
      · exact hw0
      · exact hw1
      · exact hw2) hphull
  linarith

end
end DiskCovering.N14.Lower.Geometry.TriangleVoronoiBarrier
