module

public import DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides

@[expose] public section

/-! The four-center Radon reduction, bound to actual Voronoi faces.
The only six fixed index identities are polynomial identities. No point-cloud
sampling or combinatorial census replaces the universal geometry. -/

namespace DiskCovering.N14.Lower.Geometry.RadonFour
open DiskCovering.Geometry.Basic (PerturbationCurve PreparedCover cross vsub)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

def coefficient (p : Fin 4 → Point) : Fin 4 → ℝ :=
  ![DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r0 (p 0) (p 1) (p 2) (p 3),
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r1 (p 0) (p 1) (p 2) (p 3),
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r2 (p 0) (p 1) (p 2) (p 3),
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r3 (p 0) (p 1) (p 2) (p 3)]

theorem sum_coefficient (p : Fin 4 → Point) : (∑ i, coefficient p i) = 0 := by
  simpa [coefficient, Fin.sum_univ_succ, add_assoc] using
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_sum (p 0) (p 1) (p 2) (p 3)

theorem sum_coefficient_first (p : Fin 4 → Point) :
    (∑ i, coefficient p i * (p i).1) = 0 := by
  simpa [coefficient, Fin.sum_univ_succ, add_assoc] using
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_x (p 0) (p 1) (p 2) (p 3)

theorem sum_coefficient_second (p : Fin 4 → Point) :
    (∑ i, coefficient p i * (p i).2) = 0 := by
  simpa [coefficient, Fin.sum_univ_succ, add_assoc] using
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_y (p 0) (p 1) (p 2) (p 3)

/-- The active omitted indices cannot fill all four positions: every pair
has the same nonzero sign, whereas all four Radon coefficients sum to zero. -/
theorem same_sign_card_le_three (r : Fin 4 → ℝ)
    (hsum : (∑ i, r i) = 0) (hnz : ∀ i, r i ≠ 0)
    (s : Finset (Fin 4))
    (hprod : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 < r i * r j) :
    s.card ≤ 3 := by
  classical
  by_contra! hcard
  have hfour : 4 ≤ s.card := by omega
  have hs : s = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ s) (by simpa using hfour)
  subst s
  rcases lt_or_gt_of_ne (hnz 0) with hneg | hpos
  · have hall : ∀ i, r i < 0 := by
      intro i
      by_cases hi : i = 0
      · simpa [hi] using hneg
      · have hp := hprod 0 (Finset.mem_univ _) i (Finset.mem_univ _) (Ne.symm hi)
        rcases mul_pos_iff.mp hp with hp | hp
        · exact (not_lt_of_ge hneg.le hp.1).elim
        · exact hp.2
    have hh : (∑ i, r i) < 0 :=
      Finset.sum_neg (fun i _ => hall i) Finset.univ_nonempty
    linarith
  · have hall : ∀ i, 0 < r i := by
      intro i
      by_cases hi : i = 0
      · simpa [hi] using hpos
      · have hp := hprod 0 (Finset.mem_univ _) i (Finset.mem_univ _) (Ne.symm hi)
        rcases mul_pos_iff.mp hp with hp | hp
        · exact hp.2
        · exact (not_lt_of_ge hpos.le hp.1).elim
    have hh : 0 < ∑ i, r i :=
      Finset.sum_pos (fun i _ => hall i) Finset.univ_nonempty
    linarith

/-- The triple obtained by omitting one of four physical labels. -/
def labels {m : ℕ} (site : Fin 4 → Fin m) (omitted : Fin 4) : Finset (Fin m) :=
  (Finset.univ.erase omitted).image site

theorem mem_labels {m : ℕ} (site : Fin 4 → Fin m)
    (hinj : Function.Injective site) (omitted k : Fin 4) :
    site k ∈ labels site omitted ↔ k ≠ omitted := by
  classical
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    have hjk := hinj he
    subst j
    exact (Finset.mem_erase.mp hj).1
  · intro hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩

def actualOmissions {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    (site : Fin 4 → Fin C.m) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => labels site i ∈ C.faces)

private def faceAt {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    (site : Fin 4 → Fin C.m) (i : Fin 4) (hi : i ∈ actualOmissions C site) : C.Face :=
  ⟨labels site i, (Finset.mem_filter.mp hi).2⟩

theorem actual_coefficient_ne_zero {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site) :
    ∀ i, coefficient (C.center ∘ site) i ≠ 0 := by
  intro i
  fin_cases i
  · simpa [coefficient, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r0, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2, DiskCovering.Geometry.Basic.PerturbationCurve.orientation, cross, vsub]
      using C.general_position.no_three (site 1) (site 2) (site 3)
        (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  · simpa [coefficient, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r1, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2, DiskCovering.Geometry.Basic.PerturbationCurve.orientation, cross, vsub]
      using neg_ne_zero.mpr (C.general_position.no_three (site 0) (site 2) (site 3)
        (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)))
  · simpa [coefficient, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r2, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2, DiskCovering.Geometry.Basic.PerturbationCurve.orientation, cross, vsub]
      using C.general_position.no_three (site 0) (site 1) (site 3)
        (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  · simpa [coefficient, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r3, DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2, DiskCovering.Geometry.Basic.PerturbationCurve.orientation, cross, vsub]
      using neg_ne_zero.mpr (C.general_position.no_three (site 0) (site 1) (site 2)
        (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)))

private theorem actual_product_01 {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site)
    (hi : (0 : Fin 4) ∈ actualOmissions C site)
    (hj : (1 : Fin 4) ∈ actualOmissions C site) :
    0 < coefficient (C.center ∘ site) 0 * coefficient (C.center ∘ site) 1 := by
  let f := faceAt C site 0 hi
  let g := faceAt C site 1 hj
  have hmem (o k : Fin 4) : site k ∈ labels site o ↔ k ≠ o :=
    mem_labels site hinj o k
  have hside := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.shared_pair_opposite C.general_position.injective
    C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three f g (hinj.ne (by decide : (2 : Fin 4) ≠ 3))
    ((hmem 0 2).2 (by decide)) ((hmem 0 3).2 (by decide))
    ((hmem 0 1).2 (by decide)) ((hmem 1 2).2 (by decide))
    ((hmem 1 3).2 (by decide)) ((hmem 1 0).2 (by decide))
    (fun h => ((hmem 0 0).1 h) rfl) (fun h => ((hmem 1 1).1 h) rfl)
  have hid := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_edge_01 (C.center (site 0)) (C.center (site 1))
    (C.center (site 2)) (C.center (site 3))
  change DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 2)) (C.center (site 3)) (C.center (site 1)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 2)) (C.center (site 3)) (C.center (site 0)) < 0 at hside
  change 0 < DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r0 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r1 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3))
  nlinarith

private theorem actual_product_02 {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site)
    (hi : (0 : Fin 4) ∈ actualOmissions C site)
    (hj : (2 : Fin 4) ∈ actualOmissions C site) :
    0 < coefficient (C.center ∘ site) 0 * coefficient (C.center ∘ site) 2 := by
  let f := faceAt C site 0 hi
  let g := faceAt C site 2 hj
  have hmem (o k : Fin 4) : site k ∈ labels site o ↔ k ≠ o :=
    mem_labels site hinj o k
  have hside := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.shared_pair_opposite C.general_position.injective
    C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three f g (hinj.ne (by decide : (1 : Fin 4) ≠ 3))
    ((hmem 0 1).2 (by decide)) ((hmem 0 3).2 (by decide))
    ((hmem 0 2).2 (by decide)) ((hmem 2 1).2 (by decide))
    ((hmem 2 3).2 (by decide)) ((hmem 2 0).2 (by decide))
    (fun h => ((hmem 0 0).1 h) rfl) (fun h => ((hmem 2 2).1 h) rfl)
  have hid := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_edge_02 (C.center (site 0)) (C.center (site 1))
    (C.center (site 2)) (C.center (site 3))
  change DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 1)) (C.center (site 3)) (C.center (site 2)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 1)) (C.center (site 3)) (C.center (site 0)) < 0 at hside
  change 0 < DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r0 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r2 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3))
  nlinarith

private theorem actual_product_03 {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site)
    (hi : (0 : Fin 4) ∈ actualOmissions C site)
    (hj : (3 : Fin 4) ∈ actualOmissions C site) :
    0 < coefficient (C.center ∘ site) 0 * coefficient (C.center ∘ site) 3 := by
  let f := faceAt C site 0 hi
  let g := faceAt C site 3 hj
  have hmem (o k : Fin 4) : site k ∈ labels site o ↔ k ≠ o :=
    mem_labels site hinj o k
  have hside := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.shared_pair_opposite C.general_position.injective
    C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three f g (hinj.ne (by decide : (1 : Fin 4) ≠ 2))
    ((hmem 0 1).2 (by decide)) ((hmem 0 2).2 (by decide))
    ((hmem 0 3).2 (by decide)) ((hmem 3 1).2 (by decide))
    ((hmem 3 2).2 (by decide)) ((hmem 3 0).2 (by decide))
    (fun h => ((hmem 0 0).1 h) rfl) (fun h => ((hmem 3 3).1 h) rfl)
  have hid := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_edge_03 (C.center (site 0)) (C.center (site 1))
    (C.center (site 2)) (C.center (site 3))
  change DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 1)) (C.center (site 2)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 1)) (C.center (site 2)) (C.center (site 0)) < 0 at hside
  change 0 < DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r0 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r3 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3))
  nlinarith

private theorem actual_product_12 {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site)
    (hi : (1 : Fin 4) ∈ actualOmissions C site)
    (hj : (2 : Fin 4) ∈ actualOmissions C site) :
    0 < coefficient (C.center ∘ site) 1 * coefficient (C.center ∘ site) 2 := by
  let f := faceAt C site 1 hi
  let g := faceAt C site 2 hj
  have hmem (o k : Fin 4) : site k ∈ labels site o ↔ k ≠ o :=
    mem_labels site hinj o k
  have hside := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.shared_pair_opposite C.general_position.injective
    C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three f g (hinj.ne (by decide : (0 : Fin 4) ≠ 3))
    ((hmem 1 0).2 (by decide)) ((hmem 1 3).2 (by decide))
    ((hmem 1 2).2 (by decide)) ((hmem 2 0).2 (by decide))
    ((hmem 2 3).2 (by decide)) ((hmem 2 1).2 (by decide))
    (fun h => ((hmem 1 1).1 h) rfl) (fun h => ((hmem 2 2).1 h) rfl)
  have hid := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_edge_12 (C.center (site 0)) (C.center (site 1))
    (C.center (site 2)) (C.center (site 3))
  change DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 0)) (C.center (site 3)) (C.center (site 2)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 0)) (C.center (site 3)) (C.center (site 1)) < 0 at hside
  change 0 < DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r1 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r2 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3))
  nlinarith

private theorem actual_product_13 {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site)
    (hi : (1 : Fin 4) ∈ actualOmissions C site)
    (hj : (3 : Fin 4) ∈ actualOmissions C site) :
    0 < coefficient (C.center ∘ site) 1 * coefficient (C.center ∘ site) 3 := by
  let f := faceAt C site 1 hi
  let g := faceAt C site 3 hj
  have hmem (o k : Fin 4) : site k ∈ labels site o ↔ k ≠ o :=
    mem_labels site hinj o k
  have hside := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.shared_pair_opposite C.general_position.injective
    C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three f g (hinj.ne (by decide : (0 : Fin 4) ≠ 2))
    ((hmem 1 0).2 (by decide)) ((hmem 1 2).2 (by decide))
    ((hmem 1 3).2 (by decide)) ((hmem 3 0).2 (by decide))
    ((hmem 3 2).2 (by decide)) ((hmem 3 1).2 (by decide))
    (fun h => ((hmem 1 1).1 h) rfl) (fun h => ((hmem 3 3).1 h) rfl)
  have hid := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_edge_13 (C.center (site 0)) (C.center (site 1))
    (C.center (site 2)) (C.center (site 3))
  change DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 0)) (C.center (site 2)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 0)) (C.center (site 2)) (C.center (site 1)) < 0 at hside
  change 0 < DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r1 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r3 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3))
  nlinarith

private theorem actual_product_23 {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site)
    (hi : (2 : Fin 4) ∈ actualOmissions C site)
    (hj : (3 : Fin 4) ∈ actualOmissions C site) :
    0 < coefficient (C.center ∘ site) 2 * coefficient (C.center ∘ site) 3 := by
  let f := faceAt C site 2 hi
  let g := faceAt C site 3 hj
  have hmem (o k : Fin 4) : site k ∈ labels site o ↔ k ≠ o :=
    mem_labels site hinj o k
  have hside := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.shared_pair_opposite C.general_position.injective
    C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three f g (hinj.ne (by decide : (0 : Fin 4) ≠ 1))
    ((hmem 2 0).2 (by decide)) ((hmem 2 1).2 (by decide))
    ((hmem 2 3).2 (by decide)) ((hmem 3 0).2 (by decide))
    ((hmem 3 1).2 (by decide)) ((hmem 3 2).2 (by decide))
    (fun h => ((hmem 2 2).1 h) rfl) (fun h => ((hmem 3 3).1 h) rfl)
  have hid := DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.radon_edge_23 (C.center (site 0)) (C.center (site 1))
    (C.center (site 2)) (C.center (site 3))
  change DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 0)) (C.center (site 1)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) < 0 at hside
  change 0 < DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r2 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3)) *
    DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r3 (C.center (site 0)) (C.center (site 1)) (C.center (site 2)) (C.center (site 3))
  nlinarith

/-- Actual overlapping triples necessarily have omitted Radon coefficients
of the same sign. Their true witnesses, not an abstract embedding flag, are
used by the shared-pair opposite-side theorem. -/
theorem actual_omissions_same_sign {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site) :
    ∀ i ∈ actualOmissions C site, ∀ j ∈ actualOmissions C site,
      i ≠ j → 0 < coefficient (C.center ∘ site) i * coefficient (C.center ∘ site) j := by
  intro i hi j hj hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact actual_product_01 C site hinj hi hj
  · exact actual_product_02 C site hinj hi hj
  · exact actual_product_03 C site hinj hi hj
  · rw [mul_comm]
    exact actual_product_01 C site hinj hj hi
  · exact (hij rfl).elim
  · exact actual_product_12 C site hinj hi hj
  · exact actual_product_13 C site hinj hi hj
  · rw [mul_comm]
    exact actual_product_02 C site hinj hj hi
  · rw [mul_comm]
    exact actual_product_12 C site hinj hj hi
  · exact (hij rfl).elim
  · exact actual_product_23 C site hinj hi hj
  · rw [mul_comm]
    exact actual_product_03 C site hinj hj hi
  · rw [mul_comm]
    exact actual_product_13 C site hinj hj hi
  · rw [mul_comm]
    exact actual_product_23 C site hinj hj hi
  · exact (hij rfl).elim

/-- On any four distinct physical sites there are at most three actual
Voronoi triangles. This is the Radon small-core bound, without Euler. -/
theorem actual_omissions_card_le_three {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (site : Fin 4 → Fin C.m)
    (hinj : Function.Injective site) : (actualOmissions C site).card ≤ 3 :=
  same_sign_card_le_three (coefficient (C.center ∘ site))
    (sum_coefficient _) (actual_coefficient_ne_zero C site hinj)
    (actualOmissions C site) (actual_omissions_same_sign C site hinj)

end
end DiskCovering.N14.Lower.Geometry.RadonFour
