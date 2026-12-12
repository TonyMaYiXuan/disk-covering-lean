module

public import DiskCovering.N25.Lower.Classification.B16Layers
public import DiskCovering.N25.Lower.Classification.B17Exclusion

@[expose] public section

/-!
Exact site accounting before the remaining exclusions. The 24-site and
one-site-outside possibilities are retained explicitly. No assertion that all
small-boundary covers have 25 essential disks is used here.
-/

namespace DiskCovering.N25.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

theorem Prepared25.central_shell_at_least_eight {ρ : ℝ} (C : Prepared25 ρ) :
    8 ≤ C.centralShell.card := by
  have h := CentralSeven.central_boundary_at_least_eight C
  have he := C.centralBoundary.size_eq_shell_card
  change C.centralBoundary.size = C.centralShell.card at he
  omega

theorem Prepared25.remaining_boundary_le_sixteen {ρ : ℝ} (C : Prepared25 ρ) :
    C.boundary.count ≤ 16 := by
  rcases B17Exclusion.boundary_parent C with h | h | h <;> omega

theorem Prepared25.b15_parameter_bounds {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 15) :
    8 ≤ C.centralShell.card ∧ C.centralShell.card ≤ 9 ∧
    1 ≤ (deepSites C.center).card ∧
    (deepSites C.center).card +
      (interiorSites C.center \ C.centralBlock).card ≤ 2 ∧
    (interiorSites C.center \ C.centralBlock).card ≤ 1 ∧ 24 ≤ C.m := by
  have hs := C.central_shell_at_least_eight
  have hd := Finset.card_pos.mpr C.deep_nonempty
  have hsum := C.central_parameter_sum
  have hm := C.within_budget
  omega

/-- All four actual count alternatives, including the two smaller blocks. -/
theorem Prepared25.b15_count_alternatives {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 15) :
    let s := C.centralShell.card
    let d := (deepSites C.center).card
    let p := (interiorSites C.center \ C.centralBlock).card
    (s = 8 ∧ d = 1 ∧ p = 0 ∧ C.m = 24) ∨
    (s = 8 ∧ d = 1 ∧ p = 1 ∧ C.m = 25) ∨
    (s = 8 ∧ d = 2 ∧ p = 0 ∧ C.m = 25) ∨
    (s = 9 ∧ d = 1 ∧ p = 0 ∧ C.m = 25) := by
  dsimp
  have hbounds := C.b15_parameter_bounds hB
  have hsum := C.central_parameter_sum
  have hm := C.within_budget
  omega

/-- Once the nine-point boundary reduction is supplied, B14 has the same
four count alternatives, with one additional central-shell vertex. -/
theorem Prepared25.b14_count_alternatives_of_nine {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 14) (hs : 9 ≤ C.centralShell.card) :
    let s := C.centralShell.card
    let d := (deepSites C.center).card
    let p := (interiorSites C.center \ C.centralBlock).card
    (s = 9 ∧ d = 1 ∧ p = 0 ∧ C.m = 24) ∨
    (s = 9 ∧ d = 1 ∧ p = 1 ∧ C.m = 25) ∨
    (s = 9 ∧ d = 2 ∧ p = 0 ∧ C.m = 25) ∨
    (s = 10 ∧ d = 1 ∧ p = 0 ∧ C.m = 25) := by
  dsimp
  have hd := Finset.card_pos.mpr C.deep_nonempty
  have hsum := C.central_parameter_sum
  have hm := C.within_budget
  omega

theorem Prepared25.central_eq_interior_of_outside_card_zero {ρ : ℝ}
    (C : Prepared25 ρ)
    (hp : (interiorSites C.center \ C.centralBlock).card = 0) :
    C.centralBlock = interiorSites C.center := by
  have he : interiorSites C.center \ C.centralBlock = ∅ :=
    Finset.card_eq_zero.mp hp
  apply Finset.Subset.antisymm C.centralCutData.interior
  exact Finset.sdiff_eq_empty_iff_subset.mp he

/-- In each full-budget branch, the complete diagram bridge may now be used
without an extra site-count or outside-component assumption. -/
theorem Prepared25.full_central_of_budget {ρ : ℝ} (C : Prepared25 ρ)
    (hs : C.boundary.count + C.centralShell.card +
      (deepSites C.center).card = 25) :
    C.m = 25 ∧ C.centralBlock = interiorSites C.center := by
  have hsum := C.central_parameter_sum
  have hm := C.within_budget
  have hp : (interiorSites C.center \ C.centralBlock).card = 0 := by omega
  exact ⟨by omega, C.central_eq_interior_of_outside_card_zero hp⟩

theorem Prepared25.b15_nine_full {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 15) (hs : C.centralShell.card = 9) :
    C.m = 25 ∧ C.centralBlock = interiorSites C.center ∧
      (deepSites C.center).card = 1 := by
  have h := C.b15_count_alternatives hB
  dsimp at h
  have hd : (deepSites C.center).card = 1 := by omega
  have hf := C.full_central_of_budget (by omega)
  exact ⟨hf.1, hf.2, hd⟩

theorem Prepared25.b15_two_deep_full {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 15) (hd : (deepSites C.center).card = 2) :
    C.m = 25 ∧ C.centralBlock = interiorSites C.center ∧
      C.centralShell.card = 8 := by
  have h := C.b15_count_alternatives hB
  dsimp at h
  have hs : C.centralShell.card = 8 := by omega
  have hf := C.full_central_of_budget (by omega)
  exact ⟨hf.1, hf.2, hs⟩

theorem Prepared25.b14_ten_full {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 14) (hs : C.centralShell.card = 10) :
    C.m = 25 ∧ C.centralBlock = interiorSites C.center ∧
      (deepSites C.center).card = 1 := by
  have h := C.b14_count_alternatives_of_nine hB (by omega)
  dsimp at h
  have hd : (deepSites C.center).card = 1 := by omega
  have hf := C.full_central_of_budget (by omega)
  exact ⟨hf.1, hf.2, hd⟩

theorem Prepared25.b14_nine_two_full {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 14) (hs : C.centralShell.card = 9)
    (hd : (deepSites C.center).card = 2) :
    C.m = 25 ∧ C.centralBlock = interiorSites C.center :=
  C.full_central_of_budget (by omega)

end
end DiskCovering.N25.Lower.Classification
