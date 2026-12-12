module

public import DiskCovering.N19.Upper.Data
public import DiskCovering.N19.Upper.CellBounds

@[expose] public section

set_option maxHeartbeats 1000000

-- Generated exact nearest-cell proof. No angular, tiling, or general-position premise.
namespace DiskCovering.N19.Upper

def rawDist (x y : ℝ) (i : Fin 19) : ℝ :=
  3*(x-(rawCenters i).1)^2+(y-(rawCenters i).2)^2

theorem nearest_cell_bound (x y : ℝ) (hunit : 3*x^2+y^2 ≤ 13)
    (i : Fin 19) (hmin : ∀ j, rawDist x y i ≤ rawDist x y j) :
    rawDist x y i ≤ 1 := by
  fin_cases i
  · -- Center 0; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨18, by decide⟩
    have h1 := hmin ⟨11, by decide⟩
    have h2 := hmin ⟨1, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 ⊢
    have hn : 3*((1 : ℝ) / 1*x + (0 : ℝ) / 1*y)^2+((0 : ℝ) / 1*x + (1 : ℝ) / 1*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := corner_cell_bound ((1 : ℝ) / 1*x + (0 : ℝ) / 1*y) ((0 : ℝ) / 1*x + (1 : ℝ) / 1*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2])
    nlinarith only [hb]
  · -- Center 1; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨16, by decide⟩
    have h1 := hmin ⟨18, by decide⟩
    have h2 := hmin ⟨2, by decide⟩
    have h3 := hmin ⟨0, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 ⊢
    have hn : 3*((1 : ℝ) / 1*x + (0 : ℝ) / 1*y)^2+((0 : ℝ) / 1*x + (1 : ℝ) / 1*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := side_cell_bound ((1 : ℝ) / 1*x + (0 : ℝ) / 1*y) ((0 : ℝ) / 1*x + (1 : ℝ) / 1*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3])
    nlinarith only [hb]
  · -- Center 2; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨16, by decide⟩
    have h1 := hmin ⟨1, by decide⟩
    have h2 := hmin ⟨3, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 ⊢
    have hn : 3*((1 : ℝ) / 2*x + (1 : ℝ) / 2*y)^2+((-3 : ℝ) / 2*x + (1 : ℝ) / 2*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := corner_cell_bound ((1 : ℝ) / 2*x + (1 : ℝ) / 2*y) ((-3 : ℝ) / 2*x + (1 : ℝ) / 2*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2])
    nlinarith only [hb]
  · -- Center 3; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨13, by decide⟩
    have h1 := hmin ⟨16, by decide⟩
    have h2 := hmin ⟨4, by decide⟩
    have h3 := hmin ⟨2, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 ⊢
    have hn : 3*((1 : ℝ) / 2*x + (1 : ℝ) / 2*y)^2+((-3 : ℝ) / 2*x + (1 : ℝ) / 2*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := side_cell_bound ((1 : ℝ) / 2*x + (1 : ℝ) / 2*y) ((-3 : ℝ) / 2*x + (1 : ℝ) / 2*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3])
    nlinarith only [hb]
  · -- Center 4; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨13, by decide⟩
    have h1 := hmin ⟨3, by decide⟩
    have h2 := hmin ⟨5, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 ⊢
    have hn : 3*((-1 : ℝ) / 2*x + (1 : ℝ) / 2*y)^2+((-3 : ℝ) / 2*x + (-1 : ℝ) / 2*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := corner_cell_bound ((-1 : ℝ) / 2*x + (1 : ℝ) / 2*y) ((-3 : ℝ) / 2*x + (-1 : ℝ) / 2*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2])
    nlinarith only [hb]
  · -- Center 5; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨12, by decide⟩
    have h1 := hmin ⟨13, by decide⟩
    have h2 := hmin ⟨6, by decide⟩
    have h3 := hmin ⟨4, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 ⊢
    have hn : 3*((-1 : ℝ) / 2*x + (1 : ℝ) / 2*y)^2+((-3 : ℝ) / 2*x + (-1 : ℝ) / 2*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := side_cell_bound ((-1 : ℝ) / 2*x + (1 : ℝ) / 2*y) ((-3 : ℝ) / 2*x + (-1 : ℝ) / 2*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3])
    nlinarith only [hb]
  · -- Center 6; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨12, by decide⟩
    have h1 := hmin ⟨5, by decide⟩
    have h2 := hmin ⟨7, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 ⊢
    have hn : 3*((-1 : ℝ) / 1*x + (0 : ℝ) / 1*y)^2+((0 : ℝ) / 1*x + (-1 : ℝ) / 1*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := corner_cell_bound ((-1 : ℝ) / 1*x + (0 : ℝ) / 1*y) ((0 : ℝ) / 1*x + (-1 : ℝ) / 1*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2])
    nlinarith only [hb]
  · -- Center 7; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨14, by decide⟩
    have h1 := hmin ⟨12, by decide⟩
    have h2 := hmin ⟨8, by decide⟩
    have h3 := hmin ⟨6, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 ⊢
    have hn : 3*((-1 : ℝ) / 1*x + (0 : ℝ) / 1*y)^2+((0 : ℝ) / 1*x + (-1 : ℝ) / 1*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := side_cell_bound ((-1 : ℝ) / 1*x + (0 : ℝ) / 1*y) ((0 : ℝ) / 1*x + (-1 : ℝ) / 1*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3])
    nlinarith only [hb]
  · -- Center 8; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨14, by decide⟩
    have h1 := hmin ⟨7, by decide⟩
    have h2 := hmin ⟨9, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 ⊢
    have hn : 3*((-1 : ℝ) / 2*x + (-1 : ℝ) / 2*y)^2+((3 : ℝ) / 2*x + (-1 : ℝ) / 2*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := corner_cell_bound ((-1 : ℝ) / 2*x + (-1 : ℝ) / 2*y) ((3 : ℝ) / 2*x + (-1 : ℝ) / 2*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2])
    nlinarith only [hb]
  · -- Center 9; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨17, by decide⟩
    have h1 := hmin ⟨14, by decide⟩
    have h2 := hmin ⟨10, by decide⟩
    have h3 := hmin ⟨8, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 ⊢
    have hn : 3*((-1 : ℝ) / 2*x + (-1 : ℝ) / 2*y)^2+((3 : ℝ) / 2*x + (-1 : ℝ) / 2*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := side_cell_bound ((-1 : ℝ) / 2*x + (-1 : ℝ) / 2*y) ((3 : ℝ) / 2*x + (-1 : ℝ) / 2*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3])
    nlinarith only [hb]
  · -- Center 10; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨17, by decide⟩
    have h1 := hmin ⟨9, by decide⟩
    have h2 := hmin ⟨11, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 ⊢
    have hn : 3*((1 : ℝ) / 2*x + (-1 : ℝ) / 2*y)^2+((3 : ℝ) / 2*x + (1 : ℝ) / 2*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := corner_cell_bound ((1 : ℝ) / 2*x + (-1 : ℝ) / 2*y) ((3 : ℝ) / 2*x + (1 : ℝ) / 2*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2])
    nlinarith only [hb]
  · -- Center 11; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨18, by decide⟩
    have h1 := hmin ⟨17, by decide⟩
    have h2 := hmin ⟨0, by decide⟩
    have h3 := hmin ⟨10, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 ⊢
    have hn : 3*((1 : ℝ) / 2*x + (-1 : ℝ) / 2*y)^2+((3 : ℝ) / 2*x + (1 : ℝ) / 2*y)^2 ≤ 13 := by nlinarith only [hunit]
    have hb := side_cell_bound ((1 : ℝ) / 2*x + (-1 : ℝ) / 2*y) ((3 : ℝ) / 2*x + (1 : ℝ) / 2*y) hn (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3])
    nlinarith only [hb]
  · -- Center 12; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨6, by decide⟩
    have h1 := hmin ⟨15, by decide⟩
    have h2 := hmin ⟨7, by decide⟩
    have h3 := hmin ⟨13, by decide⟩
    have h4 := hmin ⟨5, by decide⟩
    have h5 := hmin ⟨14, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 h4 h5 ⊢
    have hb := hexagon_cell_bound (x - (-1 : ℝ) / 1) (y - (0 : ℝ) / 1) (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3]) (by nlinarith only [h4]) (by nlinarith only [h5])
    nlinarith only [hb]
  · -- Center 13; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨5, by decide⟩
    have h1 := hmin ⟨16, by decide⟩
    have h2 := hmin ⟨12, by decide⟩
    have h3 := hmin ⟨3, by decide⟩
    have h4 := hmin ⟨4, by decide⟩
    have h5 := hmin ⟨15, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 h4 h5 ⊢
    have hb := hexagon_cell_bound (x - (-1 : ℝ) / 2) (y - (3 : ℝ) / 2) (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3]) (by nlinarith only [h4]) (by nlinarith only [h5])
    nlinarith only [hb]
  · -- Center 14; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨7, by decide⟩
    have h1 := hmin ⟨17, by decide⟩
    have h2 := hmin ⟨8, by decide⟩
    have h3 := hmin ⟨15, by decide⟩
    have h4 := hmin ⟨12, by decide⟩
    have h5 := hmin ⟨9, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 h4 h5 ⊢
    have hb := hexagon_cell_bound (x - (-1 : ℝ) / 2) (y - (-3 : ℝ) / 2) (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3]) (by nlinarith only [h4]) (by nlinarith only [h5])
    nlinarith only [hb]
  · -- Center 15; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨12, by decide⟩
    have h1 := hmin ⟨18, by decide⟩
    have h2 := hmin ⟨14, by decide⟩
    have h3 := hmin ⟨16, by decide⟩
    have h4 := hmin ⟨13, by decide⟩
    have h5 := hmin ⟨17, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 h4 h5 ⊢
    have hb := hexagon_cell_bound (x - (0 : ℝ) / 1) (y - (0 : ℝ) / 1) (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3]) (by nlinarith only [h4]) (by nlinarith only [h5])
    nlinarith only [hb]
  · -- Center 16; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨13, by decide⟩
    have h1 := hmin ⟨1, by decide⟩
    have h2 := hmin ⟨15, by decide⟩
    have h3 := hmin ⟨2, by decide⟩
    have h4 := hmin ⟨3, by decide⟩
    have h5 := hmin ⟨18, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 h4 h5 ⊢
    have hb := hexagon_cell_bound (x - (1 : ℝ) / 2) (y - (3 : ℝ) / 2) (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3]) (by nlinarith only [h4]) (by nlinarith only [h5])
    nlinarith only [hb]
  · -- Center 17; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨14, by decide⟩
    have h1 := hmin ⟨11, by decide⟩
    have h2 := hmin ⟨9, by decide⟩
    have h3 := hmin ⟨18, by decide⟩
    have h4 := hmin ⟨15, by decide⟩
    have h5 := hmin ⟨10, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 h4 h5 ⊢
    have hb := hexagon_cell_bound (x - (1 : ℝ) / 2) (y - (-3 : ℝ) / 2) (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3]) (by nlinarith only [h4]) (by nlinarith only [h5])
    nlinarith only [hb]
  · -- Center 18; its necessary nearest-neighbor inequalities suffice.
    have h0 := hmin ⟨15, by decide⟩
    have h1 := hmin ⟨0, by decide⟩
    have h2 := hmin ⟨17, by decide⟩
    have h3 := hmin ⟨1, by decide⟩
    have h4 := hmin ⟨16, by decide⟩
    have h5 := hmin ⟨11, by decide⟩
    norm_num [rawDist, rawCenters] at h0 h1 h2 h3 h4 h5 ⊢
    have hb := hexagon_cell_bound (x - (1 : ℝ) / 1) (y - (0 : ℝ) / 1) (by nlinarith only [h0]) (by nlinarith only [h1]) (by nlinarith only [h2]) (by nlinarith only [h3]) (by nlinarith only [h4]) (by nlinarith only [h5])
    nlinarith only [hb]

/-- Every point of the closed disk of squared radius 13 is within
squared lattice distance one of one of the actual 19 centers. -/
theorem raw_lattice_cover (x y : ℝ) (hunit : 3*x^2+y^2 ≤ 13) :
    ∃ i : Fin 19, rawDist x y i ≤ 1 := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (rawDist x y) Finset.univ_nonempty
  exact ⟨i, nearest_cell_bound x y hunit i (fun j => hi j (Finset.mem_univ j))⟩

end DiskCovering.N19.Upper
