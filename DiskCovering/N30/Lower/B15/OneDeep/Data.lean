module

public import DiskCovering.N30.Lower.B15.OneDeep.Block000
public import DiskCovering.N30.Lower.B15.OneDeep.Block001
public import DiskCovering.N30.Lower.B15.OneDeep.Block002
public import DiskCovering.N30.Lower.B15.OneDeep.Block003
public import DiskCovering.N30.Lower.B15.OneDeep.Block004

@[expose] public section

namespace DiskCovering.N30.Lower.B15.OneDeep

theorem profiles {u : ℝ} (hu : 0≤u ∧ u≤3400) : ∃ F : Profile, F.span.Mem u := by
  by_cases h0 : u≤400
  · refine ⟨Block000.profile0, ?_⟩
    change ((0 : ℤ) : ℝ) ≤ u ∧ u ≤ ((400 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h1 : u≤800
  · refine ⟨Block000.profile1, ?_⟩
    change ((400 : ℤ) : ℝ) ≤ u ∧ u ≤ ((800 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h2 : u≤1100
  · refine ⟨Block001.profile0, ?_⟩
    change ((800 : ℤ) : ℝ) ≤ u ∧ u ≤ ((1100 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h3 : u≤1400
  · refine ⟨Block001.profile1, ?_⟩
    change ((1100 : ℤ) : ℝ) ≤ u ∧ u ≤ ((1400 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h4 : u≤1800
  · refine ⟨Block002.profile0, ?_⟩
    change ((1400 : ℤ) : ℝ) ≤ u ∧ u ≤ ((1800 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h5 : u≤2300
  · refine ⟨Block002.profile1, ?_⟩
    change ((1800 : ℤ) : ℝ) ≤ u ∧ u ≤ ((2300 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h6 : u≤2800
  · refine ⟨Block003.profile0, ?_⟩
    change ((2300 : ℤ) : ℝ) ≤ u ∧ u ≤ ((2800 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h7 : u≤3100
  · refine ⟨Block003.profile1, ?_⟩
    change ((2800 : ℤ) : ℝ) ≤ u ∧ u ≤ ((3100 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  refine ⟨Block004.profile0, ?_⟩
  change ((3100 : ℤ) : ℝ) ≤ u ∧ u ≤ ((3400 : ℤ) : ℝ)
  norm_num
  constructor <;> linarith [hu.1, hu.2]

end DiskCovering.N30.Lower.B15.OneDeep
