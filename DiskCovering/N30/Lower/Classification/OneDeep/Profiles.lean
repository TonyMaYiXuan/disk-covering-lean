module

public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band00
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band01
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band02
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band03
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band04
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band05
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band06
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band07
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band08
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band09
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band10
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band11
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band12
public import DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band13

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep
open DiskCovering.N30.Lower.Classification.TenDisk

theorem exists_profile {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 4200) : ∃ P : Profile, P.span.Mem u := by
  by_cases h0 : u ≤ 300
  · refine ⟨Bands.Band00.data, ?_⟩
    change ((0 : ℤ) : ℝ) ≤ u ∧ u ≤ ((300 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h1 : u ≤ 600
  · refine ⟨Bands.Band01.data, ?_⟩
    change ((300 : ℤ) : ℝ) ≤ u ∧ u ≤ ((600 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h2 : u ≤ 900
  · refine ⟨Bands.Band02.data, ?_⟩
    change ((600 : ℤ) : ℝ) ≤ u ∧ u ≤ ((900 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h3 : u ≤ 1200
  · refine ⟨Bands.Band03.data, ?_⟩
    change ((900 : ℤ) : ℝ) ≤ u ∧ u ≤ ((1200 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h4 : u ≤ 1500
  · refine ⟨Bands.Band04.data, ?_⟩
    change ((1200 : ℤ) : ℝ) ≤ u ∧ u ≤ ((1500 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h5 : u ≤ 1800
  · refine ⟨Bands.Band05.data, ?_⟩
    change ((1500 : ℤ) : ℝ) ≤ u ∧ u ≤ ((1800 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h6 : u ≤ 2100
  · refine ⟨Bands.Band06.data, ?_⟩
    change ((1800 : ℤ) : ℝ) ≤ u ∧ u ≤ ((2100 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h7 : u ≤ 2400
  · refine ⟨Bands.Band07.data, ?_⟩
    change ((2100 : ℤ) : ℝ) ≤ u ∧ u ≤ ((2400 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h8 : u ≤ 2700
  · refine ⟨Bands.Band08.data, ?_⟩
    change ((2400 : ℤ) : ℝ) ≤ u ∧ u ≤ ((2700 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h9 : u ≤ 3000
  · refine ⟨Bands.Band09.data, ?_⟩
    change ((2700 : ℤ) : ℝ) ≤ u ∧ u ≤ ((3000 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h10 : u ≤ 3300
  · refine ⟨Bands.Band10.data, ?_⟩
    change ((3000 : ℤ) : ℝ) ≤ u ∧ u ≤ ((3300 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h11 : u ≤ 3600
  · refine ⟨Bands.Band11.data, ?_⟩
    change ((3300 : ℤ) : ℝ) ≤ u ∧ u ≤ ((3600 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  by_cases h12 : u ≤ 3900
  · refine ⟨Bands.Band12.data, ?_⟩
    change ((3600 : ℤ) : ℝ) ≤ u ∧ u ≤ ((3900 : ℤ) : ℝ)
    norm_num
    constructor <;> linarith [hu.1, hu.2]
  refine ⟨Bands.Band13.data, ?_⟩
  change ((3900 : ℤ) : ℝ) ≤ u ∧ u ≤ ((4200 : ℤ) : ℝ)
  norm_num
  constructor <;> linarith [hu.1, hu.2]

end DiskCovering.N30.Lower.Classification.OneDeep
