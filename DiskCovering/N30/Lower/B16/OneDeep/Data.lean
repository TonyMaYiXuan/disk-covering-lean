module

public import DiskCovering.N30.Lower.B16.OneDeep.Block000
public import DiskCovering.N30.Lower.B16.OneDeep.Block001
public import DiskCovering.N30.Lower.B16.OneDeep.Block002
public import DiskCovering.N30.Lower.B16.OneDeep.Block003
public import DiskCovering.N30.Lower.B16.OneDeep.Block004
public import DiskCovering.N30.Lower.B16.OneDeep.Block005
public import DiskCovering.N30.Lower.B16.OneDeep.Block006
public import DiskCovering.N30.Lower.B16.OneDeep.Block007
public import DiskCovering.N30.Lower.B16.OneDeep.Block008
public import DiskCovering.N30.Lower.B16.OneDeep.Block009
public import DiskCovering.N30.Lower.B16.OneDeep.Block010
public import DiskCovering.N30.Lower.B16.OneDeep.Block011
public import DiskCovering.N30.Lower.B16.OneDeep.Block012
meta import DiskCovering.N30.Lower.B16.OneDeep.Block000
meta import DiskCovering.N30.Lower.B16.OneDeep.Block001
meta import DiskCovering.N30.Lower.B16.OneDeep.Block002
meta import DiskCovering.N30.Lower.B16.OneDeep.Block003
meta import DiskCovering.N30.Lower.B16.OneDeep.Block004
meta import DiskCovering.N30.Lower.B16.OneDeep.Block005
meta import DiskCovering.N30.Lower.B16.OneDeep.Block006
meta import DiskCovering.N30.Lower.B16.OneDeep.Block007
meta import DiskCovering.N30.Lower.B16.OneDeep.Block008
meta import DiskCovering.N30.Lower.B16.OneDeep.Block009
meta import DiskCovering.N30.Lower.B16.OneDeep.Block010
meta import DiskCovering.N30.Lower.B16.OneDeep.Block011
meta import DiskCovering.N30.Lower.B16.OneDeep.Block012
@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep

theorem profiles {u : ℝ} (hu : 0≤u ∧ u≤1380) : ∃ F : Profile, F.span.Mem u := by
  by_cases h0 : u≤12
  · refine ⟨Block000.result0, ?_⟩
    change ((0:ℤ):ℝ) ≤ u ∧ u ≤ ((12:ℤ):ℝ)
    simpa only [Int.cast_zero, Int.cast_ofNat] using And.intro hu.1 h0
  by_cases h1 : u≤24
  · exact ⟨Block000.result1,show (12:ℝ)≤u ∧ u≤24 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h2 : u≤36
  · exact ⟨Block000.result2,show (24:ℝ)≤u ∧ u≤36 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h3 : u≤48
  · exact ⟨Block001.result0,show (36:ℝ)≤u ∧ u≤48 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h4 : u≤60
  · exact ⟨Block001.result1,show (48:ℝ)≤u ∧ u≤60 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h5 : u≤72
  · exact ⟨Block001.result2,show (60:ℝ)≤u ∧ u≤72 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h6 : u≤84
  · exact ⟨Block002.result0,show (72:ℝ)≤u ∧ u≤84 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h7 : u≤96
  · exact ⟨Block002.result1,show (84:ℝ)≤u ∧ u≤96 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h8 : u≤108
  · exact ⟨Block002.result2,show (96:ℝ)≤u ∧ u≤108 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h9 : u≤120
  · exact ⟨Block003.result0,show (108:ℝ)≤u ∧ u≤120 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h10 : u≤132
  · exact ⟨Block003.result1,show (120:ℝ)≤u ∧ u≤132 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h11 : u≤143
  · exact ⟨Block003.result2,show (132:ℝ)≤u ∧ u≤143 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h12 : u≤154
  · exact ⟨Block004.result0,show (143:ℝ)≤u ∧ u≤154 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h13 : u≤165
  · exact ⟨Block004.result1,show (154:ℝ)≤u ∧ u≤165 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h14 : u≤176
  · exact ⟨Block004.result2,show (165:ℝ)≤u ∧ u≤176 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h15 : u≤198
  · exact ⟨Block005.result0,show (176:ℝ)≤u ∧ u≤198 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h16 : u≤220
  · exact ⟨Block005.result1,show (198:ℝ)≤u ∧ u≤220 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h17 : u≤242
  · exact ⟨Block005.result2,show (220:ℝ)≤u ∧ u≤242 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h18 : u≤264
  · exact ⟨Block006.result0,show (242:ℝ)≤u ∧ u≤264 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h19 : u≤294
  · exact ⟨Block006.result1,show (264:ℝ)≤u ∧ u≤294 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h20 : u≤324
  · exact ⟨Block006.result2,show (294:ℝ)≤u ∧ u≤324 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h21 : u≤354
  · exact ⟨Block007.result0,show (324:ℝ)≤u ∧ u≤354 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h22 : u≤384
  · exact ⟨Block007.result1,show (354:ℝ)≤u ∧ u≤384 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h23 : u≤414
  · exact ⟨Block007.result2,show (384:ℝ)≤u ∧ u≤414 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h24 : u≤444
  · exact ⟨Block008.result0,show (414:ℝ)≤u ∧ u≤444 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h25 : u≤504
  · exact ⟨Block008.result1,show (444:ℝ)≤u ∧ u≤504 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h26 : u≤564
  · exact ⟨Block008.result2,show (504:ℝ)≤u ∧ u≤564 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h27 : u≤624
  · exact ⟨Block009.result0,show (564:ℝ)≤u ∧ u≤624 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h28 : u≤684
  · exact ⟨Block009.result1,show (624:ℝ)≤u ∧ u≤684 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h29 : u≤744
  · exact ⟨Block009.result2,show (684:ℝ)≤u ∧ u≤744 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h30 : u≤824
  · exact ⟨Block010.result0,show (744:ℝ)≤u ∧ u≤824 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h31 : u≤904
  · exact ⟨Block010.result1,show (824:ℝ)≤u ∧ u≤904 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h32 : u≤984
  · exact ⟨Block010.result2,show (904:ℝ)≤u ∧ u≤984 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h33 : u≤1064
  · exact ⟨Block011.result0,show (984:ℝ)≤u ∧ u≤1064 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h34 : u≤1164
  · exact ⟨Block011.result1,show (1064:ℝ)≤u ∧ u≤1164 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h35 : u≤1264
  · exact ⟨Block011.result2,show (1164:ℝ)≤u ∧ u≤1264 by constructor <;> linarith [hu.1,hu.2]⟩
  by_cases h36 : u≤1364
  · exact ⟨Block012.result0,show (1264:ℝ)≤u ∧ u≤1364 by constructor <;> linarith [hu.1,hu.2]⟩
  exact ⟨Block012.result1,show (1364:ℝ)≤u ∧ u≤1380 by constructor <;> linarith [hu.1,hu.2]⟩

end DiskCovering.N30.Lower.B16.OneDeep
