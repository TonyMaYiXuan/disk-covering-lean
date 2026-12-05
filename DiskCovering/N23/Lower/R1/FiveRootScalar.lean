module

public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case00
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case01
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case02
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case03
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case04
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case05
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case06
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case07
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case08
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case09
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case10
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case11
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case12
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case13
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case14
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case15
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case16
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case17
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case18
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case19
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case20
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case21
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case22
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case23
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case24
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case25
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case26
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case27
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case28
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case29
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case30
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case31
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case32
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case33
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case34
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case35
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case36
public import DiskCovering.N23.Lower.R1.FiveRootPeaks.Bounds.Case37

@[expose] public section

/-! The complete fixed five-root shared-patch scalar bound. The 38
original shallow-radius intervals cover [1,3/2]; all their polynomial,
value, maximum, and endpoint-monotonicity proofs are consumed below. -/
namespace DiskCovering.N23.R1.FiveRootScalar
open FiveRootPeakSource FiveRootIntervalSound FiveRootPeaks
noncomputable section

theorem shared_patch_scalar_lt {s t u : ℝ}
    (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) (s+2))
    (hu : u ∈ Set.Icc (lowerEndpoint : ℝ)
      (Real.sqrt ((comparisonScale : ℝ)^2-1))) :
    (constantPrice : ℝ)+near s t+far s u < 99984/100000 := by
  have hlo00 : (Case00.shallowLo : ℝ) ≤ s := by
    simpa only [Case00.shallowLo,Rat.cast_one] using hs.1
  by_cases hhi00 : s ≤ (Case00.shallowHi : ℝ)
  · exact Case00.shared_radius_bound ⟨hlo00,hhi00⟩ ht hu
  have hlo01 : (Case01.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi00).le
  by_cases hhi01 : s ≤ (Case01.shallowHi : ℝ)
  · exact Case01.shared_radius_bound ⟨hlo01,hhi01⟩ ht hu
  have hlo02 : (Case02.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi01).le
  by_cases hhi02 : s ≤ (Case02.shallowHi : ℝ)
  · exact Case02.shared_radius_bound ⟨hlo02,hhi02⟩ ht hu
  have hlo03 : (Case03.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi02).le
  by_cases hhi03 : s ≤ (Case03.shallowHi : ℝ)
  · exact Case03.shared_radius_bound ⟨hlo03,hhi03⟩ ht hu
  have hlo04 : (Case04.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi03).le
  by_cases hhi04 : s ≤ (Case04.shallowHi : ℝ)
  · exact Case04.shared_radius_bound ⟨hlo04,hhi04⟩ ht hu
  have hlo05 : (Case05.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi04).le
  by_cases hhi05 : s ≤ (Case05.shallowHi : ℝ)
  · exact Case05.shared_radius_bound ⟨hlo05,hhi05⟩ ht hu
  have hlo06 : (Case06.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi05).le
  by_cases hhi06 : s ≤ (Case06.shallowHi : ℝ)
  · exact Case06.shared_radius_bound ⟨hlo06,hhi06⟩ ht hu
  have hlo07 : (Case07.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi06).le
  by_cases hhi07 : s ≤ (Case07.shallowHi : ℝ)
  · exact Case07.shared_radius_bound ⟨hlo07,hhi07⟩ ht hu
  have hlo08 : (Case08.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi07).le
  by_cases hhi08 : s ≤ (Case08.shallowHi : ℝ)
  · exact Case08.shared_radius_bound ⟨hlo08,hhi08⟩ ht hu
  have hlo09 : (Case09.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi08).le
  by_cases hhi09 : s ≤ (Case09.shallowHi : ℝ)
  · exact Case09.shared_radius_bound ⟨hlo09,hhi09⟩ ht hu
  have hlo10 : (Case10.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi09).le
  by_cases hhi10 : s ≤ (Case10.shallowHi : ℝ)
  · exact Case10.shared_radius_bound ⟨hlo10,hhi10⟩ ht hu
  have hlo11 : (Case11.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi10).le
  by_cases hhi11 : s ≤ (Case11.shallowHi : ℝ)
  · exact Case11.shared_radius_bound ⟨hlo11,hhi11⟩ ht hu
  have hlo12 : (Case12.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi11).le
  by_cases hhi12 : s ≤ (Case12.shallowHi : ℝ)
  · exact Case12.shared_radius_bound ⟨hlo12,hhi12⟩ ht hu
  have hlo13 : (Case13.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi12).le
  by_cases hhi13 : s ≤ (Case13.shallowHi : ℝ)
  · exact Case13.shared_radius_bound ⟨hlo13,hhi13⟩ ht hu
  have hlo14 : (Case14.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi13).le
  by_cases hhi14 : s ≤ (Case14.shallowHi : ℝ)
  · exact Case14.shared_radius_bound ⟨hlo14,hhi14⟩ ht hu
  have hlo15 : (Case15.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi14).le
  by_cases hhi15 : s ≤ (Case15.shallowHi : ℝ)
  · exact Case15.shared_radius_bound ⟨hlo15,hhi15⟩ ht hu
  have hlo16 : (Case16.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi15).le
  by_cases hhi16 : s ≤ (Case16.shallowHi : ℝ)
  · exact Case16.shared_radius_bound ⟨hlo16,hhi16⟩ ht hu
  have hlo17 : (Case17.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi16).le
  by_cases hhi17 : s ≤ (Case17.shallowHi : ℝ)
  · exact Case17.shared_radius_bound ⟨hlo17,hhi17⟩ ht hu
  have hlo18 : (Case18.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi17).le
  by_cases hhi18 : s ≤ (Case18.shallowHi : ℝ)
  · exact Case18.shared_radius_bound ⟨hlo18,hhi18⟩ ht hu
  have hlo19 : (Case19.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi18).le
  by_cases hhi19 : s ≤ (Case19.shallowHi : ℝ)
  · exact Case19.shared_radius_bound ⟨hlo19,hhi19⟩ ht hu
  have hlo20 : (Case20.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi19).le
  by_cases hhi20 : s ≤ (Case20.shallowHi : ℝ)
  · exact Case20.shared_radius_bound ⟨hlo20,hhi20⟩ ht hu
  have hlo21 : (Case21.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi20).le
  by_cases hhi21 : s ≤ (Case21.shallowHi : ℝ)
  · exact Case21.shared_radius_bound ⟨hlo21,hhi21⟩ ht hu
  have hlo22 : (Case22.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi21).le
  by_cases hhi22 : s ≤ (Case22.shallowHi : ℝ)
  · exact Case22.shared_radius_bound ⟨hlo22,hhi22⟩ ht hu
  have hlo23 : (Case23.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi22).le
  by_cases hhi23 : s ≤ (Case23.shallowHi : ℝ)
  · exact Case23.shared_radius_bound ⟨hlo23,hhi23⟩ ht hu
  have hlo24 : (Case24.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi23).le
  by_cases hhi24 : s ≤ (Case24.shallowHi : ℝ)
  · exact Case24.shared_radius_bound ⟨hlo24,hhi24⟩ ht hu
  have hlo25 : (Case25.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi24).le
  by_cases hhi25 : s ≤ (Case25.shallowHi : ℝ)
  · exact Case25.shared_radius_bound ⟨hlo25,hhi25⟩ ht hu
  have hlo26 : (Case26.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi25).le
  by_cases hhi26 : s ≤ (Case26.shallowHi : ℝ)
  · exact Case26.shared_radius_bound ⟨hlo26,hhi26⟩ ht hu
  have hlo27 : (Case27.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi26).le
  by_cases hhi27 : s ≤ (Case27.shallowHi : ℝ)
  · exact Case27.shared_radius_bound ⟨hlo27,hhi27⟩ ht hu
  have hlo28 : (Case28.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi27).le
  by_cases hhi28 : s ≤ (Case28.shallowHi : ℝ)
  · exact Case28.shared_radius_bound ⟨hlo28,hhi28⟩ ht hu
  have hlo29 : (Case29.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi28).le
  by_cases hhi29 : s ≤ (Case29.shallowHi : ℝ)
  · exact Case29.shared_radius_bound ⟨hlo29,hhi29⟩ ht hu
  have hlo30 : (Case30.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi29).le
  by_cases hhi30 : s ≤ (Case30.shallowHi : ℝ)
  · exact Case30.shared_radius_bound ⟨hlo30,hhi30⟩ ht hu
  have hlo31 : (Case31.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi30).le
  by_cases hhi31 : s ≤ (Case31.shallowHi : ℝ)
  · exact Case31.shared_radius_bound ⟨hlo31,hhi31⟩ ht hu
  have hlo32 : (Case32.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi31).le
  by_cases hhi32 : s ≤ (Case32.shallowHi : ℝ)
  · exact Case32.shared_radius_bound ⟨hlo32,hhi32⟩ ht hu
  have hlo33 : (Case33.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi32).le
  by_cases hhi33 : s ≤ (Case33.shallowHi : ℝ)
  · exact Case33.shared_radius_bound ⟨hlo33,hhi33⟩ ht hu
  have hlo34 : (Case34.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi33).le
  by_cases hhi34 : s ≤ (Case34.shallowHi : ℝ)
  · exact Case34.shared_radius_bound ⟨hlo34,hhi34⟩ ht hu
  have hlo35 : (Case35.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi34).le
  by_cases hhi35 : s ≤ (Case35.shallowHi : ℝ)
  · exact Case35.shared_radius_bound ⟨hlo35,hhi35⟩ ht hu
  have hlo36 : (Case36.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi35).le
  by_cases hhi36 : s ≤ (Case36.shallowHi : ℝ)
  · exact Case36.shared_radius_bound ⟨hlo36,hhi36⟩ ht hu
  have hlo37 : (Case37.shallowLo : ℝ) ≤ s := (lt_of_not_ge hhi36).le
  have hhi37 : s ≤ (Case37.shallowHi : ℝ) := by
    simpa only [Case37.shallowHi,Rat.cast_div,Rat.cast_ofNat] using hs.2
  exact Case37.shared_radius_bound ⟨hlo37,hhi37⟩ ht hu

end
end DiskCovering.N23.R1.FiveRootScalar
