module

public import DiskCovering.N16.Lower.Classification.FanSourceExit
public import DiskCovering.N16.Lower.Classification.TwoCoreB11FanDomain
public import DiskCovering.N16.Lower.Classification.TwoCoreB12Source

@[expose] public section

/-! The two actual core sizes discharge the positive-fan source obligation. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root DiskCovering.N16.Residual.Forest

open DiskCovering DiskCovering.N16

theorem fanSource : FanSourceGoal := by
  intro ρ s
  rcases s.counts with ⟨h,_⟩ | ⟨h,_⟩
  · obtain ⟨key,source,start,hmem,hboundary,hstart,hanchor,hrods⟩ :=
      b11_fan_source ρ s h
    exact ⟨key,source,start,false,hmem,hboundary,hstart,hanchor,hrods,
      retained_fan_models_of_boundary11 key (hboundary.trans h)⟩
  · obtain ⟨key,source,start,hmem,hboundary,hstart,hanchor,hrods,hretained⟩ :=
      b12_fan_source ρ s h
    exact ⟨key,source,start,false,hmem,hboundary,hstart,hanchor,hrods,hretained⟩

end DiskCovering.N16.Classification
