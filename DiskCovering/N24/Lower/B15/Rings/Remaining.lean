module

public import DiskCovering.N24.Lower.B15.Circle.RemainingTypes
public import DiskCovering.N24.Lower.B15.Stride.Exclusion
public import DiskCovering.N24.Lower.B15.Rings.Phase.Exclusion
meta import DiskCovering.N24.Lower.B15.Circle.RemainingTypes
meta import DiskCovering.N24.Lower.B15.Stride.Exclusion
meta import DiskCovering.N24.Lower.B15.Rings.Phase.Exclusion

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.SupportCircle DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue
open DiskCovering.N24.Lower.B15.Rings.Layout
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)

def StrideCase (g : Core) (a : Action) : Prop :=
  ∃ (c : Action) (i : ℕ),pattern g c=pattern g 0 ∧
    LayoutData.Layout.Data.stride[i]?=some (g.val*390625+digits 5 (DiskCovering.N24.Lower.B15.Stride.widthAt D C H (UniformPrice.compose a c)))

def Remaining : Prop :=
  ∃ (L : Labels D C) (g : Core) (a : Action),
    (family D C L).image vertices=pattern g a ∧
    StrideCase D C H g a

theorem from_cover (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24)
    (below : D.rho<radius) : Remaining D C H := by
  obtain ⟨L,g,a,classification,alternatives,_,_,_,_,_,_,_,_,_,listed,_⟩ :=
    actual_remaining_types D C H hr hb hm
  rcases alternatives below with ⟨b,r,pres,core,profile,scheduled⟩|ph
  · let a':=UniformPrice.compose a b
    have c' : (family D C L).image vertices=pattern g a' := by
      rw [UniformPrice.invariant g a b pres];exact classification
    have count:=ActualLayouts.guard_count D C H a' hr hb hm
    rcases (show guardCount r.profile=6 ∨
      (r.core.val∈([16,17,18,19,20,23,25]:List ℕ) ∧ (guardCount r.profile=7 ∨ guardCount r.profile=8)) ∨
      (r.core.val∈([26,31,32,33,35]:List ℕ) ∧ guardCount r.profile=8) ∨
      ∃ (c : Action) (i : ℕ),pattern r.core c=pattern r.core 0 ∧
        LayoutData.Layout.Data.stride[i]?=some (r.core.val*390625+strideWord c r.profile) from scheduled) with six|basic|radial|stride
    · rw [profile,count] at six
      have z : g∈remainingTypes 6:=by simpa only [six] using listed
      simp only [remainingTypes,List.not_mem_nil] at z
    · rw [core,profile,count] at basic
      have no : ∀ (k : Fin 9) (g : Core),g∈remainingTypes k.val → (k.val=7 ∨ k.val=8) →
          g.val∉([16,17,18,19,20,23,25]:List ℕ) := by native_decide
      obtain ⟨ids,cases⟩:=basic
      have klt : (used D C.rim).card<9 := by rcases cases with h|h <;> omega
      exact False.elim (no ⟨_,klt⟩ g listed cases ids)
    · rw [core,profile,count] at radial
      obtain ⟨ids,eight⟩:=radial
      have none : ∀ g : Core,g∈remainingTypes 8 → g.val∉([26,31,32,33,35]:List ℕ) := by native_decide
      rw [eight] at listed
      exact False.elim (none g listed ids)
    · rw [core,profile] at stride
      obtain ⟨t,j,keep,key⟩:=stride
      rw [DiskCovering.N24.Lower.B15.Stride.read_steps D C H hr hb hm a' t] at key
      exact ⟨L,g,a',c',⟨t,j,keep,key⟩⟩
  · exact False.elim (Phase.no_phase (D.rho_lt.le.trans hr) ph)

include C H in
theorem excluded (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24)
    (below : D.rho<radius) : False := by
  obtain ⟨L,g,a,core,t,j,keep,entry⟩:=from_cover D C H hr hb hm below
  have classified : (family D C L).image vertices=pattern g (UniformPrice.compose a t) :=
    core.trans (UniformPrice.invariant g a t keep).symm
  exact DiskCovering.N24.Lower.B15.Stride.excluded D C H hr hb L g _ classified entry

end
end DiskCovering.N24.Lower.B15.Rings
