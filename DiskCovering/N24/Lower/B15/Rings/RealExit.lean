module

public import DiskCovering.N24.Lower.B15.Rings.ActualLayouts
public import DiskCovering.N24.Lower.B15.Rings.UniformPrice
public import DiskCovering.N24.Lower.B15.Rings.LayoutExit

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Layout
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle Circle.CoreCatalogue Circle.CoreLabels DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Rings.ActualClock DiskCovering.N24.Lower.B15.Rings.OriginalMesh
open scoped BigOperators Classical

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)

/-- All scalar and footprint debits are realized on their original placed core.
Only a scheduled radial or stride case, or a placed phase graph, can remain. -/
theorem actual (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) (below : D.rho<radius)
    (L : Labels D C) (g : Core) (a : Action) (member : g∈coreIds)
    (classified : (family D C L).image vertices=pattern g a) :
    (∃ (b : Action) (r : LayoutRow),pattern g b=pattern g 0 ∧ r.core=g ∧
      r.profile=DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H (DiskCovering.N24.Lower.B15.Rings.UniformPrice.compose a b) ∧ Scheduled r) ∨ ActualPhase (D:=D) (hb:=hb) := by
  obtain ⟨e,tf,ts,yf,ys,legal⟩:=DiskCovering.N24.Lower.B15.Rings.Admissible.actual D C H hb a hm hr L g classified
  obtain ⟨b,⟨key,tag⟩,pres,found⟩:=route_of_checked (DiskCovering.N24.Lower.B15.Rings.Shadows.coverage g member e) tf ts yf ys legal
  have same:=selection_profile found
  change key=number _ _ at same
  subst key
  cases tag with
  | some c => exact False.elim (DiskCovering.N24.Lower.B15.Rings.UniformPrice.unpaid D C H hr hb hm L g a classified b pres c found)
  | none =>
    obtain ⟨r,group,prf,record⟩:=zero_row found
    let a':=DiskCovering.N24.Lower.B15.Rings.UniformPrice.compose a b
    let W:=row D C H a'
    have name : r.profile=DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H a' := prf.trans (DiskCovering.N24.Lower.B15.Rings.UniformPrice.profile_comp D C H a b).symm
    have c' : (family D C L).image vertices=pattern r.core a' := by
      rw [group,DiskCovering.N24.Lower.B15.Rings.UniformPrice.invariant g a b pres];exact classified
    obtain ⟨P,sites,deep⟩:=DiskCovering.N24.Lower.B15.Rings.OriginalMesh.realized D C H hb a' L hr r.core c'
    have widths:=DiskCovering.N24.Lower.B15.Rings.Admissible.row_width D C H hb a' hr
    have bounded (j : Fin 8) : (W j).sum≤4 :=
      (widths j).trans_le (DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) _)
    have total : offset W 8=15 := by
      have bridge : offset W 8=(List.ofFn (fun i : Fin 8=>(W i).sum)).sum := by rfl
      rw [bridge,Fin.sum_ofFn]
      simp_rw [show ∀ i,(W i).sum=span D C (order D C H a' i) from widths]
      exact (Equiv.sum_comp (DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a') (span D C)).trans (DiskCovering.N24.Lower.B15.OriginalWord.span_sum D C H hr hb)
    have source:=DiskCovering.N24.Lower.B15.Rings.Footprints.source r.core W P hr total bounded (real_separate C H L r.core a' P sites)
    have earRead (few : (∑ j : Fin 8,earDigit r.profile j.val)≤1) :
        ∃ ear∈placements r.profile,W=strip r.profile ear := by
      rw [name] at few ⊢
      obtain ⟨ear,m,eq⟩:=DiskCovering.N24.Lower.B15.Rings.ActualLayouts.placement D C H a' hr hb hm few
      exact ⟨ear,m,eq.symm⟩
    rcases source_exit r record W P hr below deep source earRead with early|phase
    · exact Or.inl ⟨b,r,pres,group,name,early⟩
    · exact Or.inr phase

end
end DiskCovering.N24.Lower.B15.Rings.Layout
