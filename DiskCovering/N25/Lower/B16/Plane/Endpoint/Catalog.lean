module

public import DiskCovering.N25.Lower.B16.Plane.Endpoint.Block000
public import DiskCovering.N25.Lower.B16.Plane.Endpoint.Block001
public import DiskCovering.N25.Lower.B16.Plane.Endpoint.Block002
public import DiskCovering.N25.Lower.B16.Plane.Endpoint.Block003

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Endpoint

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

theorem checked (k : Fin 4) : (entry k).check=true := by
  fin_cases k
  · exact Block000.actual_check
  · exact Block001.actual_check
  · exact Block002.actual_check
  · exact Block003.actual_check

theorem limit_of (k : Fin 4) {a g : ℝ}
    (phys : a∈DiskCovering.Energy.SupportCapacity.physicalDomain Residual.Capacity.upper)
    (hg : g≤DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a/2) :
    ((entry k).arcPrice:ℝ)*a+((entry k).turnPrice:ℝ)*g≤((entry k).limit:ℝ) := by
  have box : 0≤a ∧ a≤768676/10000000 :=
    ⟨phys.1,phys.2.trans (by have h := Residual.CentralSevenCapacity.maxArc_le; norm_num [Residual.CapacityWheel.arcCap,Classification.AngularCaps.cap] at h ⊢; exact h)⟩
  fin_cases k
  · change (((1/2) : ℚ):ℝ)*a+(((11/5) : ℚ):ℝ)*g≤(((556751/3125000) : ℚ):ℝ)
    have h2 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a ≤ (((80157/500000) : ℚ):ℝ)-(((21/50) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 2 phys
    have h3 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a ≤ (((171299/1000000) : ℚ):ℝ)-(((13/20) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 3 phys
    push_cast at h2 h3 ⊢
    linarith only [hg,box.1,box.2,h2,h3]
  · change (((1/2) : ℚ):ℝ)*a+((3 : ℚ):ℝ)*g≤(((11826541/50000000) : ℚ):ℝ)
    have h1 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a ≤ (((76823/500000) : ℚ):ℝ)-(((1/5) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 1 phys
    have h2 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a ≤ (((80157/500000) : ℚ):ℝ)-(((21/50) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 2 phys
    push_cast at h1 h2 ⊢
    linarith only [hg,box.1,box.2,h1,h2]
  · change (((5/2) : ℚ):ℝ)*a+(((1/2) : ℚ):ℝ)*g≤(((21958617/100000000) : ℚ):ℝ)
    have h7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a ≤ (((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 7 phys
    push_cast at h7 ⊢
    linarith only [hg,box.1,box.2,h7]
  · change (((33/10) : ℚ):ℝ)*a+(((1/2) : ℚ):ℝ)*g≤(((1124321/4000000) : ℚ):ℝ)
    have h7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a ≤ (((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 7 phys
    push_cast at h7 ⊢
    linarith only [hg,box.1,box.2,h7]

end DiskCovering.N25.Lower.B16.Plane.Endpoint
