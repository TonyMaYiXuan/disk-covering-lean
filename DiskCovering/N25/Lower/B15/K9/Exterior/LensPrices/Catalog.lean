module

public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block000
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block001
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block002
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block003
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block004
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block005
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block006
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block007
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Block008

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.NineExterior

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

theorem checked (k : Fin 9) : (entry k).check=true := by
  fin_cases k
  · exact Block000.actual_check
  · exact Block001.actual_check
  · exact Block002.actual_check
  · exact Block003.actual_check
  · exact Block004.actual_check
  · exact Block005.actual_check
  · exact Block006.actual_check
  · exact Block007.actual_check
  · exact Block008.actual_check

theorem limit_of (k : Fin 9) {a g : ℝ}
    (phys : a∈DiskCovering.Energy.SupportCapacity.physicalDomain Residual.Capacity.upper)
    (hg : g≤DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a/2) :
    ((entry k).arcPrice:ℝ)*a+((entry k).turnPrice:ℝ)*g≤((entry k).limit:ℝ) := by
  have box : 0≤a ∧ a≤768676/10000000 :=
    ⟨phys.1,phys.2.trans (by have h := Residual.CentralSevenCapacity.maxArc_le; norm_num [Residual.CapacityWheel.arcCap,Classification.AngularCaps.cap] at h ⊢; exact h)⟩
  fin_cases k
  · change (((33/10) : ℚ):ℝ)*a+((1 : ℚ):ℝ)*g≤(((15424871/50000000) : ℚ):ℝ)
    have t7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 7 phys
    push_cast at t7 ⊢
    linarith only [hg,box.1,box.2,t7]
  · change (((17/10) : ℚ):ℝ)*a+((3 : ℚ):ℝ)*g≤(((1516503/5000000) : ℚ):ℝ)
    have t4 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((96421/500000) : ℚ):ℝ)-((1 : ℚ):ℝ)*a := CatalogPlacement.envelope_line 4 phys
    have t5 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((7123/31250) : ℚ):ℝ)-(((3/2) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 5 phys
    push_cast at t4 t5 ⊢
    linarith only [hg,box.1,box.2,t4,t5]
  · change (((17/10) : ℚ):ℝ)*a+((4 : ℚ):ℝ)*g≤(((18360929/50000000) : ℚ):ℝ)
    have t3 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((171299/1000000) : ℚ):ℝ)-(((13/20) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 3 phys
    have t4 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((96421/500000) : ℚ):ℝ)-((1 : ℚ):ℝ)*a := CatalogPlacement.envelope_line 4 phys
    push_cast at t3 t4 ⊢
    linarith only [hg,box.1,box.2,t3,t4]
  · change (((17/10) : ℚ):ℝ)*a+((1 : ℚ):ℝ)*g≤(((9275463/50000000) : ℚ):ℝ)
    have t7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 7 phys
    push_cast at t7 ⊢
    linarith only [hg,box.1,box.2,t7]
  · change (((5/2) : ℚ):ℝ)*a+(((11/5) : ℚ):ℝ)*g≤(((980863/3125000) : ℚ):ℝ)
    have t6 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((69957/250000) : ℚ):ℝ)-(((11/5) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 6 phys
    have t7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 7 phys
    push_cast at t6 t7 ⊢
    linarith only [hg,box.1,box.2,t6,t7]
  · change (((17/10) : ℚ):ℝ)*a+(((1/2) : ℚ):ℝ)*g≤(((15809209/100000000) : ℚ):ℝ)
    have t7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 7 phys
    push_cast at t7 ⊢
    linarith only [hg,box.1,box.2,t7]
  · change ((1 : ℚ):ℝ)*a+(((8/5) : ℚ):ℝ)*g≤(((210389/1250000) : ℚ):ℝ)
    have t4 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((96421/500000) : ℚ):ℝ)-((1 : ℚ):ℝ)*a := CatalogPlacement.envelope_line 4 phys
    have t5 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((7123/31250) : ℚ):ℝ)-(((3/2) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 5 phys
    push_cast at t4 t5 ⊢
    linarith only [hg,box.1,box.2,t4,t5]
  · change (((9/2) : ℚ):ℝ)*a+((1 : ℚ):ℝ)*g≤(((20036927/50000000) : ℚ):ℝ)
    have t7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 7 phys
    push_cast at t7 ⊢
    linarith only [hg,box.1,box.2,t7]
  · change (((9/2) : ℚ):ℝ)*a+(((1/2) : ℚ):ℝ)*g≤(((37332137/100000000) : ℚ):ℝ)
    have t7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a≤(((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := CatalogPlacement.envelope_line 7 phys
    push_cast at t7 ⊢
    linarith only [hg,box.1,box.2,t7]

end DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.NineExterior
