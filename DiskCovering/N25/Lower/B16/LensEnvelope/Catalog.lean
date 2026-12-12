module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Block000
public import DiskCovering.N25.Lower.B16.LensEnvelope.Block001
public import DiskCovering.N25.Lower.B16.LensEnvelope.Block002
public import DiskCovering.N25.Lower.B16.LensEnvelope.Block003
public import DiskCovering.N25.Lower.B16.LensEnvelope.Block004
public import DiskCovering.N25.Lower.B16.LensEnvelope.Block005
public import DiskCovering.N25.Lower.B16.LensEnvelope.Block006

@[expose] public section

namespace DiskCovering.N25.Lower.B16.LensEnvelope

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

theorem checked (k : Fin 7) : (entry k).check = true := by
  fin_cases k
  · exact Block000.actual_check
  · exact Block001.actual_check
  · exact Block002.actual_check
  · exact Block003.actual_check
  · exact Block004.actual_check
  · exact Block005.actual_check
  · exact Block006.actual_check

/-- Two of the checked F prices suffice for each projection of the same true
arc/halfstep lens. The original cap is used if the extremum lies on its edge. -/
theorem projected_limit_of (k : Fin 7) {a g : ℝ}
    (phys : a∈DiskCovering.Energy.SupportCapacity.physicalDomain Residual.Capacity.upper)
    (hg : g≤DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper a/2) :
    ((entry k).arcPrice:ℝ)*a+((entry k).turnPrice:ℝ)*g≤((entry k).limit:ℝ) := by
  have box : 0≤a ∧ a≤768676/10000000 :=
    ⟨phys.1,phys.2.trans (by have h := Residual.CentralSevenCapacity.maxArc_le; norm_num [Residual.CapacityWheel.arcCap,Classification.AngularCaps.cap] at h ⊢; exact h)⟩
  fin_cases k
  · change ((1 : ℚ):ℝ)*a+(((11/5) : ℚ):ℝ)*g≤(((10298553/50000000) : ℚ):ℝ)
    have h3 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((171299/1000000) : ℚ):ℝ)-(((13/20) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 3 phys
    have h4 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((96421/500000) : ℚ):ℝ)-((1 : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 4 phys
    push_cast at h3 h4 ⊢
    linarith only [hg,box.1,box.2,h3,h4]
  · change ((1 : ℚ):ℝ)*a+((3 : ℚ):ℝ)*g≤(((25848729/100000000) : ℚ):ℝ)
    have h3 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((171299/1000000) : ℚ):ℝ)-(((13/20) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 3 phys
    have h4 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((96421/500000) : ℚ):ℝ)-((1 : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 4 phys
    push_cast at h3 h4 ⊢
    linarith only [hg,box.1,box.2,h3,h4]
  · change ((1 : ℚ):ℝ)*a+((4 : ℚ):ℝ)*g≤(((16413487/50000000) : ℚ):ℝ)
    have h2 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((80157/500000) : ℚ):ℝ)-(((21/50) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 2 phys
    have h3 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((171299/1000000) : ℚ):ℝ)-(((13/20) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 3 phys
    push_cast at h2 h3 ⊢
    linarith only [hg,box.1,box.2,h2,h3]
  · change (((17/10) : ℚ):ℝ)*a+(((8/5) : ℚ):ℝ)*g≤(((5485363/25000000) : ℚ):ℝ)
    have h5 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((7123/31250) : ℚ):ℝ)-(((3/2) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 5 phys
    have h6 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((69957/250000) : ℚ):ℝ)-(((11/5) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 6 phys
    push_cast at h5 h6 ⊢
    linarith only [hg,box.1,box.2,h5,h6]
  · change (((17/10) : ℚ):ℝ)*a+(((11/5) : ℚ):ℝ)*g≤(((12721809/50000000) : ℚ):ℝ)
    have h5 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((7123/31250) : ℚ):ℝ)-(((3/2) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 5 phys
    have h6 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((69957/250000) : ℚ):ℝ)-(((11/5) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 6 phys
    push_cast at h5 h6 ⊢
    linarith only [hg,box.1,box.2,h5,h6]
  · change (((5/2) : ℚ):ℝ)*a+((1 : ℚ):ℝ)*g≤(((12350167/50000000) : ℚ):ℝ)
    have h7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 7 phys
    push_cast at h7 ⊢
    linarith only [hg,box.1,box.2,h7]
  · change (((5/2) : ℚ):ℝ)*a+(((8/5) : ℚ):ℝ)*g≤(((13998349/50000000) : ℚ):ℝ)
    have h6 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((69957/250000) : ℚ):ℝ)-(((11/5) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 6 phys
    have h7 : DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (a) ≤
        (((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 7 phys
    push_cast at h6 h7 ⊢
    linarith only [hg,box.1,box.2,h6,h7]

theorem projected_limit {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (k : Fin 7) (i : Fin 8) {g : ℝ}
    (hg : g≤DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper (P.arc i)/2) :
    ((entry k).arcPrice:ℝ)*P.arc i+((entry k).turnPrice:ℝ)*g≤((entry k).limit:ℝ) :=
  projected_limit_of k (P.arc_physical i) hg

theorem endpoint_price {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (k : Fin 7) (i : Fin 8) (side : Bool) :
    Real.arcsin (1/P.endpointRadius i)/Real.pi≤((entry k).upper:ℝ)-
      (((entry k).arcPrice:ℝ)*P.arc (Classification.B16CandidateSource.CatalogPlacement.incident i side)+
       ((entry k).turnPrice:ℝ)*|P.endpointHalf i side|) := by
  obtain ⟨hp,hl,hs,hF,hg⟩ := P.endpoint_facts i side
  exact (entry k).sound (checked k) hp (by rw [abs_abs]; norm_num [B]; exact hg) hl hs (abs_nonneg _)
    (projected_limit P k _ hF)

theorem ear_price {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (k : Fin 7) (i : Fin 8) (he : P.Ear i) (l r : Bool) :
    let j := nextShell (nextShell i)
    P.earPath i+((entry k).arcPrice:ℝ)/2*
      (P.arc (Classification.B16CandidateSource.CatalogPlacement.incident i l)+P.arc (Classification.B16CandidateSource.CatalogPlacement.incident j r))+
      ((entry k).turnPrice:ℝ)/2*(P.endpointHalf i l+P.endpointHalf j r) ≤ ((entry k).upper:ℝ) := by
  let j := nextShell (nextShell i)
  have h := (le_abs_self _).trans (P.ear_endpoint_turn i he)
  have first := endpoint_price P k i l
  have last := endpoint_price P k j r
  have pos : (0:ℝ)≤((entry k).turnPrice:ℝ) := by
    have chk := checked k
    simp only [Source.check,Bool.and_eq_true] at chk
    exact_mod_cast (of_decide_eq_true chk.1).2.1
  have a := mul_le_mul_of_nonneg_left (le_abs_self (P.endpointHalf i l)) pos
  have b := mul_le_mul_of_nonneg_left (le_abs_self (P.endpointHalf j r)) pos
  nlinarith only [h,first,last,a,b]

end DiskCovering.N25.Lower.B16.LensEnvelope
