module

public import DiskCovering.N26.Lower.B15.K9.Dispatch.Data
public import DiskCovering.N26.Lower.B15.RimLast.ChartPathData
public import DiskCovering.N26.Lower.Minimality.SignedFan
meta import DiskCovering.N26.Lower.B15.K9.Dispatch.Data
meta import DiskCovering.N26.Lower.B15.RimLast.ChartPathData
meta import DiskCovering.N26.Lower.Minimality.SignedFan

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K9.Dispatch.Residual.B15NineDispatch
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles

noncomputable section

/-- The selected cut belongs to the same physical ring. A surviving name includes
an explicit orientation and a placement of every outer face, including any ear. -/
theorem original {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (nine : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center) :
    ∃ (cut : Fin A.rim.size) (f : Fan) (pl : Minimality.PhysicalChart.Placement), f∈remaining ∧
      Minimality.FanDomain.fans D A hb full cut=rebase f pl ∧
      Minimality.PhysicalChart.fits 9 pl (Minimality.FanAddress.outside (Minimality.FanDomain.fans D A hb full cut)) (Minimality.FanAddress.outside f)=true := by
  let b : Fin A.rim.size := ⟨0,by omega⟩
  obtain ⟨j,p,_,hp,k,mode,same⟩ := Minimality.NineAttached.residual_price D A hm hb cap nine b
  let cut := Minimality.FullRim.sector A b j
  let fan := Minimality.FanDomain.fans D A hb full cut
  have inMode : p.spec.chart.word∈modeWords := List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true ⟨k,mode⟩⟩,rfl⟩
  have inSheet : p.spec.chart.word∈sheets.map Sheet.word := by
    simpa using List.all_eq_true.mp domain_checked _ inMode
  obtain ⟨s,hs,word⟩ := List.mem_map.mp inSheet
  have hf : fan∈Minimality.FanRefinements.refinements s.word := by
    rw [word,same]
    exact Minimality.FanRefinements.contains D A hb full cap hm cut
  obtain ⟨⟨kind,h⟩,paid⟩ := route_of_mem remaining (List.all_eq_true.mp sheets_checked s hs) hf
  cases kind with
  | surface =>
    change Minimality.FanSheets.paid 9 fan h=true at paid
    cases eq : Minimality.FanSheets.deck[h.index]? with
    | none => simp [Minimality.FanSheets.paid,eq] at paid
    | some q =>
      have mem : q∈DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.physicalFaces := by
        simpa only [Minimality.FanSheets.deck,List.mem_toArray] using Array.mem_of_getElem? eq
      have fit : Minimality.PhysicalChart.fits A.rim.size h.placement (Minimality.FanAddress.outside fan) q=true := by
        simpa only [nine,Minimality.FanSheets.paid,eq] using paid
      exact (Minimality.FanTransport.excludes D A hb cut full cap hm (by omega) h.placement q mem fit).elim
  | rim =>
    cases eq : RimLast.Residual.B15RimLast.catalog.toArray[h.index]? with
    | none => simp [Route.check,eq] at paid
    | some q =>
      have mem : q∈RimLast.Residual.B15RimLast.catalog := List.mem_toArray.mp (Array.mem_of_getElem? eq)
      have fit : Minimality.PhysicalChart.fits A.rim.size h.placement (Minimality.FanAddress.outside fan) q.faces=true := by
        simpa only [nine,Route.check,eq] using paid
      exact (RimLast.Residual.B15RimLast.absent D A hm hb cap nine full cut q mem h.placement fit).elim
  | remaining =>
    cases eq : remaining.toArray[h.index]? with
    | none => simp [Route.check,eq] at paid
    | some f =>
      refine ⟨cut,f,h.placement,List.mem_toArray.mp (Array.mem_of_getElem? eq),?_⟩
      have pair := Bool.and_eq_true_iff.mp (by simpa only [Route.check,eq] using paid :
        (decide (fan=rebase f h.placement) &&
          Minimality.PhysicalChart.fits 9 h.placement (Minimality.FanAddress.outside fan) (Minimality.FanAddress.outside f))=true)
      exact ⟨of_decide_eq_true pair.1,pair.2⟩

def openFans := remaining.filter fun f => decide (Minimality.FanRefinements.capCount f=0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem capped_dispatch :
    remaining.all (fun f => decide (Minimality.FanRefinements.capCount f=0) || RimLast.Residual.B15RimLast.ChartPath.words.contains f)=true := by
  native_decide

theorem openFans_count : openFans.length=12 := by decide +kernel

private theorem rotate_fans {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center) (b : Fin A.rim.size) (j : Nat) :
    (Minimality.FanDomain.fans D A hb full b).rotate j=Minimality.FanDomain.fans D A hb full (Minimality.FullRim.sector A b j) := by
  apply List.ext_getElem
  · simp [Minimality.FanDomain.fans]
  · intro i h₁ h₂
    rw [List.getElem_rotate]
    simp only [Minimality.FanDomain.fans,List.length_ofFn,List.getElem_ofFn]
    apply congrArg (Minimality.FanDomain.steps D A hb full)
    apply Fin.ext
    simp only [Minimality.FullRim.sector,finRotate_iterate_val,Nat.add_mod_mod,Nat.mod_add_mod]
    rw [Nat.add_assoc,Nat.add_comm j i]

theorem based_of_rebase {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center) (cut : Fin A.rim.size)
    (f : Fan) (pl : Minimality.PhysicalChart.Placement) (same : Minimality.FanDomain.fans D A hb full cut=rebase f pl) :
    ∃ j,Minimality.SignedFan.realFan D A hb full=(oriented f pl.reverse).rotate j := by
  let move := A.rim.size-cut.val
  have base : Minimality.FullRim.sector A cut move=Minimality.SignedFan.base D A := by
    apply Fin.ext
    change ((finRotate A.rim.size)^[move] cut).val=0
    rw [finRotate_iterate_val]
    have h := cut.isLt
    dsimp [move]
    rw [show cut.val+(A.rim.size-cut.val)=A.rim.size by omega,Nat.mod_self]
  refine ⟨offset f pl+move,?_⟩
  change Minimality.FanDomain.fans D A hb full (Minimality.SignedFan.base D A)=_
  rw [←base,←rotate_fans D A hb full cut move,same,rebase,List.rotate_rotate]

/-- The eleven-site filling and the exterior now use the same positive shell numbering. -/
theorem original_uncapped {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (nine : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center) :
    ∃ (f : Fan) (rev : Bool) (j : Nat), f∈openFans ∧
      Minimality.SignedFan.realFan D A hb full=(oriented f rev).rotate j := by
  obtain ⟨cut,f,pl,listed,same,fit⟩ := original D A hm hb cap nine full
  have domain := Bool.or_eq_true_iff.mp (List.all_eq_true.mp capped_dispatch f listed)
  rcases domain with zero | cyclic
  · obtain ⟨j,based⟩ := based_of_rebase D A hb full cut f pl same
    exact ⟨f,pl.reverse,j,List.mem_filter.mpr ⟨listed,zero⟩,based⟩
  · have mem := List.contains_iff_mem.mp cyclic
    exact (RimLast.Residual.B15RimLast.ChartPath.absent D A hb full cut cap (by omega) mem pl
      (by simpa only [nine] using fit)).elim

end
end DiskCovering.N26.Lower.B15.K9.Dispatch.Residual.B15NineDispatch
