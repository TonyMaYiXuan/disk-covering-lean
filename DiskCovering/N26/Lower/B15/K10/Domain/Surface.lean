module

public import DiskCovering.N26.Lower.B15.K10.Domain.SurfaceData

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi Classification.ActualCentral DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount K9.Dispatch.Residual.B15NineDispatch

noncomputable section

theorem real_ear {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center) (b : Fin A.rim.size) (cap : R≤workingUpper)
    (hit : hasEar (Minimality.FanDomain.fans D A hb full b)=true) : ∃ f : D.Face,f.val⊆unitBoundaryCells D.center := by
  obtain ⟨row,hr,skip⟩ := List.any_eq_true.mp hit
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  have has : 2∈Minimality.FanDomain.steps D A hb full (Minimality.FullRim.sector A b i.val) := by
    exact List.contains_iff_mem.mp skip
  obtain ⟨j,two⟩ := List.mem_ofFn.mp has
  obtain ⟨f,hf,_⟩ := Minimality.NineFans.ear D A hb full cap _ j two
  refine ⟨f,?_⟩
  rw [hf]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩

/-- Both the masked cap charge and the short angular paths use the original cut. -/
theorem surface {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (ten : A.rim.size=10)
    (full : originalBlock A.root=interiorSites D.center) :
    ∃ (cut : Fin A.rim.size) (q : Fan) (pl : Minimality.PhysicalChart.Placement), q∈lastFans ∧
      Minimality.FanDomain.fans D A hb full cut=K9.Dispatch.Residual.B15NineDispatch.rebase q pl ∧
      Minimality.PhysicalChart.fits 10 pl (Minimality.FanAddress.outside (Minimality.FanDomain.fans D A hb full cut)) (Minimality.FanAddress.outside q)=true := by
  obtain ⟨cut,hc⟩ := original D A hm hb cap ten (Minimality.SignedFan.base D A)
  let fan := Minimality.FanDomain.fans D A hb full cut
  let w := Minimality.NineRings.word D A hb cut
  obtain ⟨⟨tag,h⟩,paid⟩ := surface_locator surface_checked hc (Minimality.FanRefinements.contains D A hb full cap hm cut)
  rcases tag with _ | n
  · change Minimality.FanSheets.paid 10 fan h=true at paid
    cases eq : Minimality.FanSheets.deck[h.index]? with
    | none => simp [Minimality.FanSheets.paid,eq] at paid
    | some q =>
      have mem : q∈DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.physicalFaces := by
        simpa only [Minimality.FanSheets.deck,List.mem_toArray] using Array.mem_of_getElem? eq
      exact (Minimality.FanTransport.excludes D A hb cut full cap hm (by omega) h.placement q mem
        (by simpa only [Minimality.FanSheets.paid,eq,ten] using paid)).elim
  rcases n with _ | n
  · cases eq : capPackets.toArray[h.index]? with
    | none => simp [Locator.valid,eq] at paid
    | some p =>
      have stored : p∈capPackets := List.mem_toArray.mp (Array.mem_of_getElem? eq)
      obtain ⟨hp,flags⟩ := List.mem_filter.mp stored
      obtain ⟨size,mode⟩ := of_decide_eq_true flags
      have v : (hasEar fan && decide (w.rotate h.owner=p.spec.chart.word))=true := by
        simpa only [Locator.valid,eq] using paid
      obtain ⟨ear,matchWord⟩ := Bool.and_eq_true_iff.mp v
      have within : Priced.Residual.B15Priced.Within D A p.spec :=
        ⟨Or.inr size,size.trans ten.symm,fun h => by omega,fun _ => real_ear D A hb full cut cap ear⟩
      have same := (of_decide_eq_true matchWord).symm.trans
        (Macro.Residual.B15Macro.rotate_supports (D:=D) (A:=A) (steps:=Minimality.EightSteps.step D A hb) (b:=cut) (j:=h.owner))
      exact (Priced.Residual.B15Priced.excludes_actual D A hm hb cap _ p hp same within).elim
  rcases n with _ | n
  · cases eq : RimLast.Residual.B15RimLast.ChartPath.words.toArray[h.index]? with
    | none => simp [Locator.valid,eq] at paid
    | some q =>
      have mem := List.mem_toArray.mp (Array.mem_of_getElem? eq)
      exact (RimLast.Residual.B15RimLast.ChartPath.absent D A hb full cut cap (by omega) mem h.placement
        (by simpa only [Locator.valid,eq,ten] using paid)).elim
  rcases n with _ | n
  · cases eq : lastFans.toArray[h.index]? with
    | none => simp [Locator.valid,eq] at paid
    | some q =>
      have v : (decide (fan=K9.Dispatch.Residual.B15NineDispatch.rebase q h.placement) &&
        Minimality.PhysicalChart.fits 10 h.placement (Minimality.FanAddress.outside fan) (Minimality.FanAddress.outside q))=true := by
        simpa only [Locator.valid,eq] using paid
      obtain ⟨same,fit⟩ := Bool.and_eq_true_iff.mp v
      exact ⟨cut,q,h.placement,List.mem_toArray.mp (Array.mem_of_getElem? eq),of_decide_eq_true same,fit⟩
  · simp [Locator.valid] at paid

theorem based {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (ten : A.rim.size=10)
    (full : originalBlock A.root=interiorSites D.center) :
    ∃ (f : Fan) (rev : Bool) (j : Nat), f∈lastFans ∧
      Minimality.SignedFan.realFan D A hb full=(oriented f rev).rotate j := by
  obtain ⟨cut,f,pl,stored,eq,_⟩ := surface D A hm hb cap ten full
  obtain ⟨j,shape⟩ := based_of_rebase D A hb full cut f pl eq
  exact ⟨f,pl.reverse,j,stored,shape⟩

end
end DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
