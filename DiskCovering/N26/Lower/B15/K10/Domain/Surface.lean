module

public import DiskCovering.N26.Lower.B15.K10.Domain.SurfaceData

@[expose] public section

namespace DiskCovering.N26.Residual.B15TenDomain

open UnitDiskVoronoi Classification.ActualCentral Minimality CentralRootBlock TwoLayerBoundaryCount B15NineDispatch

noncomputable section

theorem real_ear {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center) (b : Fin A.rim.size) (cap : R≤workingUpper)
    (hit : hasEar (FanDomain.fans D A hb full b)=true) : ∃ f : D.Face,f.val⊆unitBoundaryCells D.center := by
  obtain ⟨row,hr,skip⟩ := List.any_eq_true.mp hit
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  have has : 2∈FanDomain.steps D A hb full (FullRim.sector A b i.val) := by
    exact List.contains_iff_mem.mp skip
  obtain ⟨j,two⟩ := List.mem_ofFn.mp has
  obtain ⟨f,hf,_⟩ := NineFans.ear D A hb full cap _ j two
  refine ⟨f,?_⟩
  rw [hf]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩

/-- Both the masked cap charge and the short angular paths use the original cut. -/
theorem surface {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (ten : A.rim.size=10)
    (full : originalBlock A.root=interiorSites D.center) :
    ∃ (cut : Fin A.rim.size) (q : Fan) (pl : PhysicalChart.Placement), q∈lastFans ∧
      FanDomain.fans D A hb full cut=B15NineDispatch.rebase q pl ∧
      PhysicalChart.fits 10 pl (FanAddress.outside (FanDomain.fans D A hb full cut)) (FanAddress.outside q)=true := by
  obtain ⟨cut,hc⟩ := original D A hm hb cap ten (SignedFan.base D A)
  let fan := FanDomain.fans D A hb full cut
  let w := NineRings.word D A hb cut
  obtain ⟨⟨tag,h⟩,paid⟩ := surface_locator surface_checked hc (FanRefinements.contains D A hb full cap hm cut)
  rcases tag with _ | n
  · change FanSheets.paid 10 fan h=true at paid
    cases eq : FanSheets.deck[h.index]? with
    | none => simp [FanSheets.paid,eq] at paid
    | some q =>
      have mem : q∈B15Physical.physicalFaces := by
        simpa only [FanSheets.deck,List.mem_toArray] using Array.mem_of_getElem? eq
      exact (FanTransport.excludes D A hb cut full cap hm (by omega) h.placement q mem
        (by simpa only [FanSheets.paid,eq,ten] using paid)).elim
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
      have within : B15Priced.Within D A p.spec :=
        ⟨Or.inr size,size.trans ten.symm,fun h => by omega,fun _ => real_ear D A hb full cut cap ear⟩
      have same := (of_decide_eq_true matchWord).symm.trans
        (B15Macro.rotate_supports (D:=D) (A:=A) (steps:=EightSteps.step D A hb) (b:=cut) (j:=h.owner))
      exact (B15Priced.excludes_actual D A hm hb cap _ p hp same within).elim
  rcases n with _ | n
  · cases eq : B15RimLast.ChartPath.words.toArray[h.index]? with
    | none => simp [Locator.valid,eq] at paid
    | some q =>
      have mem := List.mem_toArray.mp (Array.mem_of_getElem? eq)
      exact (B15RimLast.ChartPath.absent D A hb full cut cap (by omega) mem h.placement
        (by simpa only [Locator.valid,eq,ten] using paid)).elim
  rcases n with _ | n
  · cases eq : lastFans.toArray[h.index]? with
    | none => simp [Locator.valid,eq] at paid
    | some q =>
      have v : (decide (fan=B15NineDispatch.rebase q h.placement) &&
        PhysicalChart.fits 10 h.placement (FanAddress.outside fan) (FanAddress.outside q))=true := by
        simpa only [Locator.valid,eq] using paid
      obtain ⟨same,fit⟩ := Bool.and_eq_true_iff.mp v
      exact ⟨cut,q,h.placement,List.mem_toArray.mp (Array.mem_of_getElem? eq),of_decide_eq_true same,fit⟩
  · simp [Locator.valid] at paid

theorem based {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (ten : A.rim.size=10)
    (full : originalBlock A.root=interiorSites D.center) :
    ∃ (f : Fan) (rev : Bool) (j : Nat), f∈lastFans ∧
      SignedFan.realFan D A hb full=(oriented f rev).rotate j := by
  obtain ⟨cut,f,pl,stored,eq,_⟩ := surface D A hm hb cap ten full
  obtain ⟨j,shape⟩ := based_of_rebase D A hb full cut f pl eq
  exact ⟨f,pl.reverse,j,stored,shape⟩

end
end DiskCovering.N26.Residual.B15TenDomain
