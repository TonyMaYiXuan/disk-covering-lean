module

public import DiskCovering.N26.Lower.B16.K9.Front.Angular
public import DiskCovering.N26.Lower.B16.CoreSpatial.Catalog
public import DiskCovering.N26.Lower.B16.FanPrices.Placement
public import DiskCovering.N26.Lower.B16.TrialWindows.Original
public import DiskCovering.N26.Lower.B16.K9.WindowTrials.Terminals
public import DiskCovering.N26.Lower.B16.K9.Signed.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Front.Residual.B16NineFront
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi Ring.Residual.B16Ring Caps.Residual.B16Caps.Fans FanPrices.Residual.B16Caps.Fans

def spatialMarks (w : List Nat) :=
  (CoreSpatial.Residual.B16CoreSpatial.packets.filter (fun p => p.ps==wordPins w)).map CoreSpatial.Residual.B16CoreSpatial.Entry.required

def greedyMarks (w : List Nat) :=
  Greedy.Residual.B16NineGreedy.catalog.filter fun e => e.word==w

def marked (sm : List Nat) (gm : List Greedy.Residual.B16NineGreedy.Entry) (c : Nat) :=
  !(sm.any fun n => CoreSpatial.Residual.B16CoreSpatial.subset n c) && !(gm.any fun e => e.supports c)

def coarse (w : List Nat) (c : Nat) :=
  marked (spatialMarks w) (greedyMarks w) c && (topology w c && angular w c)

def linked (w : List Nat) (c : Nat) := Linked.Residual.B16NineLinked.charts.any fun e =>
  e.active c (Linked.Residual.B16NineLinked.address w) (Linked.Residual.B16NineLinked.width w)

def coreOpen (w : List Nat) (c : Nat) :=
  coarse w c && (!linked w c && !Signed.Residual.B16NineSigned.accepts w c)


def physical (w : List Nat) (c : Nat) (r : List (List Nat)) : Bool :=
  let fs := network r c
  (Ring.Residual.B16Ring.Metric.consistent fs && fullDegrees fs) &&
  (!(WindowTrials.Residual.B16NineWindowTrials.stopped w fs) &&
  (!(TrialWindows.Residual.B16TrialWindows.available w c r) &&
  (!(Signed.Residual.B16NineSigned.accepts w c) &&
   !(FanPrices.Residual.B16FanPrices.catalog.any (fun f => FanPrices.Residual.B16FanPrices.layoutMatches f c r)))))

def front (w : List Nat) (c : Nat) (r : List (List Nat)) : Bool :=
  coarse w c && physical w c r

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
  (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
  (single : deepSites D.center={A.root.val}) (cap : R≤workingUpper)

include hm cap ten full s9 in
theorem coarse_ok : coarse (word D A hb cut) (centralCode D A hb cut)=true := by
  let w := word D A hb cut
  let c := centralCode D A hb cut
  have small : A.rim.size≤10 := by omega
  have s : ((spatialMarks w).any fun n => CoreSpatial.Residual.B16CoreSpatial.subset n c)≠true := by
    intro h
    obtain ⟨n,mem,sub⟩ := List.any_eq_true.mp h
    obtain ⟨e,inc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨book,ps⟩ := List.mem_filter.mp inc
    apply CoreSpatial.Residual.B16CoreSpatial.actual_absent D A hb small cut cap e book
    have eq : e.ps=positions D A hb cut := (beq_iff_eq.mp ps).trans (pins_eq D A hb cut)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true eq,sub⟩
  have g : ((greedyMarks w).any fun e => e.supports c)≠true := by
    intro h
    obtain ⟨e,mem,sub⟩ := List.any_eq_true.mp h
    obtain ⟨book,eq⟩ := List.mem_filter.mp mem
    exact Caps.Residual.B16Caps.Fans.greedy D A hb full cut cap hm small book (beq_iff_eq.mp eq) sub
  unfold coarse marked
  refine Bool.and_eq_true_iff.mpr ⟨?_,Bool.and_eq_true_iff.mpr ⟨topology_ok D A hm hb cut s9 ten full cap,
    angular_ok D A hm hb cut s9 full cap⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.not_eq_true'] using Bool.eq_false_of_not_eq_true s,
    by simpa only [Bool.not_eq_true'] using Bool.eq_false_of_not_eq_true g⟩

include hm cap ten full single s9 in
theorem core_ok : coreOpen (word D A hb cut) (centralCode D A hb cut)=true := by
  have l : linked (word D A hb cut) (centralCode D A hb cut)≠true := by
    intro h
    obtain ⟨e,mem,hit⟩ := List.any_eq_true.mp h
    exact Linked.Residual.B16NineLinked.at_cut A cut s9 hb cap hm ten full e mem hit
  have s := Signed.Residual.B16NineSigned.actual_absent D A hm hb cut s9 ten full single cap
  unfold coreOpen
  exact Bool.and_eq_true_iff.mpr ⟨coarse_ok D A hm hb cut s9 ten full cap,
    Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.not_eq_true'] using Bool.eq_false_of_not_eq_true l,
      by simpa only [Bool.not_eq_true'] using Bool.eq_false_of_not_eq_true s⟩⟩

include hm cap ten full single s9 in
theorem necessary : front (word D A hb cut) (centralCode D A hb cut) (fan D hb A full cut)=true := by
  unfold front
  refine Bool.and_eq_true_iff.mpr ⟨coarse_ok D A hm hb cut s9 ten full cap,?_⟩
  have degrees := Caps.Residual.B16Caps.Fans.necessary D A hm hb full cut cap ten (Or.inr s9)
  unfold physical
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr degrees,?_⟩
  have w := WindowTrials.Residual.B16NineWindowTrials.necessary D A hm hb cut s9 full single cap
  have t := TrialWindows.Residual.B16TrialWindows.actual_absent D A hm hb full cut cap s9 single
  have s := Signed.Residual.B16NineSigned.actual_absent D A hm hb cut s9 ten full single cap
  have f : (FanPrices.Residual.B16FanPrices.catalog.any fun q => FanPrices.Residual.B16FanPrices.layoutMatches q (centralCode D A hb cut)
      (fan D hb A full cut))≠true := by
    intro hit
    obtain ⟨q,mem,yes⟩ := List.any_eq_true.mp hit
    exact FanPrices.Residual.B16FanPrices.actual_absent D A hm hb full cut cap ten (Or.inr s9) mem yes
  simpa only [Bool.and_eq_true,Bool.not_eq_true'] using
    And.intro (Bool.eq_false_of_not_eq_true w) (And.intro (Bool.eq_false_of_not_eq_true t)
      (And.intro (Bool.eq_false_of_not_eq_true s) (Bool.eq_false_of_not_eq_true f)))

end
end DiskCovering.N26.Lower.B16.K9.Front.Residual.B16NineFront
