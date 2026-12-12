module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily
public import DiskCovering.N27.Lower.Residual.PathMomentPhaseBatch
public import DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch

@[expose] public section

/-! The common source packet, including explicitly priced auxiliary
paths. A packet has ONE center map and ONE frame. The auxiliary network
does not replace the energy source or its original weights. Single-source
consumers embed by ignoring the auxiliary premise; positive path-moment
sources retain the additional rods that their actual maps must supply.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily

open DiskCovering.N27.Lower.Residual.CompetitorGeometry
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

def Excluded (n : ℕ) (data auxiliary : Data) : Prop :=
  ∀ {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)), frame.check = true →
    ∀ (source : FramedIncidence C hcount data frame)
      (paths : FramedIncidence C hcount auxiliary frame),
      source.placement.centerMap = paths.placement.centerMap → False

theorem of_single {n : ℕ} {data : Data} (auxiliary : Data)
    (h : DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n data) : Excluded n data auxiliary := by
  intro R C hcount frame hframe source _paths _same
  exact h C hcount frame hframe source

/-- The actual priced-path provider has proved every required path row;
no angular row or deficit minorant is accepted as a packet premise. -/
theorem path_moment {f e k p r a : ℕ}
    (c : DiskCovering.N27.Lower.Residual.PathMomentPhaseBatch.Certificate f e k p r a) (hc : c.check = true) :
    Excluded 16 c.physical.data c.auxiliary := by
  intro R C hcount frame hframe source paths same
  exact c.same_placement_excluded hc (CompetitorGeometry.FramedIncidence.centers C hcount frame)
    source.normalizedPlacement paths.normalizedPlacement C.coveringRadius
    same C.radius_nonneg C.below_upper.le source.normalizedPremises paths.normalizedPremises
    (CompetitorGeometry.FramedIncidence.coordinates C hcount frame)
    (CompetitorGeometry.FramedIncidence.normalizedDomain (C := C) (hcount := hcount) hframe)
    (source.normalizedAnchor hframe) (paths.normalizedAnchor hframe)

/-- The owner-count-parametric route consumer uses the same packet
contract for both B16 pre-frontiers and the B17 path moment family. -/
theorem routed_moment {n f e k p r a : ℕ} (hn : 0 < n)
    (c : DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch.Certificate n f e k p r a) (hc : c.check = true) :
    Excluded n c.physical.data c.auxiliary := by
  intro R C hcount frame hframe source paths same
  exact RoutedMomentPhaseBatch.Certificate.framed_competitor_excluded
    hn c hc C hcount frame hframe source paths same

/-- Pure finite source/auxiliary transport. In particular there are no
continuous hypotheses or second independently selected center function. -/
structure Clause (n m : ℕ) where
  key : DiskCovering.N27.Lower.Residual.PhaseBatch.Key
  data : Data
  auxiliary : Data
  graph : Target (n+1) m
  frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)
  center : ℕ → Fin m
  face : ℕ → Recipe m
  auxiliaryFace : ℕ → Recipe m

namespace Clause
variable {n m : ℕ}

def sourceTransport (c : Clause n m) : Certificate c.data c.graph c.frame :=
  ⟨c.center, c.face⟩

def auxiliaryTransport (c : Clause n m) : Certificate c.auxiliary c.graph c.frame :=
  ⟨c.center, c.auxiliaryFace⟩

def check (c : Clause n m) (original : DiskCovering.N27.Lower.Residual.PhaseBatch.Key → Option Data) : Bool :=
  decide (original c.key = some c.data) && c.frame.check &&
    c.sourceTransport.check && c.auxiliaryTransport.check

def Hit (c : Clause n m) (actual : Target (n+1) m) : Prop :=
  c.graph.owner = actual.owner ∧
    ∀ a b, c.graph.edge a b = true → actual.edge a b = true

noncomputable section

theorem excludes (c : Clause n m) (original : DiskCovering.N27.Lower.Residual.PhaseBatch.Key → Option Data)
    (hc : c.check original = true) (excluded : Excluded n c.data c.auxiliary)
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = n+1}
    (actual : Target (n+1) m) (hit : c.Hit actual)
    (I : Realization C hcount actual) : False := by
  have hh : original c.key = some c.data ∧ c.frame.check = true ∧
      c.sourceTransport.check = true ∧ c.auxiliaryTransport.check = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  let source := c.sourceTransport.weaken (h := actual)
  let paths := c.auxiliaryTransport.weaken (h := actual)
  have hs : source.check = true := by
    apply decide_eq_true
    exact c.sourceTransport.weaken_valid hit.1 hit.2 (of_decide_eq_true hh.2.2.1)
  have hp : paths.check = true := by
    apply decide_eq_true
    exact c.auxiliaryTransport.weaken_valid hit.1 hit.2 (of_decide_eq_true hh.2.2.2)
  exact excluded C hcount c.frame hh.2.1
    (source.incidence hs I) (paths.incidence hp I) rfl

/-- Both placements share the identical composed actual center map. -/
theorem same_centers {R : ℝ} {C : ActualCompetitor R}
    {hcount : C.ownerCycle.count = n+1} (c : Clause n m)
    (I : Realization C hcount c.graph) :
    (c.sourceTransport.placement I).centerMap =
      (c.auxiliaryTransport.placement I).centerMap := rfl

end
end Clause






end DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily
