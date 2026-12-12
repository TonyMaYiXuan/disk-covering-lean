module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget
public import DiskCovering.N27.Lower.Residual.PhaseBatch
public import DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch

@[expose] public section

/-!
The common actual-source interface for all four phase parents.

`Excluded` is a theorem about an actual framed incidence, not a field of a
numerical certificate. `Clause` contains only original keys, finite data,
one graph map and one angular frame. Its Boolean check binds the original
source and the whole map. Ordinary, compound and elementary sources can
therefore be selected by the same necessary-subnet cover.

The source map may fold labels. The actual target map is the single
owner/shell/deep map. Every three-point recipe uses an original common
face witness through SourceGraphTransport, and every source sees exactly
the same physical center function as its paths.

No theorem below supplies an actual-to-frontier enumeration or an
unevaluated source bound. Those are separate, explicitly named inputs.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily
open DiskCovering.N27.Root (upperRadiusQ)

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.N27.Lower.Residual.CompetitorGeometry
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

/-- A fully proved source consumer. In particular no angular lower bound,
path inequality or choice of a closed leaf is an extra premise here. -/
def Excluded (n : ℕ) (d : Data) : Prop :=
  ∀ {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count = n+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)), frame.check = true →
      FramedIncidence C hcount d frame → False

/-- Adapter for an entire ordinary closed source. The phase/path checker
has already derived every path row from this same incidence. -/
theorem ordinary (s : DiskCovering.N27.Lower.Residual.PhaseBatch.Packed)
    (checked : s.check (upperRadiusQ^2) = true) (noCuts : s.cutRows = 0) :
    Excluded s.dimension s.source := by
  intro R C hcount frame hframe I
  exact s.framed_competitor_excluded checked noCuts C hcount frame hframe I

/-- This adapter also consumes a compound source after all of its closed
leaves have been combined. It never selects an alternative independently
of the actual common coordinate vector. -/
theorem augmented {n : ℕ} {data augmentation : Data}
    (transport : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate data augmentation)
    (checked : transport.check = true)
    (source : CyclicAugmentedExclusion n data augmentation) : Excluded n data := by
  intro R C hcount frame hframe I
  exact excluded_of_framed_augmentation transport checked source C hcount frame hframe I

/-- Adapter for the full elementary Taylor/deficit/Gram proof. -/
theorem elementary {n f e k r : ℕ} (hn : 0 < n)
    (s : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n f e k r)
    (checked : s.check (upperRadiusQ^2) = true) : Excluded n s.data := by
  intro R C hcount frame hframe I
  exact EnergyPhysicalPhaseBatch.Certificate.framed_competitor_excluded hn s checked
    C hcount frame hframe I

/-- A clause retains the original key and original source data. This is
pure finite data; the continuous exclusion theorem is kept separately. -/
structure Clause (n m : ℕ) where
  key : DiskCovering.N27.Lower.Residual.PhaseBatch.Key
  data : Data
  graph : Target (n+1) m
  frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)
  transport : Certificate data graph frame

namespace Clause
variable {n m : ℕ}

def check (c : Clause n m) (original : DiskCovering.N27.Lower.Residual.PhaseBatch.Key → Option Data) : Bool :=
  decide (original c.key = some c.data) && c.frame.check && c.transport.check

def Hit (c : Clause n m) (actual : Target (n+1) m) : Prop :=
  c.graph.owner = actual.owner ∧
    ∀ a b, c.graph.edge a b = true → actual.edge a b = true

theorem source_binding (c : Clause n m) (original : DiskCovering.N27.Lower.Residual.PhaseBatch.Key → Option Data)
    (hc : c.check original = true) : original c.key = some c.data := by
  have h : original c.key = some c.data ∧
      c.frame.check = true ∧ c.transport.check = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  exact h.1

theorem hit_mono (c : Clause n m) {g h : Target (n+1) m}
    (hg : c.Hit g) (owners : g.owner = h.owner)
    (edges : ∀ a b, g.edge a b = true → h.edge a b = true) : c.Hit h :=
  ⟨hg.1.trans owners, fun a b hab => edges a b (hg.2 a b hab)⟩

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = n+1}

/-- One subnet occurrence excludes every actual completion containing
it. The graph inclusion transports the finite recipe, never the centers. -/
theorem excludes (c : Clause n m) (original : DiskCovering.N27.Lower.Residual.PhaseBatch.Key → Option Data)
    (hc : c.check original = true) (source : Excluded n c.data)
    (actual : Target (n+1) m) (hit : c.Hit actual)
    (I : Realization C hcount actual) : False := by
  have h : original c.key = some c.data ∧
      c.frame.check = true ∧ c.transport.check = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  let t := c.transport.weaken (h := actual)
  have ht : t.check = true := by
    apply decide_eq_true
    exact c.transport.weaken_valid hit.1 hit.2 (of_decide_eq_true h.2.2)
  exact source C hcount c.frame h.2.1 (t.incidence ht I)

/-- The source placement literally factors through the one actual site
map. No new interpretation is chosen when a larger graph is consumed. -/
theorem same_center (c : Clause n m) (actual : Target (n+1) m)
    (I : Realization C hcount actual) (v : ℕ) :
    ((c.transport.weaken (h := actual)).placement I).centerMap v =
      I.site (c.transport.center v) := rfl

end
end Clause

/-- The finite gate checks all concrete source identities and maps.
Actual graph completeness is deliberately not a Boolean field. -/
def check {n m size : ℕ} (original : DiskCovering.N27.Lower.Residual.PhaseBatch.Key → Option Data)
    (clauses : Fin size → Clause n m) : Bool :=
  (List.finRange size).all (fun i => (clauses i).check original)

theorem check_entry {n m size : ℕ} (original : DiskCovering.N27.Lower.Residual.PhaseBatch.Key → Option Data)
    (clauses : Fin size → Clause n m) (hc : check original clauses = true)
    (i : Fin size) : (clauses i).check original = true :=
  List.all_eq_true.mp hc i (List.mem_finRange i)

noncomputable section

/-- The same source-family consumer serves B16 and B17. A supplied
coverage theorem must hit the actual graph, not a surrogate sampled graph.
All four parents use ActualPhaseTarget.realization at this last step. -/
theorem actual_covered_excluded {n size : ℕ} {R : ℝ} (C : ActualCompetitor R)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (original : DiskCovering.N27.Lower.Residual.PhaseBatch.Key → Option Data) (clauses : Fin size → Clause n 27)
    (checked : check original clauses = true)
    (source : ∀ i, Excluded n (clauses i).data)
    (covered : ∃ i, (clauses i).Hit (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize)) :
    False := by
  obtain ⟨i, hi⟩ := covered
  exact (clauses i).excludes original (check_entry original clauses checked i)
    (source i) (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) hi
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.realization C D hcount hsize)










end
end DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily
