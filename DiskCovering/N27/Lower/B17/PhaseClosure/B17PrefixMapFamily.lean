module

public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.PhaseClosure.PairedSourceFamily
public import DiskCovering.N27.Lower.PhaseClosure.FrameGraphTransport
public import DiskCovering.N27.Lower.PhaseClosure.B17PrefixTransport
public import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalParent

@[expose] public section

/-! All original B17 prefix map modes in one literal paired-source
interface. Concrete packets and all 3311 rows are generated separately
from the unchanged 1155-key source library. A row's graph contains only
the edges needed by its original positive rods and priced auxiliary rods.

Actual containment is a proposition about P.physical, never merely word
membership. Both source and auxiliary use the exact same composed map
and angular frame. The finite full-prefix routing/path-cover theorem is
separate from validity of all map rows. -/
namespace DiskCovering.N27.PhaseClosure.B17PrefixMapFamily

open Classification Residual Residual.SourcePathDomain Residual.SourceGraphTransport
open Residual.B17PrefixTransport

structure Packet where
  method : Method
  data : Data
  auxiliary : Data
  deriving DecidableEq, Repr

abbrev Sources := Fin 1155 → Packet

structure Row where
  source : Fin 1155
  mode : MapMode
  shift : Fin 17
  reverse : Bool
  centerLabels : Fin 27 → Fin 27
  sourceFaces : List (Recipe 27)
  auxiliaryFaces : List (Recipe 27)
  edgeMask : ℕ

def edgeIndex (a b : Fin 27) : ℕ := 27*min a.val b.val+max a.val b.val

namespace Row
variable (sources : Sources) (r : Row)

def graph : Target 17 27 where
  owner := fun i => CanonicalOII.label i.val
  edge := fun a b => decide (a ≠ b) && r.edgeMask.testBit (edgeIndex a b)

def frame : Exact.CyclicAngleTransport.Data 17 := OwnerFrames.frame r.shift r.reverse
def center (v : ℕ) : Fin 27 := if h : v < 27 then r.centerLabels ⟨v,h⟩ else 0
def sourceTransport : Certificate (sources r.source).data r.graph r.frame :=
  ⟨r.center,fun f => r.sourceFaces.getD f (.point 0)⟩
def auxiliaryTransport : Certificate (sources r.source).auxiliary r.graph r.frame :=
  ⟨r.center,fun f => r.auxiliaryFaces.getD f (.point 0)⟩

def clause : PairedSourceFamily.Clause 16 27 where
  key := ⟨"b17-prefix",r.source.val,none⟩
  data := (sources r.source).data
  auxiliary := (sources r.source).auxiliary
  graph := r.graph
  frame := r.frame
  center := r.center
  face := fun f => r.sourceFaces.getD f (.point 0)
  auxiliaryFace := fun f => r.auxiliaryFaces.getD f (.point 0)

def ModeValid : Prop :=
  match r.mode with
  | .fixed => ∀ i : Fin 17,
      r.center i.val=r.graph.owner (OwnerFrames.owner r.shift r.reverse i)
  | .pricedFree => (sources r.source).method=.deficitPathMoment
  | .free => (sources r.source).method=.deficitCopositive

instance : Decidable (r.ModeValid sources) := by
  unfold ModeValid
  split <;> infer_instance

def Valid : Prop :=
  (sources r.source).data.check=true ∧
  (sources r.source).data.positiveScope=true ∧
  (sources r.source).auxiliary.positiveScope=true ∧
  r.sourceFaces.length=(sources r.source).data.geometry.faces.length ∧
  r.auxiliaryFaces.length=(sources r.source).auxiliary.geometry.faces.length ∧
  (r.sourceTransport sources).check = true ∧
  (r.auxiliaryTransport sources).check = true ∧
  r.ModeValid sources

instance : Decidable (r.Valid sources) := by unfold Valid; infer_instance
def check : Bool := decide (r.Valid sources)

theorem source_checked (h : r.check sources=true) : (r.sourceTransport sources).check=true :=
  (of_decide_eq_true h : r.Valid sources).2.2.2.2.2.1
theorem auxiliary_checked (h : r.check sources=true) : (r.auxiliaryTransport sources).check=true :=
  (of_decide_eq_true h : r.Valid sources).2.2.2.2.2.2.1

theorem fixed_all_owners (h : r.check sources=true) (hm : r.mode=.fixed) (i : Fin 17) :
    r.center i.val=r.graph.owner (OwnerFrames.owner r.shift r.reverse i) := by
  have hh := (of_decide_eq_true h : r.Valid sources).2.2.2.2.2.2.2
  simp only [ModeValid,hm] at hh
  exact hh i

noncomputable section

/-- Both transported packets share every center, even an inactive owner,
and every responsibility anchor. Reflection composition occurs only once. -/
theorem same_physical_packet (outer : Fin 17) (ro : Bool) (actual : Target 17 27)
    (rel : FrameGraphTransport.Relabel r.graph actual outer ro)
    {R : ℝ} {C : ActualCompetitor R} {hc : C.ownerCycle.count=17}
    (I : Realization C hc actual) :
    ((rel.transport (r.sourceTransport sources)).placement I).centerMap =
      ((rel.transport (r.auxiliaryTransport sources)).placement I).centerMap ∧
    ((rel.transport (r.sourceTransport sources)).placement I).anchors =
      ((rel.transport (r.auxiliaryTransport sources)).placement I).anchors := ⟨rfl,rfl⟩

/-- Fixed mode retains ALL seventeen original owner variables after
the actual outer frame is composed, including every inactive owner. -/
theorem fixed_physical_owner (h : r.check sources=true) (hm : r.mode=.fixed)
    (outer : Fin 17) (ro : Bool) (actual : Target 17 27)
    (rel : FrameGraphTransport.Relabel r.graph actual outer ro)
    {R : ℝ} {C : ActualCompetitor R} {hc : C.ownerCycle.count=17}
    (I : Realization C hc actual) (i : Fin 17) :
    ((rel.transport (r.sourceTransport sources)).placement I).centerMap i.val =
      CompetitorGeometry.owner C hc
        (OwnerFrames.owner (OwnerFrames.composeShift outer ro r.shift)
          (OwnerFrames.composeReverse ro r.reverse) i) := by
  change I.site (rel.label (r.center i.val)) = _
  rw [r.fixed_all_owners sources h hm i,rel.owner,I.owner_eq,
    OwnerFrames.owner_composition (Or.inr rfl)]

private theorem valid_of_check {n m : Nat} {d : Data} {g : Target (n+1) m}
    {f : Exact.CyclicAngleTransport.Data (n+1)} (t : Certificate d g f) (h : t.check=true) :
    t.Valid := by
  unfold Certificate.check at h
  exact of_decide_eq_true h

theorem replay (h : r.check sources=true)
    (excluded : PairedSourceFamily.Excluded 16 (sources r.source).data (sources r.source).auxiliary)
    (outer : Fin 17) (ro : Bool) (actual : Target 17 27)
    (rel : FrameGraphTransport.Relabel r.graph actual outer ro)
    {R : ℝ} {C : ActualCompetitor R} {hc : C.ownerCycle.count=17}
    (I : Realization C hc actual) : False := by
  have hs : (rel.transport (r.sourceTransport sources)).check=true := by
    apply decide_eq_true
    have valid := valid_of_check (r.sourceTransport sources) (r.source_checked sources h)
    exact rel.transport_valid (Or.inr rfl) (r.sourceTransport sources) valid
  have hp : (rel.transport (r.auxiliaryTransport sources)).check=true := by
    apply decide_eq_true
    have valid := valid_of_check (r.auxiliaryTransport sources) (r.auxiliary_checked sources h)
    exact rel.transport_valid (Or.inr rfl) (r.auxiliaryTransport sources) valid
  exact excluded C hc (FrameGraphTransport.Relabel.composedFrame outer r.shift ro r.reverse)
    (OwnerFrames.frame_checked (Or.inr rfl) _ _)
    ((rel.transport (r.sourceTransport sources)).incidence hs I)
    ((rel.transport (r.auxiliaryTransport sources)).incidence hp I) rfl

/-- This predicate names the remaining ACTUAL graph occurrence. It
cannot be discharged by canonical word membership alone. -/
def ActualHit {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C) : Prop :=
  ∀ a b, r.graph.edge a b=true → UnitDiskVoronoi.VoronoiAdjacent C.centers (P.physical a) (P.physical b)

def actualRelabel {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hit : r.ActualHit P) :
    FrameGraphTransport.Relabel r.graph
      (ActualPhaseTarget.target C P.D hc P.hsize) (Fin.cast hc P.A.base) P.A.reverse where
  label := (P.A.relabel hc P.hsize P.ha).label
  injective := (P.A.relabel hc P.hsize P.ha).injective
  owner := (P.A.relabel hc P.hsize P.ha).owner
  edge := by
    intro a b he
    apply (ActualPhaseTarget.edge_iff C P.D hc P.hsize _ _).mpr
    rw [P.relabel_physical hc a,P.relabel_physical hc b]
    exact hit a b he

/-- The concrete source placement is the caller's P.physical composed
with the original all-center map, with no independent renumbering. -/
theorem actual_center {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hit : r.ActualHit P) (v : ℕ) :
    (((r.actualRelabel P hc hit).transport (r.sourceTransport sources)).placement
        (ActualPhaseTarget.realization C P.D hc P.hsize)).centerMap v =
      P.physical (r.center v) := by
  change ActualPhaseNetwork.site27 C P.D P.hsize
    ((P.A.relabel hc P.hsize P.ha).label (r.center v)) = _
  exact P.relabel_physical hc (r.center v)

theorem actual_excluded {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (h : r.check sources=true)
    (excluded : PairedSourceFamily.Excluded 16 (sources r.source).data (sources r.source).auxiliary)
    (hit : r.ActualHit P) : False :=
  r.replay sources h excluded (Fin.cast hc P.A.base) P.A.reverse
    (ActualPhaseTarget.target C P.D hc P.hsize) (r.actualRelabel P hc hit)
    (ActualPhaseTarget.realization C P.D hc P.hsize)

end
end Row

def check (sources : Sources) (rows : Fin 3311 → Row) : Bool :=
  (List.finRange 3311).all (fun i => (rows i).check sources)

theorem check_entry (sources : Sources) (rows : Fin 3311 → Row)
    (h : check sources rows=true) (i : Fin 3311) : (rows i).check sources=true :=
  List.all_eq_true.mp h i (List.mem_finRange i)









end DiskCovering.N27.PhaseClosure.B17PrefixMapFamily
