module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-!
Original B17 prefix metadata and its physical replay contract.

The 1155 source indices and 3311 original map indices are different keys.
The modes `fixed`, `pricedFree`, and `free` have different obligations.
One function maps EVERY source center, including inactive owners; the
auxiliary paths use exactly the same function. Positive source arms never
silently gain the unpriced owner identities needed by a source path.

This file supplies the original semantic map/replay contract. Concrete
1155-source/3311-map packets are now supplied by B17PrefixMapsData and
B17PrefixMaps; their common actual consumers use PairedSourceFamily.
The predicates below remain the explicit legacy interface, not data
fields or assumptions asserted from a digest. Complete elementary and
Bernstein-seven source providers are generated separately under original
source keys. Actual full-prefix staged routing is still a separate theorem.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport
open DiskCovering.N27.Root (upperRadius)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.CompetitorGeometry DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

inductive Method where
  | deficitPathMoment
  | deficitCopositive
  deriving DecidableEq, Repr

inductive MapMode where
  | fixed
  | pricedFree
  | free
  deriving DecidableEq, Repr

/-- Literal constants of the ORIGINAL radian path system, not the distinct
turn-coordinate constants used by the posterior phase-source library. -/
def radianPathCap (ell : Fin 4) : ℚ :=
  (![465790538, 959576131, 1529583540, 2352558867] ell : ℚ) / 1000000000

def radianGapCap : ℚ := 465791 / 1000000
def circumferenceLower : ℚ := 6283185307 / 1000000000

/-- A path row retained because an ORIGINAL LP multiplier is positive.
A zero-price row remains in the original numeric certificate but needs no
new physical premise. The rod IDs below make the priced row reviewable. -/
structure PricedPath (auxiliary : Data) where
  left : Fin 17
  right : Fin 17
  arcGapCount : ℕ
  centerEdges : Fin 4
  route : Path auxiliary

namespace PricedPath

def check {auxiliary : Data} (p : PricedPath auxiliary) : Bool := decide
  (p.route.check = true ∧
    p.route.start = .inl (.anchor p.left.val) ∧
    p.route.finish = .inl (.anchor p.right.val) ∧
    p.route.steps ≤ 2*(p.centerEdges.val+1) ∧
    p.arcGapCount = SourcePathDomain.Cyclic.steps p.left p.right ∧
    0 < p.arcGapCount ∧ p.arcGapCount ≤ 8 ∧
    (p.arcGapCount : ℚ)*radianGapCap < circumferenceLower-radianPathCap p.centerEdges)

/-- This step uses only the actual rods, not a claimed angle row. Deriving
the original radian inequality from these bounds is a separate analytic
lemma in the continuous source bridge. -/
theorem actual_anchor_distance {auxiliary : Data} (p : PricedPath auxiliary)
    (checked : p.check = true) {m : ℕ} (place : Placement m)
    (centers : Fin m → Point) (r : ℝ) (hr : 0 ≤ r)
    (hrod : place.Premises auxiliary centers r) :
    sqDist (place.anchors p.left.val) (place.anchors p.right.val) ≤
      ((p.route.steps : ℝ)*r)^2 := by
  have hp := of_decide_eq_true checked
  have hh := p.route.sq_distance_le hp.1 place centers r hr hrod
  rw [hp.2.1, hp.2.2.1] at hh
  simpa only [DiskCovering.N27.Lower.Residual.Placement.position_roles] using hh

end PricedPath

/-- `data` is the original positive source. `auxiliary` stores the actual
rods of the selected priced paths; its weights do not replace source
weights. The raw original source key is supplied by `OriginalMap.source`. -/
structure Source where
  method : Method
  data : Data
  auxiliary : Data
  pricedPaths : List (PricedPath auxiliary)

namespace Source

def Valid (s : Source) : Prop :=
  s.data.check = true ∧ s.data.geometry.B = 17 ∧ s.data.positiveScope = true ∧
    s.pricedPaths.all DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport.PricedPath.check = true ∧
    (s.method = .deficitCopositive → s.pricedPaths.isEmpty = true)

instance (s : Source) : Decidable s.Valid := by
  unfold Valid
  infer_instance

def check (s : Source) : Bool := decide s.Valid

theorem paths_checked (s : Source) (hs : s.check = true) :
    ∀ p ∈ s.pricedPaths, p.check = true :=
  List.all_eq_true.mp (of_decide_eq_true hs : s.Valid).2.2.2.1

/-- The copositive branch has the entire closed cyclic angle domain. Its
normalized source is the original positive network with original weights.
No auxiliary path inequality appears in this statement. -/
def CopositiveLower (s : Source) : Prop :=
  ∀ {m : ℕ} (centers : Fin m → Point) (place : Placement m) (r : ℝ),
    0 ≤ r → r ≤ upperRadius → place.Premises s.data centers r →
    ∀ x : DiskCovering.N27.Lower.Residual.PhaseLeaf.RVec 16, SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) →
      (∀ i : Fin 17, place.anchors i.val =
        DiskCovering.Geometry.Wheel.RelativeBoundaryAngle.unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)) →
      upperRadius^2 < place.energy s.data centers

/-- The moment branch additionally receives the EXACT selected original
priced paths, all interpreted through the same physical center map. The
analytic provider must establish the original radian rows, reference
circle, Bernstein remainder and matrix minorant before using the rational
moment endpoint. The predicate is not filled by a digest or Python PASS. -/
def PathMomentLower (s : Source) : Prop :=
  ∀ {m : ℕ} (centers : Fin m → Point) (place aux : Placement m) (r : ℝ),
    place.centerMap = aux.centerMap →
    0 ≤ r → r ≤ upperRadius →
    place.Premises s.data centers r → aux.Premises s.auxiliary centers r →
    (∀ p ∈ s.pricedPaths, p.check = true) →
    ∀ x : DiskCovering.N27.Lower.Residual.PhaseLeaf.RVec 16, SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x) →
      (∀ i : Fin 17, place.anchors i.val =
        DiskCovering.Geometry.Wheel.RelativeBoundaryAngle.unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)) →
      (∀ i : Fin 17, aux.anchors i.val =
        DiskCovering.Geometry.Wheel.RelativeBoundaryAngle.unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i)) →
      upperRadius^2 < place.energy s.data centers

def ContinuousLower (s : Source) : Prop :=
  match s.method with
  | .deficitPathMoment => s.PathMomentLower
  | .deficitCopositive => s.CopositiveLower

end Source

/-- Owner i under the same whole cyclic frame as anchor q_i. Reflection
maps q_i to q_(shift-i-1) and owner i to owner_(shift-i). -/
def frameOwner (frame : Energy.Graph.Exact.CyclicAngleTransport.Data 17) (i : Fin 17) : Fin 17 :=
  if frame.reverse then SourcePathDomain.Cyclic.next (frame.anchor i) else frame.anchor i

/-- The ONE map is shared literally by source and priced-path transports.
There is no ability to reselect an auxiliary center independently. -/
structure MapCertificate {m : ℕ} (s : Source) (g : Target 17 m)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data 17) where
  mode : MapMode
  center : ℕ → Fin m
  face : ℕ → Recipe m
  auxiliaryFace : ℕ → Recipe m

namespace MapCertificate
variable {m : ℕ} {s : Source} {g : Target 17 m}
  {frame : Energy.Graph.Exact.CyclicAngleTransport.Data 17}

def sourceTransport (t : MapCertificate s g frame) : Certificate s.data g frame where
  center := t.center
  face := t.face

def auxiliaryTransport (t : MapCertificate s g frame) : Certificate s.auxiliary g frame where
  center := t.center
  face := t.auxiliaryFace

def ModeValid (t : MapCertificate s g frame) : Prop :=
  match t.mode with
  | .fixed => ∀ i : Fin 17, t.center i.val = g.owner (frameOwner frame i)
  | .pricedFree => s.method = .deficitPathMoment
  | .free => s.method = .deficitCopositive ∧ s.pricedPaths.isEmpty = true

instance (t : MapCertificate s g frame) : Decidable t.ModeValid := by
  unfold ModeValid
  split <;> infer_instance

def Valid (t : MapCertificate s g frame) : Prop :=
  s.check = true ∧ frame.check = true ∧ t.sourceTransport.check = true ∧
    t.auxiliaryTransport.check = true ∧ t.ModeValid

instance (t : MapCertificate s g frame) : Decidable t.Valid := by
  unfold Valid
  infer_instance

def check (t : MapCertificate s g frame) : Bool := decide t.Valid

def weaken {h : Target 17 m} (t : MapCertificate s g frame) : MapCertificate s h frame where
  mode := t.mode
  center := t.center
  face := t.face
  auxiliaryFace := t.auxiliaryFace

/-- A physical map valid on a necessary subnet works on every containing
graph with the same owner labels; all source identities and priced paths
are retained. This is independent of any enumeration of complete graphs. -/
theorem weaken_checked {h : Target 17 m} (t : MapCertificate s g frame)
    (owners : g.owner = h.owner)
    (edges : ∀ a b, g.edge a b = true → h.edge a b = true)
    (checked : t.check = true) : (t.weaken (h := h)).check = true := by
  have ht := (of_decide_eq_true checked : t.Valid)
  apply decide_eq_true
  refine ⟨ht.1, ht.2.1, ?_, ?_, ?_⟩
  · apply decide_eq_true
    exact t.sourceTransport.weaken_valid owners edges (of_decide_eq_true ht.2.2.1)
  · apply decide_eq_true
    exact t.auxiliaryTransport.weaken_valid owners edges (of_decide_eq_true ht.2.2.2.1)
  · have hm := ht.2.2.2.2
    cases he : t.mode <;> simp only [ModeValid, he] at hm
    · simpa only [ModeValid, weaken, he, owners] using hm
    · simpa only [ModeValid, weaken, he] using hm
    · simpa only [ModeValid, weaken, he] using hm

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = 17}

/-- The original fixed-owner mode binds all seventeen owner variables,
even if some of their source rods have weight zero. -/
theorem fixed_owner_identity (t : MapCertificate s g frame) (checked : t.check = true)
    (fixed : t.mode = .fixed) (I : Realization C hcount g) (i : Fin 17) :
    (t.sourceTransport.placement I).centerMap i.val =
      DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hcount (frameOwner frame i) := by
  have hm := (of_decide_eq_true checked : t.Valid).2.2.2.2
  simp only [ModeValid, fixed] at hm
  change I.site (t.center i.val) = _
  rw [hm i, I.owner_eq]

/-- Original centers, original responsibility anchors and original common
face witnesses now satisfy every finite source and priced-path premise. -/
theorem same_physical_map (t : MapCertificate s g frame) (I : Realization C hcount g) :
    (t.sourceTransport.placement I).centerMap =
      (t.auxiliaryTransport.placement I).centerMap ∧
    (t.sourceTransport.placement I).anchors =
      (t.auxiliaryTransport.placement I).anchors := ⟨rfl, rfl⟩

/-- The finite replay consumer. Only the genuinely continuous lower-bound
provider remains as an argument; every actual premise is constructed from
ONE real cover, ONE finite map and ONE finite angular frame. -/
theorem excludes (t : MapCertificate s g frame) (checked : t.check = true)
    (I : Realization C hcount g) (lower : s.ContinuousLower) : False := by
  have ht := (of_decide_eq_true checked : t.Valid)
  let sourceIncidence := t.sourceTransport.incidence ht.2.2.1 I
  let auxIncidence := t.auxiliaryTransport.incidence ht.2.2.2.1 I
  have hsource := sourceIncidence.normalizedPremises
  have haux := auxIncidence.normalizedPremises
  have hdomain := CompetitorGeometry.FramedIncidence.normalizedDomain (C := C) (hcount := hcount) ht.2.1
  have hsourceAnchor := sourceIncidence.normalizedAnchor ht.2.1
  have hauxAnchor := auxIncidence.normalizedAnchor ht.2.1
  have hsame : sourceIncidence.normalizedPlacement.centerMap =
      auxIncidence.normalizedPlacement.centerMap := rfl
  have hbound : upperRadius^2 < sourceIncidence.normalizedPlacement.energy s.data
      (CompetitorGeometry.FramedIncidence.centers C hcount frame) := by
    cases he : s.method with
    | deficitPathMoment =>
      have hl : s.PathMomentLower := by
        unfold DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport.Source.ContinuousLower at lower
        rw [he] at lower
        exact lower
      exact hl (CompetitorGeometry.FramedIncidence.centers C hcount frame)
        sourceIncidence.normalizedPlacement auxIncidence.normalizedPlacement
        C.coveringRadius hsame C.radius_nonneg C.below_upper.le hsource haux
        (s.paths_checked ht.1) (CompetitorGeometry.FramedIncidence.coordinates C hcount frame)
        hdomain hsourceAnchor hauxAnchor
    | deficitCopositive =>
      have hl : s.CopositiveLower := by
        unfold DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport.Source.ContinuousLower at lower
        rw [he] at lower
        exact lower
      exact hl (CompetitorGeometry.FramedIncidence.centers C hcount frame)
        sourceIncidence.normalizedPlacement C.coveringRadius C.radius_nonneg
        C.below_upper.le hsource (CompetitorGeometry.FramedIncidence.coordinates C hcount frame)
        hdomain hsourceAnchor
  exact DiskCovering.N27.Lower.Residual.Placement.excluded_of_energy_lower
    (DiskCovering.N27.Lower.Residual.Data.check_sound (of_decide_eq_true ht.1 : s.Valid).1)
    hsource C.radius_nonneg C.below_upper.le hbound

end
end MapCertificate

/-- Original-key metadata. The table index is the original map index;
`source` is the separate original source index. Input-binding/evaluation
of the 3311 concrete rows is intentionally not asserted in this module. -/
structure OriginalMap (sources : Fin 1155 → Source) where
  source : Fin 1155
  graph : Target 17 27
  frame : Energy.Graph.Exact.CyclicAngleTransport.Data 17
  transport : MapCertificate (sources source) graph frame

namespace OriginalMap
variable {sources : Fin 1155 → Source}

def Hit (row : OriginalMap sources) (actual : Target 17 27) : Prop :=
  row.graph.owner = actual.owner ∧
    ∀ a b, row.graph.edge a b = true → actual.edge a b = true

theorem replay {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count = 17)
    (rows : Fin 3311 → OriginalMap sources) (key : Fin 3311)
    (checked : (rows key).transport.check = true)
    (actual : Target 17 27) (hit : (rows key).Hit actual)
    (I : Realization C hcount actual)
    (lower : (sources (rows key).source).ContinuousLower) : False := by
  let t := (rows key).transport.weaken (h := actual)
  exact t.excludes
    ((rows key).transport.weaken_checked hit.1 hit.2 checked) I lower

end OriginalMap

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)
  (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)

/-- Compatibility names; the actual target is the common all-four-parent
provider, with no B17-specific construction or independent site map. -/
abbrev actualTarget (hcount : C.ownerCycle.count = 17)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) : Target 17 27 :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize

abbrev actualRealization (hcount : C.ownerCycle.count = 17)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) :
    Realization C hcount (actualTarget C D hcount hsize) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.realization C D hcount hsize

end








end DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport
