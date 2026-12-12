module

public import DiskCovering.N27.Lower.Residual.SourceBatch
meta import DiskCovering.N27.Lower.Residual.SourceBatch
public import DiskCovering.N27.Lower.Residual.FramedSourceExclusion
meta import DiskCovering.N27.Lower.Residual.FramedSourceExclusion
public import DiskCovering.N27.Lower.Residual.PhaseBatchDomain
meta import DiskCovering.N27.Lower.Residual.PhaseBatchDomain

@[expose] public section

/-! Heterogeneous original-key batches of continuous sources and actual
paths. The old SourceBatch.checkIndexed and SourcePhysical.check are used
unchanged. Full-reference transport is the only permission to change the
weight vector of a closed piece; positive-scope sources retain their own
required-arm predicate. No list of source keys implies graph coverage. -/
namespace DiskCovering.N27.Lower.Residual.PhaseBatch
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.N27.Lower.Residual.PhaseLeaf DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.CompetitorGeometry

structure Key where
  library : String
  sourceIndex : ℕ
  piece : Option ℕ
  deriving DecidableEq, Repr

/-- The same maintained cyclic checker, at the second phase dimension. -/
theorem check_seventeen : SourcePathDomain.Cyclic.check 17 = true := by native_decide

structure Packed where
  dimension : ℕ
  free : ℕ
  rods : ℕ
  pairs : ℕ
  projections : ℕ
  rank : ℕ
  pathRows : ℕ
  cutRows : ℕ
  /-- The actual graph map realizes this original reference once. -/
  source : Data
  physical : DiskCovering.N27.Lower.Residual.SourcePhysical.Certificate dimension free rods pairs projections rank (pathRows+cutRows)
  augmentation : Data
  transport : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate source augmentation
  rules : Fin pathRows → Rule augmentation (dimension+1)
  cuts : Fin cutRows → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (dimension+1)
  scale : ℤ

namespace Packed

def asSourceBatch (s : Packed) : DiskCovering.N27.Lower.Residual.SourceBatch.Packed :=
  ⟨s.dimension, s.free, s.rods, s.pairs, s.projections, s.rank,
    s.pathRows+s.cutRows, s.physical⟩

def pathCertificate (s : Packed) :
    DiskCovering.N27.Lower.Residual.PhaseBatchDomain.Certificate s.dimension s.pathRows s.cutRows s.pairs where
  data := s.augmentation
  rules := s.rules
  cut := s.cuts
  system := s.physical.phase.system
  model := s.physical.phase.model
  pair := s.physical.harmonic.pairs
  scale := s.scale

def PremiseBinding (s : Packed) : Prop :=
  s.source = s.physical.data ∨
    (s.source.positiveScope = false ∧ s.source.geometry = s.physical.data.geometry)

instance (s : Packed) : Decidable s.PremiseBinding := by
  unfold PremiseBinding
  infer_instance

def localCheck (s : Packed) : Bool :=
  s.pathCertificate.check && s.transport.check &&
    SourcePathDomain.Cyclic.check (s.dimension+1) && decide s.PremiseBinding

def check (s : Packed) (target : ℚ) : Bool := s.physical.check target && s.localCheck

noncomputable section

theorem physical_premises (s : Packed) (h : s.PremiseBinding)
    {actualCount : ℕ} (C : Fin actualCount → Point) (p : Placement actualCount)
    (radius : ℝ) (hp : p.Premises s.source C radius) :
    p.Premises s.physical.data C radius := by
  rcases h with he | ⟨hfull, hgeometry⟩
  · simpa only [he] using hp
  · exact DiskCovering.N27.Lower.Residual.Placement.transport_full hfull hgeometry hp

/-- A conditioned source uses one physical placement for the selected energy arms
and an independent proof of every original difference row on the same turn vector.
Ancestral cuts are part of the quantified rows. -/
theorem excludes_of_arms_and_rows (s : Packed) (target : ℚ)
    (checked : s.check target = true) {actualCount : ℕ} (C : Fin actualCount → Point)
    (p : Placement actualCount) (radius : ℝ) (x : RVec s.dimension)
    (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (harm : ∀ e, s.physical.data.Required (s.physical.rawRod e) →
      sqDist (p.position C (s.physical.data.geometry.endpoints (s.physical.rawRod e)).1)
        (p.position C (s.physical.data.geometry.endpoints (s.physical.rawRod e)).2) ≤ radius^2)
    (hangle : ∀ i : Fin (s.dimension+1), p.anchors i.val =
      unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (hrows : ∀ i, (s.pathCertificate.row i).Holds (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (htarget : radius^2 ≤ (target : ℝ)) : False := by
  have hc : s.physical.check target = true ∧ s.pathCertificate.check = true ∧
      s.transport.check = true ∧ SourcePathDomain.Cyclic.check (s.dimension+1) = true ∧ s.PremiseBinding := by
    simpa only [check, localCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using checked
  apply s.physical.check_sound_on_arms target hc.1 C p radius x harm
  · intro i
    simpa only [SourcePhysical.Certificate.radians, unitPoint,
      DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint, one_mul] using hangle i
  · exact (s.pathCertificate.domains_of_rows hc.2.1 hc.2.2.2.1 x hcyclic hrows).1
  · exact htarget

/-- Consume all original paths and the explicitly selected closed cuts on
the SAME source, augmented placement, anchors and lifted angle vector. -/
theorem excludes_on_cuts (s : Packed) (target : ℚ) (checked : s.check target = true)
    {actualCount : ℕ} (C : Fin actualCount → Point)
    (p aux : Placement actualCount) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hp : p.Premises s.source C radius) (haux : aux.Premises s.augmentation C radius)
    (x : RVec s.dimension) (hcyclic : SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x))
    (hangle : ∀ i : Fin (s.dimension+1), p.anchors i.val =
      unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (hauxangle : ∀ i : Fin (s.dimension+1), aux.anchors i.val =
      unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i))
    (hcut : s.pathCertificate.CutDomain x) (htarget : radius^2 ≤ (target : ℝ)) : False := by
  have hc : s.physical.check target = true ∧ s.pathCertificate.check = true ∧
      s.transport.check = true ∧ SourcePathDomain.Cyclic.check (s.dimension+1) = true ∧ s.PremiseBinding := by
    simpa only [check, localCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using checked
  apply s.excludes_of_arms_and_rows target checked C p radius x hcyclic
  · intro e he
    exact s.physical_premises hc.2.2.2.2 C p radius hp (s.physical.rawRod e) he
  · exact hangle
  · exact s.pathCertificate.row_holds hc.2.1 hc.2.2.2.1 C aux radius hr hrU haux
      x hcyclic hauxangle hcut
  · exact htarget

/-- An ordinary source has no angular branch assumption. -/
theorem cyclic_excluded (s : Packed) (checked : s.check (upperRadiusQ^2) = true)
    (noCuts : s.cutRows = 0) : CyclicAugmentedExclusion s.dimension s.source s.augmentation := by
  intro actualCount centers p aux radius hr hrU hp haux x hcyclic hangle hauxangle
  apply s.excludes_on_cuts (upperRadiusQ^2) checked centers p aux radius
    hr hrU hp haux x hcyclic hangle hauxangle
  · intro i
    have hi := i.isLt
    omega
  · simpa only [pow_two, upperRadius, Rat.cast_mul] using mul_self_le_mul_self hr hrU

/-- Actual ordinary-source contradiction; no continuous-domain premise is
left over, and all augmentation is derived from the same FramedIncidence. -/
theorem framed_competitor_excluded (s : Packed)
    (checked : s.check (upperRadiusQ^2) = true) (noCuts : s.cutRows = 0)
    {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count=s.dimension+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (s.dimension+1)) (checkedFrame : frame.check=true)
    (I : FramedIncidence C hcount s.source frame) : False := by
  have htransport : s.transport.check = true := by
    have h : s.physical.check (upperRadiusQ^2) = true ∧ s.pathCertificate.check = true ∧
        s.transport.check = true ∧ SourcePathDomain.Cyclic.check (s.dimension+1) = true ∧ s.PremiseBinding := by
      simpa only [check, localCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using checked
    exact h.2.2.1
  exact excluded_of_framed_augmentation s.transport htransport
    (s.cyclic_excluded checked noCuts) C hcount frame checkedFrame I

end
end Packed

/-- The exact old indexed source checker is the first conjunct. -/
def checkIndexed {size : ℕ} (original : Key → Option Data)
    (key : Fin size → Key) (target : ℚ) (entries : Fin size → Packed) : Bool :=
  DiskCovering.N27.Lower.Residual.SourceBatch.checkIndexed original key target (fun i => (entries i).asSourceBatch) &&
    (List.finRange size).all (fun i => (entries i).localCheck)

theorem indexedEntry {size : ℕ} (original : Key → Option Data)
    (key : Fin size → Key) (target : ℚ) (entries : Fin size → Packed)
    (checked : checkIndexed original key target entries = true) (i : Fin size) :
    original (key i) = some (entries i).physical.data ∧
      (entries i).check target = true := by
  simp only [checkIndexed, Bool.and_eq_true] at checked
  have hi := DiskCovering.N27.Lower.Residual.SourceBatch.indexedEntry original key target
    (fun j => (entries j).asSourceBatch) checked.1 i
  have hl := List.all_eq_true.mp checked.2 i (List.mem_finRange i)
  refine ⟨hi.1, ?_⟩
  simp only [Packed.check, Bool.and_eq_true]
  exact ⟨hi.2, hl⟩

/-- Assemble separately evaluated actual entries without recomputing their
large harmonic and trigonometric checks at the chunk level. -/
theorem checkIndexed_of_entries {size : ℕ} (original : Key → Option Data)
    (key : Fin size → Key) (target : ℚ) (entries : Fin size → Packed)
    (binding : ∀ i, original (key i) = some (entries i).physical.data)
    (checked : ∀ i, (entries i).check target = true) :
    checkIndexed original key target entries = true := by
  simp only [checkIndexed, DiskCovering.N27.Lower.Residual.SourceBatch.checkIndexed, Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro i _
    have hi := checked i
    simp only [Packed.check, Bool.and_eq_true] at hi
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (binding i), hi.1⟩
  · apply List.all_eq_true.mpr
    intro i _
    have hi := checked i
    simp only [Packed.check, Bool.and_eq_true] at hi
    exact hi.2

noncomputable section

theorem indexed_framed_excluded {size : ℕ} (original : Key → Option Data)
    (key : Fin size → Key) (entries : Fin size → Packed)
    (checked : checkIndexed original key (upperRadiusQ^2) entries = true)
    (i : Fin size) (noCuts : (entries i).cutRows = 0)
    {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count=(entries i).dimension+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data ((entries i).dimension+1))
    (checkedFrame : frame.check=true)
    (I : FramedIncidence C hcount (entries i).source frame) : False :=
  (entries i).framed_competitor_excluded
    (indexedEntry original key (upperRadiusQ^2) entries checked i).2 noCuts
    C hcount frame checkedFrame I

end
end DiskCovering.N27.Lower.Residual.PhaseBatch
