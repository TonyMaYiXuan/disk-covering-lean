module

public import DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
public import DiskCovering.N27.Lower.B16.Classification.B16NineSupportClassification
public import DiskCovering.N27.Lower.Classification.OneDeepGraph
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepData.Farkas
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Eight.Catalog
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.OneDeepOrdinary.Catalog
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Catalog
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.PathMoment.Catalog
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-! The entire B16 nine-shell one-deep finite responsibility domain.
Every clause keeps one physical source map. Ordinary, moment, path-moment
and literal path sources retain their own complete proved domains. -/
namespace DiskCovering.N27.Classification.B16OneDeepFinite
open Residual Exact BoundaryDihedral OneDeepCentralGenerator OneDeepGraph
open BoundarySourceRealization
set_option maxHeartbeats 0

abbrev Support := Fin 9 → Fin 16
abbrev Word := Fin 3522
abbrev Graph := OneDeepGraph.Graph 9
abbrev support := B16NineSupportClassification.support

def ownerLabel (i : Fin 16) : Fin 27 := ⟨i.val,by omega⟩
def centralLabel (i : Fin 10) : Fin 27 := ⟨16+i.val,by omega⟩
def shellLabel (j : Fin 9) : Fin 27 := centralLabel (OneDeepCentralGenerator.shellLabel j)
def deepLabel : Fin 27 := centralLabel (OneDeepCentralGenerator.deepLabel 9)

def outerFaces (w : Word) : Finset (Finset ℕ) :=
  Finset.univ.image (fun j : Fin 9 =>
    {(shellLabel j).val,(shellLabel (finRotate 9 j)).val,(ownerLabel (support w j)).val})
def ownerEdges : Finset (Finset ℕ) :=
  Finset.univ.image (fun i : Fin 16 => {(ownerLabel i).val,(ownerLabel (finRotate 16 i)).val})
def targetFaces (w : Word) (need : List (Fin 10×Fin 10)) : Finset (Finset ℕ) :=
  outerFaces w∪ownerEdges∪need.toFinset.image
    (fun p => {(centralLabel p.1).val,(centralLabel p.2).val})

def plainEntries : Fin 626 → GeneralOrdinaryPhysical.Entry 16 :=
  Fin.addCases (m := 208) (n := 418) AdditionalOrdinary.B16Eight.entries
    (Fin.addCases (m := 397) (n := 21)
      AdditionalOrdinary.B16OneDeepOrdinary.entries AdditionalOrdinary.B16Moment.entries)

theorem plain_checked (i : Fin 626) : (plainEntries i).check (upperRadiusQ^2)=true := by
  refine Fin.addCases (m := 208) (n := 418) ?_ ?_ i
  · intro j
    simpa only [plainEntries, Fin.addCases_left] using AdditionalOrdinary.B16Eight.actual_check j
  · intro j
    refine Fin.addCases (m := 397) (n := 21) ?_ ?_ j
    · intro j
      simpa only [plainEntries, Fin.addCases_right, Fin.addCases_left] using AdditionalOrdinary.B16OneDeepOrdinary.actual_check j
    · intro j
      simpa only [plainEntries, Fin.addCases_right] using AdditionalOrdinary.B16Moment.actual_check j

def plainData : Fin 626 → Residual.Data :=
  Fin.addCases (m := 208) (n := 418) AdditionalOrdinary.B16Eight.data
    (Fin.addCases (m := 397) (n := 21)
      AdditionalOrdinary.B16OneDeepOrdinary.data AdditionalOrdinary.B16Moment.data)

theorem plainData_binding (i : Fin 626) : plainData i = (plainEntries i).certificate.data := by
  refine Fin.addCases (m := 208) (n := 418) ?_ ?_ i
  · intro j
    have selected : plainEntries (Fin.castAdd 418 j) = AdditionalOrdinary.B16Eight.entries j := by
      simp only [plainEntries, Fin.addCases_left]
    rw [selected]
    simpa only [plainData, Fin.addCases_left] using AdditionalOrdinary.B16Eight.data_binding j
  · intro j
    refine Fin.addCases (m := 397) (n := 21) ?_ ?_ j
    · intro j
      have selected : plainEntries (Fin.natAdd 208 (Fin.castAdd 21 j)) = AdditionalOrdinary.B16OneDeepOrdinary.entries j := by
        simp only [plainEntries, Fin.addCases_right, Fin.addCases_left]
      rw [selected]
      simpa only [plainData, Fin.addCases_right, Fin.addCases_left] using AdditionalOrdinary.B16OneDeepOrdinary.data_binding j
    · intro j
      have selected : plainEntries (Fin.natAdd 208 (Fin.natAdd 397 j)) = AdditionalOrdinary.B16Moment.entries j := by
        simp only [plainEntries, Fin.addCases_right]
      rw [selected]
      simpa only [plainData, Fin.addCases_right] using AdditionalOrdinary.B16Moment.data_binding j

inductive Source
  | plain (i : Fin 626)
  | path (i : Fin 5)
  | farkas (i : Fin 1752)
  deriving DecidableEq

def Source.data : Source → Residual.Data
  | .plain i => plainData i
  | .path i => AdditionalOrdinary.B16PathMoment.data i
  | .farkas i => (B16OneDeepData.Farkas.entries i).data

structure Clause where
  word : Word
  need : List (Fin 10×Fin 10)
  source : Source
  reverse : Bool
  shift : Fin 16
  centers : List ℕ
  images : List (Fin 3 → Fin 27)

def Clause.relative (s : Clause) : BoundaryDihedral.Data 16 9 := ⟨s.reverse,s.shift,false,0⟩
def Clause.mapping (s : Clause) : SourceGraphMap.Map 27 where
  center := fun v => BoundarySourceRealization.label (s.centers.getD v 0)
  image := fun f => s.images.getD f ![0,0,0]
def Clause.faces (s : Clause) := targetFaces s.word s.need
def Clause.supported (s : Clause) (G : Graph) : Bool := s.need.all (fun p => decide (p∈G))

def Clause.check (s : Clause) : Bool :=
  decide (s.centers.length=s.source.data.geometry.N ∧
    s.images.length=s.source.data.geometry.faces.length ∧
    (∀ v∈s.centers,v<27) ∧ (∀ p∈s.need,p.1<p.2)) &&
  B15B16FramedMapChecks.check s.mapping
    (B15B16FramedMapChecks.canonical (owner s.relative) s.faces) s.source.data

theorem Clause.mapping_checked (s : Clause) (h : s.check=true)
    (r : BoundaryDihedral.Data 16 9) :
    s.mapping.check (faceGraph (ownerEquiv (by decide) r)
      (frame (compose r s.relative)) s.faces) s.source.data=true :=
  B15B16FramedMapChecks.dihedral_check (by decide) (by decide) (by decide)
    s.mapping s.source.data r s.relative s.faces (Bool.and_eq_true_iff.mp h).2

def Allowed (w : Word) (a c : Fin 9) : Prop :=
  (finRotate 9 a=c ∨ finRotate 9 c=a) ∨
    (Disjoint (OneDeepDiagram.incidentOwners (support w) a)
      (OneDeepDiagram.incidentOwners (support w) c) ∧
      ∀ o∈OneDeepDiagram.incidentOwners (support w) a,
      ∀ p∈OneDeepDiagram.incidentOwners (support w) c,
        ShortPaths.cyclicSpan o p≤6)
instance (w : Word) (a c : Fin 9) : Decidable (Allowed w a c) :=
  decidable_of_iff
    ((decide (finRotate 9 a=c ∨ finRotate 9 c=a) ||
      (decide (Disjoint (OneDeepDiagram.incidentOwners (support w) a)
          (OneDeepDiagram.incidentOwners (support w) c)) &&
        (OneDeepDiagram.incidentOwners (support w) a).checkAll (fun o =>
          (OneDeepDiagram.incidentOwners (support w) c).checkAll (fun p =>
            decide (ShortPaths.cyclicSpan o p≤6))))) = true)
    (by simp [Allowed, Bool.or_eq_true, Bool.and_eq_true])

def admissible (w : Word) (G : Graph) : Bool :=
  decide (Function.Injective (support w) → 7≤(OneDeepGraph.neighbors G).card) &&
    G.checkAll (fun p =>
      decide (∀ ha : p.1.val<9, ∀ hc : p.2.val<9, Allowed w ⟨p.1.val,ha⟩ ⟨p.2.val,hc⟩))

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=16)

theorem Source.excluded (s : Source)
    (frame : CyclicAngleTransport.Data 16) (hf : frame.Valid)
    (I : CompetitorGeometry.FramedIncidence C hc s.data frame) : False := by
  cases s with
  | plain i =>
      apply GeneralOrdinaryActual.excluded C hc (plainEntries i) (plain_checked i) frame hf
      simpa only [Source.data,plainData_binding i] using I
  | path i => exact AdditionalOrdinary.B16PathMoment.excluded C hc i frame hf I
  | farkas i =>
      exact (B16OneDeepData.Farkas.entries i).excluded
        (B16OneDeepData.Farkas.checked i) C hc frame hf I

theorem Clause.excluded (s : Clause) (hs : s.check=true) (r : BoundaryDihedral.Data 16 9)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin 16,vertex (ownerLabel j)=CompetitorGeometry.owner C hc (owner r j))
    (hf : FacesRealized C vertex s.faces) : False := by
  let actual := facesRealization C hc (ownerEquiv (by decide) r)
    (frame (compose r s.relative)) s.faces vertex (by
      intro j
      have he : BoundarySourceRealization.ownerLabel j=ownerLabel j := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (by have := j.isLt;omega)
      rw [he]
      exact ho j) hf
  exact Source.excluded C hc s.source (frame (compose r s.relative))
    (CyclicAngleTransport.Data.check_sound (frame_check (by decide) (by decide) _))
    (actual.incidence s.mapping s.source.data (s.mapping_checked hs r))

end
end DiskCovering.N27.Classification.B16OneDeepFinite
