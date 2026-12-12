module

public import DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
public import DiskCovering.N27.Lower.B16.K9.SupportClassification
public import DiskCovering.N27.Lower.Classification.OneDeepGraph
public import DiskCovering.N27.Lower.B16.OneDeep.Data.Farkas
public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.Eight.Catalog
public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.OneDeepOrdinary.Catalog
public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.Moment.Part04
public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Catalog
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N27.Lower.Residual.CompactSourceMapImages

@[expose] public section

section
/-! The entire B16 nine-shell one-deep finite responsibility domain.
Every clause keeps one physical source map. Ordinary, moment, path-moment
and literal path sources retain their own complete proved domains. -/
namespace DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite
open DiskCovering.N27.Root (upperRadiusQ)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator DiskCovering.N27.Lower.Classification.OneDeepGraph
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization
set_option maxHeartbeats 0

abbrev Support := Fin 9 → Fin 16
abbrev Word := Fin 3522
abbrev Graph := DiskCovering.N27.Lower.Classification.OneDeepGraph.Graph 9
abbrev support := K9.Classification.B16NineSupportClassification.support

def ownerLabel (i : Fin 16) : Fin 27 := ⟨i.val,by omega⟩
def centralLabel (i : Fin 10) : Fin 27 := ⟨16+i.val,by omega⟩
def shellLabel (j : Fin 9) : Fin 27 := centralLabel (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel j)
def deepLabel : Fin 27 := centralLabel (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel 9)

def outerFaces (w : Word) : Finset (Finset ℕ) :=
  Finset.univ.image (fun j : Fin 9 =>
    {(shellLabel j).val,(shellLabel (finRotate 9 j)).val,(ownerLabel (support w j)).val})
def ownerEdges : Finset (Finset ℕ) :=
  Finset.univ.image (fun i : Fin 16 => {(ownerLabel i).val,(ownerLabel (finRotate 16 i)).val})
def targetFaces (w : Word) (need : List (Fin 10×Fin 10)) : Finset (Finset ℕ) :=
  outerFaces w∪ownerEdges∪need.toFinset.image
    (fun p => {(centralLabel p.1).val,(centralLabel p.2).val})

def plainEntries : Fin 626 → Residual.GeneralOrdinaryPhysical.Entry 16 :=
  Fin.addCases (m := 208) (n := 418) Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.entries
    (Fin.addCases (m := 397) (n := 21)
      Elimination.AdditionalOrdinary.OneDeepOrdinary.Residual.B16OneDeepOrdinary.entries Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.entries)

theorem plain_checked (i : Fin 626) : (plainEntries i).check (upperRadiusQ^2)=true := by
  refine Fin.addCases (m := 208) (n := 418) ?_ ?_ i
  · intro j
    simpa only [plainEntries, Fin.addCases_left] using Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.actual_check j
  · intro j
    refine Fin.addCases (m := 397) (n := 21) ?_ ?_ j
    · intro j
      simpa only [plainEntries, Fin.addCases_right, Fin.addCases_left] using Elimination.AdditionalOrdinary.OneDeepOrdinary.Residual.B16OneDeepOrdinary.actual_check j
    · intro j
      simpa only [plainEntries, Fin.addCases_right] using Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.actual_check j

def plainData : Fin 626 → DiskCovering.N27.Lower.Residual.Data :=
  Fin.addCases (m := 208) (n := 418) Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.data
    (Fin.addCases (m := 397) (n := 21)
      Elimination.AdditionalOrdinary.OneDeepOrdinary.Residual.B16OneDeepOrdinary.data Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.data)

theorem plainData_binding (i : Fin 626) : plainData i = (plainEntries i).certificate.data := by
  refine Fin.addCases (m := 208) (n := 418) ?_ ?_ i
  · intro j
    have selected : plainEntries (Fin.castAdd 418 j) = Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.entries j := by
      simp only [plainEntries, Fin.addCases_left]
    rw [selected]
    simpa only [plainData, Fin.addCases_left] using Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.data_binding j
  · intro j
    refine Fin.addCases (m := 397) (n := 21) ?_ ?_ j
    · intro j
      have selected : plainEntries (Fin.natAdd 208 (Fin.castAdd 21 j)) = Elimination.AdditionalOrdinary.OneDeepOrdinary.Residual.B16OneDeepOrdinary.entries j := by
        simp only [plainEntries, Fin.addCases_right, Fin.addCases_left]
      rw [selected]
      simpa only [plainData, Fin.addCases_right, Fin.addCases_left] using Elimination.AdditionalOrdinary.OneDeepOrdinary.Residual.B16OneDeepOrdinary.data_binding j
    · intro j
      have selected : plainEntries (Fin.natAdd 208 (Fin.natAdd 397 j)) = Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.entries j := by
        simp only [plainEntries, Fin.addCases_right]
      rw [selected]
      simpa only [plainData, Fin.addCases_right] using Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.data_binding j

inductive Source
  | plain (i : Fin 626)
  | path (i : Fin 5)
  | farkas (i : Fin 1752)
  deriving DecidableEq

def Source.data : Source → DiskCovering.N27.Lower.Residual.Data
  | .plain i => plainData i
  | .path i => Elimination.AdditionalOrdinary.PathMoment.Residual.B16PathMoment.data i
  | .farkas i => (Data.Classification.B16OneDeepData.Farkas.entries i).data

structure Clause where
  word : Word
  need : List (Fin 10×Fin 10)
  source : Source
  reverse : Bool
  shift : Fin 16
  centers : List ℕ
  images : List (Fin 3 → Fin 27)

def Clause.relative (s : Clause) : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 16 9 := ⟨s.reverse,s.shift,false,0⟩
def Clause.mapping (s : Clause) : Residual.SourceGraphMap.Map 27 where
  center := fun v => DiskCovering.N27.Lower.Classification.BoundarySourceRealization.label (s.centers.getD v 0)
  image := fun f => s.images.getD f ![0,0,0]
def Clause.faces (s : Clause) := targetFaces s.word s.need
def Clause.supported (s : Clause) (G : Graph) : Bool := s.need.all (fun p => decide (p∈G))

def Clause.check (s : Clause) : Bool :=
  decide (s.centers.length=s.source.data.geometry.N ∧
    s.images.length=s.source.data.geometry.faces.length ∧
    (∀ v∈s.centers,v<27) ∧ (∀ p∈s.need,p.1<p.2)) &&
  DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.check s.mapping
    (DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.canonical (owner s.relative) s.faces) s.source.data

theorem Clause.mapping_checked (s : Clause) (h : s.check=true)
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 16 9) :
    s.mapping.check (faceGraph (ownerEquiv (by decide) r)
      (frame (compose r s.relative)) s.faces) s.source.data=true :=
  DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.dihedral_check (by decide) (by decide) (by decide)
    s.mapping s.source.data r s.relative s.faces (Bool.and_eq_true_iff.mp h).2

def Allowed (w : Word) (a c : Fin 9) : Prop :=
  (finRotate 9 a=c ∨ finRotate 9 c=a) ∨
    (Disjoint (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incidentOwners (support w) a)
      (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incidentOwners (support w) c) ∧
      ∀ o∈DiskCovering.N27.Lower.Classification.OneDeepDiagram.incidentOwners (support w) a,
      ∀ p∈DiskCovering.N27.Lower.Classification.OneDeepDiagram.incidentOwners (support w) c,
        DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan o p≤6)
instance (w : Word) (a c : Fin 9) : Decidable (Allowed w a c) :=
  decidable_of_iff
    ((decide (finRotate 9 a=c ∨ finRotate 9 c=a) ||
      (decide (Disjoint (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incidentOwners (support w) a)
          (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incidentOwners (support w) c)) &&
        (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incidentOwners (support w) a).checkAll (fun o =>
          (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incidentOwners (support w) c).checkAll (fun p =>
            decide (DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan o p≤6))))) = true)
    (by simp [Allowed, Bool.or_eq_true, Bool.and_eq_true])

def admissible (w : Word) (G : Graph) : Bool :=
  decide (Function.Injective (support w) → 7≤(DiskCovering.N27.Lower.Classification.OneDeepGraph.neighbors G).card) &&
    G.checkAll (fun p =>
      decide (∀ ha : p.1.val<9, ∀ hc : p.2.val<9, Allowed w ⟨p.1.val,ha⟩ ⟨p.2.val,hc⟩))

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=16)

theorem Source.excluded (s : Source)
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data 16) (hf : frame.Valid)
    (I : Residual.CompetitorGeometry.FramedIncidence C hc s.data frame) : False := by
  cases s with
  | plain i =>
      apply Residual.GeneralOrdinaryActual.excluded C hc (plainEntries i) (plain_checked i) frame hf
      simpa only [Source.data,plainData_binding i] using I
  | path i => exact Elimination.AdditionalOrdinary.PathMoment.Residual.B16PathMoment.excluded C hc i frame hf I
  | farkas i =>
      exact (Data.Classification.B16OneDeepData.Farkas.entries i).excluded
        (Data.Classification.B16OneDeepData.Farkas.checked i) C hc frame hf I

theorem Clause.excluded (s : Clause) (hs : s.check=true) (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 16 9)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin 16,vertex (ownerLabel j)=Residual.CompetitorGeometry.owner C hc (owner r j))
    (hf : FacesRealized C vertex s.faces) : False := by
  let actual := facesRealization C hc (ownerEquiv (by decide) r)
    (frame (compose r s.relative)) s.faces vertex (by
      intro j
      have he : DiskCovering.N27.Lower.Classification.BoundarySourceRealization.ownerLabel j=ownerLabel j := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (by have := j.isLt;omega)
      rw [he]
      exact ho j) hf
  exact Source.excluded C hc s.source (frame (compose r s.relative))
    (DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (frame_check (by decide) (by decide) _))
    (actual.incidence s.mapping s.source.data (s.mapping_checked hs r))

end
end DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite
end

section
namespace DiskCovering.N27.Lower.B16.OneDeep.Classification.CompactB16OneDeepTables
open DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite
open Residual.PhaseClosure.CompactSourcesCodec Residual.CompactGeneralOrdinary

def source : Parser Source := do
  match ← nat with
  | 0 => return .plain (← fin 626)
  | 1 => return .path (← fin 5)
  | 2 => return .farkas (← fin 1752)
  | _ => reject

def clause : Parser Clause := do
  let word ← fin 3522
  let need ← list (pair (fin 10) (fin 10))
  let src ← source
  let reverse ← bool
  let shift ← fin 16
  let centerLabels ← list (fin 27)
  let centers := centerLabels.map Fin.val
  let images := Residual.CompactSourceMapImages.images src.data centers
  pure ⟨word,need,src,reverse,shift,centers,images⟩

structure Tables where
  clauses : Fin 7417 → Clause
  domains : Fin 3522 → List (Fin 7417)

def empty : Tables :=
  ⟨fun _ => ⟨0,[],.plain 0,false,0,[],[]⟩,fun _ => []⟩

def document : Parser Tables := do
  let version ← nat
  if version ≠ 1 then reject else
    return ⟨← vector 7417 clause,← vector 3522 (list (fin 7417))⟩

def decode (code : String) := parseCompressed document code

end DiskCovering.N27.Lower.B16.OneDeep.Classification.CompactB16OneDeepTables
end
