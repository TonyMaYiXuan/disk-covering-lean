module

public import DiskCovering.N27.Lower.B15.HighAnnulus
public import DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Catalog
public import DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
public import DiskCovering.N27.Lower.Classification.OneDeepGraph
public import DiskCovering.N27.Lower.Classification.LocalFaceObstruction
public import DiskCovering.N27.Lower.Residual.ActualPathFarkas
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Catalog
public import DiskCovering.N27.Lower.B15.Elimination.AdditionalOrdinary.OneDeep.Catalog
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N27.Lower.Residual.CompactSourceMapImages
public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.Exact.Certificate.TwoDeepGraph
public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

section
/-! The two original B15 outer-state grammars.  At k=11 the unique
possible ear is the only parameter.  At k=10 one actual auxiliary site
(label 25) replaces a contiguous length-two or length-three part of one
owner fan; label 26 remains the unique deep site in both grammars. -/

namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepOuter
open DiskCovering.N27.Root (upperRadiusQ)
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure State (k : ℕ) where
  ear : EarChoice
  root : Fin k
  offset : ℕ
  length : ℕ
  deriving DecidableEq, Repr

def chain {k : ℕ} (w : Word k) (e : EarChoice) (j : Fin k) : List (Fin 15) :=
  ((List.range (w j+1)).map (fun t =>
    (⟨((support w j).val+t)%15,Nat.mod_lt _ (by decide)⟩ : Fin 15))).filter
      (fun a => decide (e≠some a))

def pairs {α : Type*} : List α → List (α×α)
  | [] => []
  | [_] => []
  | a::b::xs => (a,b)::pairs (b::xs)

def fanFaces {k : ℕ} (w : Word k) (s : State k) (j : Fin k) : List (Finset ℕ) :=
  ((pairs (chain w s.ear j)).zipIdx).filterMap (fun pt =>
    if k=10 ∧ j=s.root ∧ s.offset≤pt.2 ∧ pt.2<s.offset+s.length then none
    else some {15+(finRotate k j).val,pt.1.1.val,pt.1.2.val})

def pocketBoundary {k : ℕ} (w : Word k) (s : State k) : List ℕ :=
  (15+(finRotate k s.root).val)::
    ((chain w s.ear s.root).drop s.offset |>.take (s.length+1)).map Fin.val

def pocketFaces {k : ℕ} (w : Word k) (s : State k) : List (Finset ℕ) :=
  if k=10 then
    let boundary := pocketBoundary w s
    (pairs (boundary++boundary.take 1)).map (fun p => {p.1,p.2,25})
  else []

def outerFaces {k : ℕ} (w : Word k) (s : State k) : Finset (Finset ℕ) :=
  supportFaces w ∪
    ((List.finRange k).flatMap (fanFaces w s)).toFinset ∪
    (pocketFaces w s).toFinset ∪ earFaces s.ear

def ears : List EarChoice := none::(List.finRange 15).map some

def states {k : ℕ} (hk : 0<k) (w : Word k) : List (State k) :=
  ((ears.filter (fun e => decide (GoodSupport (present e) w))).flatMap (fun e =>
    if k=11 then [{ear:=e,root:=⟨0,hk⟩,offset:=0,length:=0}]
    else if k=10 then (List.finRange k).flatMap (fun j =>
      [2,3].flatMap (fun gap =>
        (List.range ((chain w e j).length-gap)).map (fun offset =>
          {ear:=e,root:=j,offset:=offset,length:=gap})))
    else []))

def elevenState (e : EarChoice) : State 11 := ⟨e,0,0,0⟩

theorem elevenState_mem (w : Word 11) (e : EarChoice)
    (he : GoodSupport (present e) w) : elevenState e∈states (by decide) w := by
  have hear : e∈ears := by
    cases e with
    | none => simp [ears]
    | some a => simp [ears,List.mem_finRange]
  apply List.mem_flatMap.mpr
  refine ⟨e,List.mem_filter.mpr ⟨hear,decide_eq_true he⟩,?_⟩
  simp [elevenState]

def elevenFormat (w : Word 11) : Bool :=
  DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.format (by decide) w && decide (∀ e : EarChoice,
    GoodSupport (present e) w →
    outerFaces w (elevenState e)=DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.annulus (by decide) w e)

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} {w : Word 11}
variable (D : ActualBoundaryDiagram C (support w))
variable (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 11)
variable (hr : D.relabel=DiskCovering.N27.Lower.Exact.BoundaryDihedral.toBoundary (of_decide_eq_true (rfl : decide ((15 : Nat) ≤ 17) = true))
  (of_decide_eq_true (rfl : decide ((3 : Nat) ≤ 15) = true)) (of_decide_eq_true (rfl : decide ((11 : Nat) ≤ 17) = true)) r)

include hr in
theorem eleven_actual (ha : C.outsideBlock.card=0) (hformat : elevenFormat w=true)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ a,vertex (ownerLabel a)=D.owner a)
    (hs : ∀ j,vertex (shellLabel (Nat.le_refl 11) j)=D.shell j) :
    ∃ s∈states (Nat.zero_lt_succ 10) w,
      DiskCovering.N27.Lower.Classification.BoundarySourceRealization.FacesRealized C vertex (outerFaces w s) := by
  obtain ⟨e,he,hear⟩ := DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.actual_choice D (by decide) r hr
  have hg := DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.good_support D e he
  refine ⟨elevenState e,elevenState_mem w e hg,?_⟩
  have h := (Bool.and_eq_true_iff.mp hformat).2
  rw [(of_decide_eq_true h) e hg]
  exact DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.annulus_realized D (by decide) (by decide) e he
    (Bool.and_eq_true_iff.mp hformat).1 vertex ho hs ha hear

end
end DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepOuter
end

section
/-! Common finite certificates for both remaining B15 single-deep
parents.  Each clause lists necessary actual edges and keeps one source
center map and one common image per face hub.  All continuous sources
retain their original positive/full scope.  Local cuts use the same
injective map of the 27 physical labels. -/
namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator
set_option maxHeartbeats 0

abbrev Pair := Fin 27×Fin 27

def pairFaces (need : List Pair) : Finset (Finset ℕ) :=
  need.toFinset.image (fun p => {p.1.val,p.2.val})

def pairGraph (need : List Pair) (a b : Fin 27) : Bool :=
  decide (a≠b) && need.any (fun p => decide ((p.1=a ∧ p.2=b) ∨ (p.1=b ∧ p.2=a)))

def ordinaryEntries (i : Fin 523) : Residual.GeneralOrdinaryPhysical.Entry 15 :=
  Fin.addCases (m := 87) (n := 436) (motive := fun _ => Residual.GeneralOrdinaryPhysical.Entry 15)
    (fun j => Elimination.Ordinary.Residual.B15Ordinary.entries ⟨j.val,by omega⟩) Elimination.AdditionalOrdinary.OneDeep.Residual.B15OneDeep.entries i

theorem ordinary_checked (i : Fin 523) :
    (ordinaryEntries i).check (DiskCovering.N27.Root.upperRadiusQ^2)=true := by
  refine Fin.addCases (m := 87) (n := 436)
    (motive := fun j => (ordinaryEntries j).check (DiskCovering.N27.Root.upperRadiusQ^2) = true) ?_ ?_ i
  · intro j
    simpa only [ordinaryEntries, Fin.addCases_left] using Elimination.Ordinary.Residual.B15Ordinary.actual_check ⟨j.val,by omega⟩
  · intro j
    simpa only [ordinaryEntries, Fin.addCases_right] using Elimination.AdditionalOrdinary.OneDeep.Residual.B15OneDeep.actual_check j

/-- The finite census reads only the unique lightweight physical data pool. -/
def ordinaryData (i : Fin 523) : DiskCovering.N27.Lower.Residual.Data :=
  Fin.addCases (m := 87) (n := 436) (motive := fun _ => DiskCovering.N27.Lower.Residual.Data)
    (fun j => Elimination.Ordinary.Residual.B15Ordinary.data ⟨j.val,by omega⟩) Elimination.AdditionalOrdinary.OneDeep.Residual.B15OneDeep.data i

theorem ordinaryData_binding (i : Fin 523) :
    ordinaryData i = (ordinaryEntries i).certificate.data := by
  refine Fin.addCases (m := 87) (n := 436)
    (motive := fun j => ordinaryData j = (ordinaryEntries j).certificate.data) ?_ ?_ i
  · intro j
    rw [ordinaryData, ordinaryEntries, Fin.addCases_left, Fin.addCases_left]
    exact Elimination.Ordinary.Residual.B15Ordinary.data_binding ⟨j.val,by omega⟩
  · intro j
    rw [ordinaryData, ordinaryEntries, Fin.addCases_right, Fin.addCases_right]
    exact Elimination.AdditionalOrdinary.OneDeep.Residual.B15OneDeep.data_binding j

inductive Source
  | ordinary (i : Fin 523)
  | path (i : Fin 2549)

def Source.data : Source → DiskCovering.N27.Lower.Residual.Data
  | .ordinary i => ordinaryData i
  | .path i => (Elimination.CompactFarkas.Residual.CompactFarkasB15.entries i).data
def Source.check : Source → Bool
  | .ordinary _ => true
  | .path _ => true

structure Energy where
  source : Source
  reverse : Bool
  shift : Fin 15
  centers : List ℕ
  images : List (Fin 3 → Fin 27)

def Energy.relative (s : Energy) : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 1 :=
  ⟨s.reverse,s.shift,false,0⟩
def coordinates (reverse : Bool) (base : Fin 15) : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 1 :=
  ⟨reverse,base,false,0⟩
def Energy.mapping (s : Energy) : Residual.SourceGraphMap.Map 27 where
  center := fun v => DiskCovering.N27.Lower.Classification.BoundarySourceRealization.label (s.centers.getD v 0)
  image := fun f => s.images.getD f ![0,0,0]
def Energy.check (s : Energy) (need : List Pair) : Bool :=
  (s.source.check &&
  decide (s.centers.length=s.source.data.geometry.N ∧
    s.images.length=s.source.data.geometry.faces.length ∧ ∀ v∈s.centers,v<27)) &&
  DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.check s.mapping
    (DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.canonical (owner s.relative) (pairFaces need)) s.source.data

inductive Reason
  | energy (source : Energy)
  | «local» (certificate : DiskCovering.N27.Lower.Classification.LocalFaceObstruction.Certificate)

structure Clause where
  need : List Pair
  reason : Reason

def Clause.check (c : Clause) : Bool :=
  decide (∀ p∈c.need,p.1<p.2) && match c.reason with
    | .energy s => s.check c.need
    | .«local» s => s.check && s.supported (pairGraph c.need)

def Clause.supported (c : Clause) (graph : Fin 27 → Fin 27 → Bool) : Bool :=
  c.need.all (fun p => graph p.1 p.2)

def centralLabel {k : ℕ} (hk : k≤11) (i : Fin (k+1)) : Fin 27 :=
  if hi : i.val<k then ⟨15+i.val,by omega⟩ else 26

def ownerEdges : Finset (Finset ℕ) :=
  Finset.univ.image (fun a : Fin 15 => {a.val,(finRotate 15 a).val})

def graph {k : ℕ} (hk : k≤11) (F : Finset (Finset ℕ)) (G : DiskCovering.N27.Lower.Classification.OneDeepGraph.Graph k)
    (a b : Fin 27) : Bool :=
  decide (a≠b) && (F.checkAny (fun f => decide (a.val∈f ∧ b.val∈f)) ||
    G.checkAny (fun p => decide ((centralLabel hk p.1=a ∧ centralLabel hk p.2=b) ∨
      (centralLabel hk p.1=b ∧ centralLabel hk p.2=a))))

def Allowed {k : ℕ} (F : Finset (Finset ℕ)) (a b : Fin k) : Prop :=
  (finRotate k a=b ∨ finRotate k b=a) ∨
    (Disjoint (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F a) (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F b) ∧
      ∀ o∈DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F a,∀ p∈DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F b,
        DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan o p≤5)
instance {k : ℕ} (F : Finset (Finset ℕ)) (a b : Fin k) : Decidable (Allowed F a b) :=
  decidable_of_iff
    ((decide (finRotate k a=b ∨ finRotate k b=a) ||
      (decide (Disjoint (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F a) (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F b)) &&
        (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F a).checkAll (fun o =>
          (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F b).checkAll (fun p =>
            decide (DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan o p≤5))))) = true)
    (by simp [Allowed, Bool.or_eq_true, Bool.and_eq_true])

def admissible {k : ℕ} (w : Word k) (F : Finset (Finset ℕ))
    (G : DiskCovering.N27.Lower.Classification.OneDeepGraph.Graph k) : Bool :=
  decide (k=10 → Function.Injective (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.support w) →
    9≤(DiskCovering.N27.Lower.Classification.OneDeepGraph.neighbors G).card) &&
    G.checkAll (fun p =>
      decide (∀ ha : p.1.val<k, ∀ hb : p.2.val<k, Allowed F ⟨p.1.val,ha⟩ ⟨p.2.val,hb⟩))

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=15)

theorem Source.excluded (s : Source) (hs : s.check=true)
    (f : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data 15) (hf : f.Valid)
    (I : Residual.CompetitorGeometry.FramedIncidence C hc s.data f) : False := by
  cases s with
  | ordinary i =>
      apply Residual.GeneralOrdinaryActual.excluded C hc (ordinaryEntries i) (ordinary_checked i) f hf
      simpa only [Source.data,ordinaryData_binding i] using I
  | path i => exact (Elimination.CompactFarkas.Residual.CompactFarkasB15.entries i).excluded (Elimination.CompactFarkas.Residual.CompactFarkasB15.checked i) C hc f hf I

theorem pairGraph_sound (need : List Pair)
    (vertex : Fin 27 → Fin C.siteCount)
    (hn : ∀ p∈need,VoronoiAdjacent C.centers (vertex p.1) (vertex p.2)) :
    ∀ a b,pairGraph need a b=true → VoronoiAdjacent C.centers (vertex a) (vertex b) := by
  intro a b hab
  obtain ⟨p,hp,hpair⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hab).2
  rcases of_decide_eq_true hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hn p hp
  · exact voronoiDualGraph_symmetric C.centers (hn p hp)

theorem pairFaces_realized (need : List Pair)
    (vertex : Fin 27 → Fin C.siteCount)
    (hn : ∀ p∈need,VoronoiAdjacent C.centers (vertex p.1) (vertex p.2)) :
    FacesRealized C vertex (pairFaces need) := by
  intro F hF
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hF
  exact face_of_pair C vertex p.1 p.2 (Or.inr (hn p (List.mem_toFinset.mp hp)))

theorem Energy.excluded (s : Energy) (need : List Pair) (hs : s.check need=true)
    (reverse : Bool) (base : Fin 15)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin 15,vertex (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel j)=
      Residual.CompetitorGeometry.owner C hc (owner (coordinates reverse base) j))
    (hn : ∀ p∈need,VoronoiAdjacent C.centers (vertex p.1) (vertex p.2)) : False := by
  let r := coordinates reverse base
  have hparts := Bool.and_eq_true_iff.mp hs
  have hsource := (Bool.and_eq_true_iff.mp hparts.1).1
  have hmap := DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.dihedral_check (by decide) (by decide) (by decide)
    s.mapping s.source.data r s.relative (pairFaces need) hparts.2
  let actual := facesRealization C hc (ownerEquiv (by decide) r)
    (frame (compose r s.relative)) (pairFaces need) vertex (by
      intro j
      have hj : DiskCovering.N27.Lower.Classification.BoundarySourceRealization.ownerLabel j=DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel j := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (by have := j.isLt;omega)
      rw [hj]
      exact ho j) (pairFaces_realized C need vertex hn)
  exact Source.excluded C hc s.source hsource (frame (compose r s.relative))
    (DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (frame_check (by decide) (by decide) _))
    (actual.incidence s.mapping s.source.data hmap)

theorem Clause.excluded (c : Clause) (hcheck : c.check=true)
    (reverse : Bool) (base : Fin 15)
    (vertex : Fin 27 → Fin C.siteCount) (hinj : Function.Injective vertex)
    (ho : ∀ j : Fin 15,vertex (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel j)=
      Residual.CompetitorGeometry.owner C hc (owner (coordinates reverse base) j))
    (hn : ∀ p∈c.need,VoronoiAdjacent C.centers (vertex p.1) (vertex p.2)) : False := by
  have hreason := (Bool.and_eq_true_iff.mp hcheck).2
  cases he : c.reason with
  | energy s =>
    rw [he] at hreason
    exact DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite.Energy.excluded C hc s c.need hreason reverse base vertex ho hn
  | «local» s =>
    rw [he] at hreason
    exact DiskCovering.N27.Lower.Classification.LocalFaceObstruction.Certificate.excluded_of_graph C s
      (Bool.and_eq_true_iff.mp hreason).1 (pairGraph c.need)
      (Bool.and_eq_true_iff.mp hreason).2 vertex hinj (pairGraph_sound C c.need vertex hn)

end
end DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite
end

section
/-! Exhaustive finite coverage of both complete B15 single-deep
grammars.  Whole-support clauses may close a word before outer states
are generated.  Every remaining row is matched to the literal complete
outer-state list and every actual-necessary complete central graph. -/

namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepCoverage
open DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepOuter DiskCovering.N27.Lower.Classification.OneDeepGraph
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure WordCover (k q : ℕ) where
  direct : List (Fin q)
  rows : List (State k×List (Fin q))

theorem graph_mono_empty {k : ℕ} (hk : k≤11)
    {F H : Finset (Finset ℕ)} (hFH : F⊆H) (G : Graph k) (a b : Fin 27)
    (h : graph hk F ∅ a b=true) : graph hk H G a b=true := by
  obtain ⟨hne,hF⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hne,Bool.or_eq_true_iff.mpr (Or.inl ?_)⟩
  have hmem : F.checkAny (fun f => decide (a.val∈f ∧ b.val∈f))=true := by
    have hempty : (∅ : Graph k).checkAny (fun p =>
        decide ((centralLabel hk p.1=a ∧ centralLabel hk p.2=b) ∨
          (centralLabel hk p.1=b ∧ centralLabel hk p.2=a))) = false := rfl
    simpa [hempty] using hF
  obtain ⟨f,hf,hab⟩ := (Finset.checkAny_eq_true _ _).mp hmem
  exact (Finset.checkAny_eq_true _ _).mpr ⟨f,hFH hf,hab⟩

theorem Clause.supported_mono {k : ℕ} (hk : k≤11) (c : Clause)
    {F H : Finset (Finset ℕ)} (hFH : F⊆H) (G : Graph k)
    (hc : c.supported (graph hk F ∅)=true) :
    c.supported (graph hk H G)=true := by
  apply List.all_eq_true.mpr
  intro p hp
  exact graph_mono_empty hk hFH G p.1 p.2 (List.all_eq_true.mp hc p hp)

theorem support_subset {k : ℕ} (w : Word k) (s : State k) :
    supportFaces w⊆outerFaces w s := by
  intro f hf
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hf))

end DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepCoverage
end

section
namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.CompactB15OneDeepTables
open DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepCoverage DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepOuter
open Residual.PhaseClosure.CompactSourcesCodec Residual.CompactGeneralOrdinary

def localCut : Parser DiskCovering.N27.Lower.Classification.LocalFaceObstruction.Certificate := do
  let count ← nat
  let triangles ← vector count (vector 3 (fin 27))
  let boundary ← option (vector 4 (fin 27))
  pure ⟨count,triangles,boundary⟩

def clause {p : Nat} (paths : Fin p → Fin 2549) : Parser Clause := do
  let need ← list (pair (fin 27) (fin 27))
  match ← nat with
  | 0 =>
      let certificate ← localCut
      pure ⟨need,.«local» certificate⟩
  | 1 =>
      let source ← (do
        match ← nat with
        | 0 => return Source.ordinary (← fin 523)
        | 1 => return Source.path (paths (← fin p))
        | _ => reject)
      let reverse ← bool
      let shift ← fin 15
      let centerLabels ← list (fin 27)
      let centers := centerLabels.map Fin.val
      let images := Residual.CompactSourceMapImages.images source.data centers
      pure ⟨need,.energy ⟨source,reverse,shift,centers,images⟩⟩
  | _ => reject

def state (k : Nat) : Parser (State k) := do
  return ⟨← option (fin 15),← fin k,← nat,← nat⟩

def wordCover (k q : Nat) : Parser (WordCover k q) := do
  return ⟨← list (fin q),← list (pair (state k) (list (fin q)))⟩

structure Tables (k q words : Nat) where
  clauses : Fin q → Clause
  domains : Fin words → WordCover k q

def empty (k q words : Nat) : Tables k q words :=
  ⟨fun _ => ⟨[],.«local» ⟨0,Fin.elim0,none⟩⟩,fun _ => ⟨[],[]⟩⟩

def document {p : Nat} (k q words : Nat)
    (paths : Fin p → Fin 2549) : Parser (Tables k q words) := do
  let version ← nat
  let shell ← nat
  if version ≠ 1 ∨ shell ≠ k then reject else
    return ⟨← vector q (clause paths),← vector words (wordCover k q)⟩

def decode {p : Nat} (k q words : Nat)
    (paths : Fin p → Fin 2549) (code : String) :=
  parseCompressed (document k q words paths) code

end DiskCovering.N27.Lower.B15.OneDeep.Classification.CompactB15OneDeepTables
end

section
namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepOuter DiskCovering.N27.Lower.Classification.OneDeepGraph

structure Table where
  full : Nat
  low : Nat
  offsets : Array Nat
  packed : Array Nat
  columns : Array Nat
  deriving DecidableEq, Repr

def edge (t : Table) {k : Nat} (a b : Fin (k+1)) : Nat :=
  t.columns[12*a.val+b.val]?.getD 0

def encodedBit {k : Nat} (G : Graph k) (j : Fin 144) : Bool :=
  if ha : j.val/12<k+1 then
    if hb : j.val%12<k+1 then decide ((⟨j.val/12,ha⟩,⟨j.val%12,hb⟩)∈G) else false
  else false

def code {k : Nat} (G : Graph k) : Nat := DiskCovering.Exact.Certificate.TwoDeepGraph.maskValue (encodedBit G)

theorem code_bit {k : Nat} (hk : k≤11) (G : Graph k) (a b : Fin (k+1)) :
    (code G).testBit (12*a.val+b.val)=decide ((a,b)∈G) := by
  let j : Fin 144 := ⟨12*a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩
  have ha : j.val/12=a.val := by dsimp [j]; have := b.isLt; omega
  have hb : j.val%12=b.val := by dsimp [j]; have := b.isLt; omega
  change (code G).testBit j.val=_
  rw [code,DiskCovering.Exact.Certificate.TwoDeepGraph.maskValue_testBit]
  simp only [encodedBit,ha,hb,dite_eq_left a.isLt,dite_eq_left b.isLt]

def degree (k c : Nat) : Nat :=
  (Finset.univ.filter (fun a : Fin k => c.testBit (12*a.val+k))).card

theorem degree_code {k : Nat} (hk : k≤11) (G : Graph k) : degree k (code G)=(neighbors G).card := by
  unfold degree neighbors
  congr 1
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [show (code G).testBit (12*a.val+k)=decide ((DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a,
      DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel k)∈G) from
    code_bit hk G (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a) (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel k)]
  simp

def binds (t : Table) (k c i : Nat) : Bool :=
  (t.full.testBit i && decide (t.low.testBit i=decide (degree k c<9))) &&
    (List.finRange 144).all (fun p => decide ((t.columns[p.val]?.getD 0).testBit i=c.testBit p.val))

def bucket {k : Nat} (hk : k≤12) (N : Finset (Fin k)) : List Nat :=
  ((DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.choices hk N).image (fun X => code (ofComplex X))).sort (· ≤ ·)

def keyAt (t : Table) (i : Nat) : Nat :=
  ((t.packed[i/24]?.getD 0) >>> (144*(i%24))) % 2^144

def bucketCheck {k : Nat} (hk : k≤12) (t : Table) (size : Nat) (s : Fin (2^k)) : Bool :=
  let N := DiskCovering.Exact.Certificate.FiniteBitset.members k s.val
  if N.card<4 then true else
    let start := t.offsets[s.val]?.getD 0
    (bucket hk N).zipIdx.all (fun e => decide (start+e.2<size ∧ keyAt t (start+e.2)=e.1))

theorem represented {k size : Nat} {hk : k≤12} (t : Table)
    (binding : ∀ s,bucketCheck hk t size s=true)
    (checked : ∀ i : Fin size,binds t k (keyAt t i.val) i.val=true) {G : Graph k} (hG : G∈family k hk) :
    ∃ i,binds t k (code G) i=true := by
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hG
  obtain ⟨N,hN,hX⟩ := Finset.mem_biUnion.mp hX
  have degreeN : 4≤N.card := (Finset.mem_filter.mp hN).2
  let s : Fin (2^k) := ⟨DiskCovering.Exact.Certificate.TwoDeepGraph.maskValue (fun i : Fin k => decide (i∈N)),
    DiskCovering.Exact.Certificate.TwoDeepGraph.maskValue_lt _⟩
  have eqN : DiskCovering.Exact.Certificate.FiniteBitset.members k s.val=N := by
    ext i
    simp only [DiskCovering.Exact.Certificate.FiniteBitset.mem_members,DiskCovering.Exact.Certificate.FiniteBitset.mem,s,DiskCovering.Exact.Certificate.TwoDeepGraph.maskValue_testBit,decide_eq_true_eq]
  have member : code (ofComplex X)∈(DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.choices hk N).image (fun T => code (ofComplex T)) :=
    Finset.mem_image.mpr ⟨X,hX,rfl⟩
  have m : code (ofComplex X)∈bucket hk N := by simpa only [bucket,Finset.mem_sort] using member
  obtain ⟨j,hj,hit⟩ := List.mem_iff_getElem.mp m
  have gate := binding s
  simp only [bucketCheck,eqN,ite_eq_right (Nat.not_lt.mpr degreeN)] at gate
  have hm : (code (ofComplex X),j)∈(bucket hk N).zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_eq_getElem hj,hit]
  have pos := of_decide_eq_true (List.all_eq_true.mp gate _ hm)
  let i : Fin size := ⟨(t.offsets[s.val]?.getD 0)+j,pos.1⟩
  have memberKey : keyAt t i.val=code (ofComplex X) := pos.2
  exact ⟨i.val,by simpa only [memberKey] using checked i⟩

@[irreducible] def outerTable (F : Finset (Finset Nat)) : Array (Finset Nat) :=
  Array.ofFn (fun a : Fin 27 => F.biUnion fun f => if a.val∈f then f else ∅)

def neighborsOf (A : Array (Finset Nat)) (a : Fin 27) := A[a.val]?.getD ∅

theorem outer_mem_nat (F : Finset (Finset Nat)) (a : Fin 27) (b : Nat) :
    b∈neighborsOf (outerTable F) a ↔ ∃ f∈F,a.val∈f ∧ b∈f := by
  have eqn : neighborsOf (outerTable F) a=F.biUnion (fun f => if a.val∈f then f else ∅) := by
    simp [neighborsOf,outerTable,a.isLt]
  rw [eqn,Finset.mem_biUnion]
  constructor
  · rintro ⟨f,hf,hb⟩
    by_cases ha : a.val∈f
    · exact ⟨f,hf,ha,by simpa [ha] using hb⟩
    · simp [ha] at hb
  · rintro ⟨f,hf,ha,hb⟩
    exact ⟨f,hf,by simpa [ha] using hb⟩

theorem outer_mem (F : Finset (Finset Nat)) (a b : Fin 27) :
    b.val∈neighborsOf (outerTable F) a ↔ ∃ f∈F,a.val∈f ∧ b.val∈f :=
  outer_mem_nat F a b.val

def physical {k : Nat} (v : Fin 27) : Option (Fin (k+1)) :=
  if v.val=26 then some ⟨k,by omega⟩
  else if h : 15≤v.val ∧ v.val<15+k then some ⟨v.val-15,by omega⟩ else none

theorem physical_sound {k : Nat} (hk : k≤11) (v : Fin 27) (a : Fin (k+1))
    (h : physical v=some a) : centralLabel hk a=v := by
  by_cases hd : v.val=26
  · simp only [physical,ite_eq_left hd,Option.some.injEq] at h
    subst a
    apply Fin.ext
    simp [centralLabel,hd]
  · by_cases hs : 15≤v.val ∧ v.val<15+k
    · simp only [physical,ite_eq_right hd,dite_eq_left hs,Option.some.injEq] at h
      subst a
      have lt : v.val-15<k := by omega
      apply Fin.ext
      simp only [centralLabel,dite_eq_left lt]
      omega
    · simp [physical,hd,hs] at h

def payEdge (t : Table) {k : Nat} (A : Array (Finset Nat)) (p : Pair) : Nat :=
  if p.1=p.2 then 0 else if p.2.val∈neighborsOf A p.1 then t.full else
    match physical (k:=k) p.1, physical (k:=k) p.2 with
    | some a,some b => edge t a b ||| edge t b a
    | _,_ => 0

theorem column_bit {k i : Nat} (hk : k≤11) (t : Table) (G : Graph k)
    (h : binds t k (code G) i=true) (a b : Fin (k+1)) :
    (edge t a b).testBit i=decide ((a,b)∈G) := by
  let j : Fin 144 := ⟨12*a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩
  have z := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j (List.mem_finRange j))
  exact z.trans (code_bit hk G a b)

theorem payEdge_sound {k i : Nat} (hk : k≤11) (t : Table) (G : Graph k)
    (h : binds t k (code G) i=true) (F : Finset (Finset Nat)) (p : Pair)
    (pay : (payEdge (k:=k) t (outerTable F) p).testBit i=true) : graph hk F G p.1 p.2=true := by
  unfold graph
  by_cases eqp : p.1=p.2
  · simp [payEdge,eqp] at pay
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true eqp,?_⟩
    by_cases f : p.2.val∈neighborsOf (outerTable F) p.1
    · have hex : ∃ face ∈ F, p.1.val ∈ face ∧ p.2.val ∈ face :=
        (outer_mem F p.1 p.2).mp f
      obtain ⟨face,mem,ha,hb⟩ := hex
      exact Bool.or_eq_true_iff.mpr (Or.inl ((Finset.checkAny_eq_true _ _).mpr
        ⟨face,mem,decide_eq_true ⟨ha,hb⟩⟩))
    · apply Bool.or_eq_true_iff.mpr
      apply Or.inr
      apply (Finset.checkAny_eq_true _ _).mpr
      cases h1 : physical (k:=k) p.1 with
      | none => simp [payEdge,eqp,f,h1] at pay
      | some a =>
        cases h2 : physical (k:=k) p.2 with
        | none => simp [payEdge,eqp,f,h1,h2] at pay
        | some b =>
          simp only [payEdge,ite_eq_right eqp,ite_eq_right f,h1,h2,Nat.testBit_or,Bool.or_eq_true] at pay
          have u := physical_sound hk _ _ h1
          have v := physical_sound hk _ _ h2
          rcases pay with ab|ba
          · exact ⟨(a,b),of_decide_eq_true ((column_bit hk t G h a b).symm.trans ab),
              decide_eq_true (Or.inl ⟨u,v⟩)⟩
          · exact ⟨(b,a),of_decide_eq_true ((column_bit hk t G h b a).symm.trans ba),
              decide_eq_true (Or.inr ⟨v,u⟩)⟩

end DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns
end

section
namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleMaps
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

abbrev Arms := List (Hub × Nat)
def required (d : DiskCovering.N27.Lower.Residual.Data) : Bool × Arms :=
  (d.check,(d.geometry.rods.zipIdx.filter (fun p =>
    decide (d.positiveScope=false ∨ 0<d.weights.getD p.2 0))).map Prod.fst)

@[irreducible] def ordinaryArms : Array (Bool × Arms) := Array.ofFn (fun i : Fin 523 => required (Source.ordinary i).data)
@[irreducible] def pathArms : Array (Bool × Arms) := Array.ofFn (fun i : Fin 2549 => required (Source.path i).data)

def cached : Source → Bool × Arms
  | .ordinary i => ordinaryArms[i.val]?.getD (false,[])
  | .path i => pathArms[i.val]?.getD (false,[])

private theorem ofFn_getD {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (fallback : α) :
    ((Array.ofFn f)[i.val]?).getD fallback = f i := by
  rw [Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

theorem cached_eq (s : Source) : cached s=required s.data := by
  cases s with
  | ordinary i =>
    change ordinaryArms[i.val]?.getD (false,[]) = _
    unfold ordinaryArms
    exact ofFn_getD (fun j => required (Source.ordinary j).data) i (false,[])
  | path i =>
    change pathArms[i.val]?.getD (false,[]) = _
    unfold pathArms
    exact ofFn_getD (fun j => required (Source.path j).data) i (false,[])

def indexedGraph (relative : Fin 15 → Fin 15) (F : Finset (Finset Nat)) : Residual.SourceGraphMap.Graph 15 27 :=
  let A := DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.outerTable F
  { canonical relative F with adjacency := fun a b => decide (b.val∈DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.neighborsOf A a) }

theorem indexedGraph_eq (relative : Fin 15 → Fin 15) (F : Finset (Finset Nat)) :
    indexedGraph relative F=canonical relative F := by
  have adj : (fun a b : Fin 27 => decide (b.val∈DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.neighborsOf
        (DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.outerTable F) a))=(canonical relative F).adjacency := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [canonical,Finset.checkAny_eq_true,decide_eq_true_eq,DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.outer_mem]
  change Residual.SourceGraphMap.Graph.mk (canonical relative F).owner
    (fun a b => decide (b.val ∈ DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.neighborsOf
      (DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.outerTable F) a)) = canonical relative F
  rw [adj]

def energy (s : Energy) (need : List Pair) : Bool :=
  let r := cached s.source
  (decide (s.centers.length=s.source.data.geometry.N ∧
    s.images.length=s.source.data.geometry.faces.length ∧ ∀ v∈s.centers,v<27) && r.1) &&
    r.2.all (rodCheck s.mapping (indexedGraph (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner s.relative) (pairFaces need)))

theorem energy_sound (s : Energy) (need : List Pair) (h : energy s need=true) : s.check need=true := by
  unfold energy at h
  rw [cached_eq,indexedGraph_eq] at h
  obtain ⟨head,arms⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨dims,valid⟩ := Bool.and_eq_true_iff.mp head
  have hc : s.source.check=true := by cases s.source <;> rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨hc,dims⟩,Bool.and_eq_true_iff.mpr ⟨valid,?_⟩⟩
  apply List.all_eq_true.mpr
  intro p hp
  by_cases req : s.source.data.positiveScope=false ∨ 0<s.source.data.weights.getD p.2 0
  · rw [ite_eq_left req]
    apply List.all_eq_true.mp arms
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true req⟩,rfl⟩
  · rw [ite_eq_right req]

def check (c : Clause) : Bool :=
  c.need.all (fun p => decide (p.1<p.2)) &&
    match c.reason with
    | .energy s => energy s c.need
    | .«local» cert => cert.check && cert.supported (pairGraph c.need)

theorem sound (c : Clause) (h : check c=true) : c.check=true := by
  obtain ⟨need,reason⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (fun p hp => of_decide_eq_true (List.all_eq_true.mp need p hp)),?_⟩
  cases e : c.reason with
  | energy s =>
    rw [e] at reason
    exact energy_sound s c.need reason
  | «local» cert =>
    rw [e] at reason
    exact reason

end DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleMaps
end

section
namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleMasks

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepOuter DiskCovering.N27.Lower.Classification.OneDeepGraph
open DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepCoverage DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns

def allowedNear {k : Nat} (A : Array (Finset (Fin 15))) (a b : Fin k) : Bool :=
  let U := A[a.val]?.getD ∅
  let V := A[b.val]?.getD ∅
  decide (finRotate k a=b ∨ finRotate k b=a) ||
    (decide (Disjoint U V) && U.checkAll fun x => V.checkAll fun y => decide (DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan x y≤5))

def linked {k : Nat} (A : Array (Finset Nat)) (j : Fin k) : Finset (Fin 15) :=
  Finset.univ.filter (fun a => 15+j.val∈neighborsOf A ⟨a.val,by have := a.isLt; omega⟩)

theorem linked_eq {k : Nat} (F : Finset (Finset Nat)) (j : Fin k) :
    linked (outerTable F) j=near F j := by
  ext a
  simp only [linked,near,Finset.mem_filter,Finset.mem_univ,true_and,outer_mem_nat]

def nearTable (k : Nat) (A : Array (Finset Nat)) := Array.ofFn (fun a : Fin k => linked A a)

theorem allowedNear_of {k : Nat} (F : Finset (Finset Nat)) (a b : Fin k) (h : Allowed F a b) :
    allowedNear (nearTable k (outerTable F)) a b=true := by
  simpa [allowedNear,nearTable,Array.getElem?_ofFn,a.isLt,b.isLt,linked_eq,
    Finset.checkAll_eq_true,Allowed] using h

def forbidden (t : Table) {k : Nat} (outer : Array (Finset Nat)) : Nat :=
  let A := nearTable k outer
  DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange k).flatMap fun a =>
    ((List.finRange k).filter fun b => !(allowedNear A a b)).map fun b =>
      edge t (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a) (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel b))

def weakDegree {k : Nat} (t : Table) (w : Word k) : Nat :=
  if k=10 ∧ Function.Injective (support w) then t.low else 0

def paid {k q : Nat} (t : Table) (A : Array (Finset Nat)) (clauses : Fin q → Clause)
    (ids : List (Fin q)) : Nat :=
  DiskCovering.Exact.Certificate.FiniteBitset.union (ids.map fun j => ((clauses j).need.map (payEdge (k:=k) t A)).foldr (· &&& ·) t.full)

def outerSupports (A : Array (Finset Nat)) (c : Clause) : Bool :=
  c.need.all (fun p => decide (p.1≠p.2 ∧ p.2.val∈neighborsOf A p.1))

theorem outer_supported {k : Nat} (hk : k≤11) (F : Finset (Finset Nat)) (c : Clause)
    (h : outerSupports (outerTable F) c=true) : c.supported (graph hk F ∅)=true := by
  apply List.all_eq_true.mpr
  intro p hp
  have need := of_decide_eq_true (List.all_eq_true.mp h p hp)
  obtain ⟨f,hf,ha,hb⟩ := (outer_mem F p.1 p.2).mp need.2
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true need.1,
    Bool.or_eq_true_iff.mpr (Or.inl ((Finset.checkAny_eq_true _ _).mpr ⟨f,hf,decide_eq_true ⟨ha,hb⟩⟩))⟩

def row {k q : Nat} (t : Table) (w : Word k) (clauses : Fin q → Clause)
    (r : State k × List (Fin q)) : Bool :=
  let F := outerFaces w r.1 ∪ ownerEdges
  let A := outerTable F
  r.2.any (fun i => outerSupports A (clauses i)) ||
    decide ((forbidden (k:=k) t A ||| weakDegree t w ||| paid (k:=k) t A clauses r.2)
      &&& t.full=t.full)

def wordGate {k q : Nat} (hk0 : 0<k) (t : Table) (w : Word k)
    (clauses : Fin q → Clause) (cover : WordCover k q) : Bool :=
  let A := outerTable (supportFaces w∪ownerEdges)
  cover.direct.any (fun i => outerSupports A (clauses i)) ||
    (decide (cover.rows.map Prod.fst=states hk0 w) && cover.rows.all (row t w clauses))

private theorem meet_bit (xs : List Nat) {full i : Nat} (h : full.testBit i=true) :
    (xs.foldr (· &&& ·) full).testBit i=true ↔ ∀ m∈xs,m.testBit i=true := by
  induction xs with
  | nil => simp [h]
  | cons x xs ih =>
    simp only [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true,ih]
    simp

theorem row_sound {k q size : Nat} (hk : k≤11) (hk12 : k≤12) (t : Table)
    (rows : ∀ s,bucketCheck hk12 t size s=true)
    (columns : ∀ i : Fin size,binds t k (keyAt t i.val) i.val=true) (w : Word k) (clauses : Fin q → Clause)
    (s : State k) (ids : List (Fin q)) (gate : row t w clauses (s,ids)=true)
    (G : Graph k) (hG : G∈family k hk12) (hv : admissible w (outerFaces w s∪ownerEdges) G=true) :
    ∃ j,(clauses j).supported (graph hk (outerFaces w s∪ownerEdges) G)=true := by
  let F := outerFaces w s∪ownerEdges
  rcases Bool.or_eq_true_iff.mp gate with ho|hc
  · obtain ⟨j,_,hj⟩ := List.any_eq_true.mp ho
    exact ⟨j,B15OneDeepCoverage.Clause.supported_mono hk (clauses j) (Finset.Subset.refl _) G (outer_supported hk _ _ hj)⟩
  obtain ⟨i,hi⟩ := represented t rows columns hG
  have head := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hi).1
  have bound : (forbidden (k:=k) t (outerTable F) ||| weakDegree t w ||| paid (k:=k) t (outerTable F) clauses ids)
      &&& t.full=t.full := of_decide_eq_true hc
  have z := congrArg (fun n : Nat => n.testBit i) bound
  simp only [Nat.testBit_and,Nat.testBit_or,head.1,Bool.and_true] at z
  rcases Bool.or_eq_true_iff.mp z with hbad|hpay
  · rcases Bool.or_eq_true_iff.mp hbad with hchord|hdegree
    · obtain ⟨m,hm,hbit⟩ := (DiskCovering.Exact.Certificate.FiniteBitset.mem_union _ _).mp hchord
      obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have present := of_decide_eq_true ((column_bit hk t G hi (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a)
        (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel b)).symm.trans hbit)
      have hallowed := of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
        (Bool.and_eq_true_iff.mp hv).2 _ present)
      have allow : Allowed F a b := hallowed a.isLt b.isLt
      have neg := (List.mem_filter.mp hb).2
      simp [allowedNear_of F a b allow] at neg
    · by_cases cond : k=10 ∧ Function.Injective (support w)
      · have hlarge := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1) cond.1 cond.2
        have hl : (neighbors G).card<9 := of_decide_eq_true (by
          simpa only [weakDegree,ite_eq_left cond,of_decide_eq_true head.2,degree_code hk] using hdegree)
        omega
      · simp [weakDegree,cond] at hdegree
  · obtain ⟨m,hm,hbit⟩ := (DiskCovering.Exact.Certificate.FiniteBitset.mem_union _ _).mp hpay
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    refine ⟨j,List.all_eq_true.mpr ?_⟩
    intro p hp
    apply payEdge_sound hk t G hi F p
    exact (meet_bit _ head.1).mp hbit _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem complete {k q size : Nat} (hk0 : 0<k) (hk : k≤11) (hk12 : k≤12) (t : Table)
    (rows : ∀ s,bucketCheck hk12 t size s=true)
    (columns : ∀ i : Fin size,binds t k (keyAt t i.val) i.val=true) (w : Word k) (clauses : Fin q → Clause)
    (cover : WordCover k q) (gate : wordGate hk0 t w clauses cover=true)
    (s : State k) (hs : s∈states hk0 w) (G : Graph k) (hG : G∈family k hk12)
    (hv : admissible w (outerFaces w s∪ownerEdges) G=true) :
    ∃ j,(clauses j).supported (graph hk (outerFaces w s∪ownerEdges) G)=true := by
  rcases Bool.or_eq_true_iff.mp gate with hd|hrows
  · obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hd
    exact ⟨j,B15OneDeepCoverage.Clause.supported_mono hk (clauses j)
      (Finset.union_subset_union (support_subset w s) (Finset.Subset.refl _)) G (outer_supported hk _ _ hj)⟩
  · have he := of_decide_eq_true (Bool.and_eq_true_iff.mp hrows).1
    rw [← he] at hs
    obtain ⟨⟨s',ids⟩,hm,hs'⟩ := List.mem_map.mp hs
    change s'=s at hs'
    subst s'
    exact row_sound hk hk12 t rows columns w clauses s ids
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hrows).2 (s,ids) hm) G hG hv

end DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleMasks
end

section
namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleWordChecks

/-- Share the decoded certificate tables for a contiguous range of original words. -/
@[noinline, no_expose] def checkOn {k q words : Nat} (hk : 0 < k)
    (columns : DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.Table) (targets : Array Nat)
    (rows : DiskCovering.N27.Lower.B15.OneDeep.Classification.CompactB15OneDeepTables.Tables k q words) (first width : Nat) : Bool :=
  DiskCovering.Exact.Certificate.FiniteRangeCheck.check (fun i : Fin words =>
    let digits := Vector.ofFn (DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue.decode (k := k) 3 targets[i.val]!)
    DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleMasks.wordGate hk columns digits.get rows.clauses (rows.domains i)) first width

theorem checkOn_eq {k q words : Nat} (hk : 0 < k)
    (columns : DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleColumns.Table) (targets : Array Nat)
    (rows : DiskCovering.N27.Lower.B15.OneDeep.Classification.CompactB15OneDeepTables.Tables k q words) (first width : Nat) :
    checkOn hk columns targets rows first width =
      DiskCovering.Exact.Certificate.FiniteRangeCheck.check (fun i : Fin words =>
        DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleMasks.wordGate hk columns (DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue.decode 3 targets[i.val]!)
          rows.clauses (rows.domains i)) first width := by
  unfold checkOn
  apply congrArg (fun f => DiskCovering.Exact.Certificate.FiniteRangeCheck.check f first width)
  funext i
  simp only [DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]

end DiskCovering.N27.Lower.B15.OneDeep.Classification.B15SingleWordChecks
end
