module

public import DiskCovering.N27.Lower.B15.Residual.CompactFarkas.Catalog
public import DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
public import DiskCovering.N27.Lower.B15.Classification.B15OneDeepOuter
public import DiskCovering.N27.Lower.Classification.OneDeepGraph
public import DiskCovering.N27.Lower.Classification.LocalFaceObstruction
public import DiskCovering.N27.Lower.Residual.ActualPathFarkas
public import DiskCovering.N27.Lower.B15.Residual.Ordinary.Catalog
public import DiskCovering.N27.Lower.B15.Residual.AdditionalOrdinary.OneDeep.Catalog
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-! Common finite certificates for both remaining B15 single-deep
parents.  Each clause lists necessary actual edges and keeps one source
center map and one common image per face hub.  All continuous sources
retain their original positive/full scope.  Local cuts use the same
injective map of the 27 physical labels. -/
namespace DiskCovering.N27.Classification.B15OneDeepFinite
open Exact BoundaryDihedral Residual UnitDiskVoronoi
open BoundarySourceRealization B15HighAnnulus OneDeepCentralGenerator
set_option maxHeartbeats 0

abbrev Pair := Fin 27×Fin 27

def pairFaces (need : List Pair) : Finset (Finset ℕ) :=
  need.toFinset.image (fun p => {p.1.val,p.2.val})

def pairGraph (need : List Pair) (a b : Fin 27) : Bool :=
  decide (a≠b) && need.any (fun p => decide ((p.1=a ∧ p.2=b) ∨ (p.1=b ∧ p.2=a)))

def ordinaryEntries (i : Fin 523) : GeneralOrdinaryPhysical.Entry 15 :=
  Fin.addCases (m := 87) (n := 436) (motive := fun _ => GeneralOrdinaryPhysical.Entry 15)
    (fun j => B15Ordinary.entries ⟨j.val,by omega⟩) AdditionalOrdinary.B15OneDeep.entries i

theorem ordinary_checked (i : Fin 523) :
    (ordinaryEntries i).check (upperRadiusQ^2)=true := by
  refine Fin.addCases (m := 87) (n := 436)
    (motive := fun j => (ordinaryEntries j).check (upperRadiusQ^2) = true) ?_ ?_ i
  · intro j
    simpa only [ordinaryEntries, Fin.addCases_left] using B15Ordinary.actual_check ⟨j.val,by omega⟩
  · intro j
    simpa only [ordinaryEntries, Fin.addCases_right] using AdditionalOrdinary.B15OneDeep.actual_check j

/-- The finite census reads only the unique lightweight physical data pool. -/
def ordinaryData (i : Fin 523) : Residual.Data :=
  Fin.addCases (m := 87) (n := 436) (motive := fun _ => Residual.Data)
    (fun j => B15Ordinary.data ⟨j.val,by omega⟩) AdditionalOrdinary.B15OneDeep.data i

theorem ordinaryData_binding (i : Fin 523) :
    ordinaryData i = (ordinaryEntries i).certificate.data := by
  refine Fin.addCases (m := 87) (n := 436)
    (motive := fun j => ordinaryData j = (ordinaryEntries j).certificate.data) ?_ ?_ i
  · intro j
    rw [ordinaryData, ordinaryEntries, Fin.addCases_left, Fin.addCases_left]
    exact B15Ordinary.data_binding ⟨j.val,by omega⟩
  · intro j
    rw [ordinaryData, ordinaryEntries, Fin.addCases_right, Fin.addCases_right]
    exact AdditionalOrdinary.B15OneDeep.data_binding j

inductive Source
  | ordinary (i : Fin 523)
  | path (i : Fin 2549)

def Source.data : Source → Residual.Data
  | .ordinary i => ordinaryData i
  | .path i => (CompactFarkasB15.entries i).data
def Source.check : Source → Bool
  | .ordinary _ => true
  | .path _ => true

structure Energy where
  source : Source
  reverse : Bool
  shift : Fin 15
  centers : List ℕ
  images : List (Fin 3 → Fin 27)

def Energy.relative (s : Energy) : BoundaryDihedral.Data 15 1 :=
  ⟨s.reverse,s.shift,false,0⟩
def coordinates (reverse : Bool) (base : Fin 15) : BoundaryDihedral.Data 15 1 :=
  ⟨reverse,base,false,0⟩
def Energy.mapping (s : Energy) : SourceGraphMap.Map 27 where
  center := fun v => BoundarySourceRealization.label (s.centers.getD v 0)
  image := fun f => s.images.getD f ![0,0,0]
def Energy.check (s : Energy) (need : List Pair) : Bool :=
  (s.source.check &&
  decide (s.centers.length=s.source.data.geometry.N ∧
    s.images.length=s.source.data.geometry.faces.length ∧ ∀ v∈s.centers,v<27)) &&
  B15B16FramedMapChecks.check s.mapping
    (B15B16FramedMapChecks.canonical (owner s.relative) (pairFaces need)) s.source.data

inductive Reason
  | energy (source : Energy)
  | «local» (certificate : LocalFaceObstruction.Certificate)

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

def graph {k : ℕ} (hk : k≤11) (F : Finset (Finset ℕ)) (G : OneDeepGraph.Graph k)
    (a b : Fin 27) : Bool :=
  decide (a≠b) && (F.checkAny (fun f => decide (a.val∈f ∧ b.val∈f)) ||
    G.checkAny (fun p => decide ((centralLabel hk p.1=a ∧ centralLabel hk p.2=b) ∨
      (centralLabel hk p.1=b ∧ centralLabel hk p.2=a))))

def Allowed {k : ℕ} (F : Finset (Finset ℕ)) (a b : Fin k) : Prop :=
  (finRotate k a=b ∨ finRotate k b=a) ∨
    (Disjoint (B15HighAnnulus.near F a) (B15HighAnnulus.near F b) ∧
      ∀ o∈B15HighAnnulus.near F a,∀ p∈B15HighAnnulus.near F b,
        ShortPaths.cyclicSpan o p≤5)
instance {k : ℕ} (F : Finset (Finset ℕ)) (a b : Fin k) : Decidable (Allowed F a b) :=
  decidable_of_iff
    ((decide (finRotate k a=b ∨ finRotate k b=a) ||
      (decide (Disjoint (B15HighAnnulus.near F a) (B15HighAnnulus.near F b)) &&
        (B15HighAnnulus.near F a).checkAll (fun o =>
          (B15HighAnnulus.near F b).checkAll (fun p =>
            decide (ShortPaths.cyclicSpan o p≤5))))) = true)
    (by simp [Allowed, Bool.or_eq_true, Bool.and_eq_true])

def admissible {k : ℕ} (w : Word k) (F : Finset (Finset ℕ))
    (G : OneDeepGraph.Graph k) : Bool :=
  decide (k=10 → Function.Injective (B15HighAnnulus.support w) →
    9≤(OneDeepGraph.neighbors G).card) &&
    G.checkAll (fun p =>
      decide (∀ ha : p.1.val<k, ∀ hb : p.2.val<k, Allowed F ⟨p.1.val,ha⟩ ⟨p.2.val,hb⟩))

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=15)

theorem Source.excluded (s : Source) (hs : s.check=true)
    (f : CyclicAngleTransport.Data 15) (hf : f.Valid)
    (I : CompetitorGeometry.FramedIncidence C hc s.data f) : False := by
  cases s with
  | ordinary i =>
      apply GeneralOrdinaryActual.excluded C hc (ordinaryEntries i) (ordinary_checked i) f hf
      simpa only [Source.data,ordinaryData_binding i] using I
  | path i => exact (CompactFarkasB15.entries i).excluded (CompactFarkasB15.checked i) C hc f hf I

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
    (ho : ∀ j : Fin 15,vertex (B15HighAnnulus.ownerLabel j)=
      CompetitorGeometry.owner C hc (owner (coordinates reverse base) j))
    (hn : ∀ p∈need,VoronoiAdjacent C.centers (vertex p.1) (vertex p.2)) : False := by
  let r := coordinates reverse base
  have hparts := Bool.and_eq_true_iff.mp hs
  have hsource := (Bool.and_eq_true_iff.mp hparts.1).1
  have hmap := B15B16FramedMapChecks.dihedral_check (by decide) (by decide) (by decide)
    s.mapping s.source.data r s.relative (pairFaces need) hparts.2
  let actual := facesRealization C hc (ownerEquiv (by decide) r)
    (frame (compose r s.relative)) (pairFaces need) vertex (by
      intro j
      have hj : BoundarySourceRealization.ownerLabel j=B15HighAnnulus.ownerLabel j := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (by have := j.isLt;omega)
      rw [hj]
      exact ho j) (pairFaces_realized C need vertex hn)
  exact Source.excluded C hc s.source hsource (frame (compose r s.relative))
    (CyclicAngleTransport.Data.check_sound (frame_check (by decide) (by decide) _))
    (actual.incidence s.mapping s.source.data hmap)

theorem Clause.excluded (c : Clause) (hcheck : c.check=true)
    (reverse : Bool) (base : Fin 15)
    (vertex : Fin 27 → Fin C.siteCount) (hinj : Function.Injective vertex)
    (ho : ∀ j : Fin 15,vertex (B15HighAnnulus.ownerLabel j)=
      CompetitorGeometry.owner C hc (owner (coordinates reverse base) j))
    (hn : ∀ p∈c.need,VoronoiAdjacent C.centers (vertex p.1) (vertex p.2)) : False := by
  have hreason := (Bool.and_eq_true_iff.mp hcheck).2
  cases he : c.reason with
  | energy s =>
    rw [he] at hreason
    exact Energy.excluded C hc s c.need hreason reverse base vertex ho hn
  | «local» s =>
    rw [he] at hreason
    exact LocalFaceObstruction.Certificate.excluded_of_graph C s
      (Bool.and_eq_true_iff.mp hreason).1 (pairGraph c.need)
      (Bool.and_eq_true_iff.mp hreason).2 vertex hinj (pairGraph_sound C c.need vertex hn)

end
end DiskCovering.N27.Classification.B15OneDeepFinite
