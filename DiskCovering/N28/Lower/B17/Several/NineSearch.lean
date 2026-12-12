module

public import DiskCovering.N28.Lower.B17.Several.NinePortData
public import DiskCovering.N28.Lower.B17.K10.Bodies
public import DiskCovering.N28.Lower.B17.Several.NineChart
public import DiskCovering.N28.Lower.B17.Several.NineData
meta import DiskCovering.N28.Lower.B17.Several.NinePortData
meta import DiskCovering.N28.Lower.B17.Several.NineChart
meta import DiskCovering.N28.Lower.B17.Several.NineData

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open B16.LowDegree.UnmarkedRing Classification.AnnularReading Classification.OneDeepPatch
open DiskCovering.N28.Lower.B17.Several.NineChart (Node Tile)
open Exact.Certificate.CompactData
open K10.TenBodies (Body readBody readIndex code)
open Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped BigOperators

def region (a b : Node) : Space Tile Tile := { DiskCovering.N28.Lower.B17.Several.NineChart.space 9 with
  faces := (DiskCovering.N28.Lower.B17.Several.NineChart.space 9).faces.filter fun f=>decide
    ((¬(0∈f ∧ 1∈f) ∨ f=({0,1,a}:Tile)) ∧ (¬(1∈f ∧ 2∈f) ∨ f=({1,2,b}:Tile))) }
private theorem represents_filter (s : Space Tile Tile) {X : Finset Tile}
    (R : s.Represents X) (keep : Tile → Bool) (valid : ∀ f ∈ X, keep f = true) :
    ({ s with faces := s.faces.filter keep } : Space Tile Tile).Represents X :=
  ⟨fun f hf => List.mem_filter.mpr ⟨R.listed f hf, valid f hf⟩, R.allowed, R.limit, R.exact_count⟩

def degreeLo (wide : Bool) : Nat:=if wide then 4 else 5
def degreeHi (wide : Bool) : Nat:=if wide then 8 else 7
def rank (wide : Bool) (X : Finset Tile) := [9,10].all (fun i=>decide (degreeLo wide≤Classification.OneDeepPatch.internal X i ∧ Classification.OneDeepPatch.internal X i≤degreeHi wide))
def bodies:=(Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.Several.NineData.bodies (readArray readBody)).getD #[]
def portBodies:=(Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.Several.NinePortData.bodies (readArray readBody)).getD #[]
def moves:=Std.HashMap.ofList ((Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.Several.NineData.moves (readList readIndex)).getD [])
def portMoves:=Std.HashMap.ofList ((Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.Several.NinePortData.moves (readList readIndex)).getD [])
def catalogue (wide : Bool) :=if wide then portBodies else bodies
def index (wide : Bool) :=if wide then portMoves else moves
attribute [irreducible] bodies moves portMoves portBodies

def place (rev swap : Bool) (t : Fin 9) (i : Node) : Node:=
  if h:i.val<9 then DiskCovering.N28.Lower.B17.Several.NineChart.sh (if rev then t-⟨i.val,h⟩ else t+⟨i.val,h⟩)
  else if swap then if i=9 then 10 else 9 else i
def image (b : Body) (rev swap : Bool) (t : Fin 9) : Finset Tile:=
  (b.faces.map fun (i,j,k)=>({place rev swap t i,place rev swap t j,place rev swap t k}:Tile)).toFinset
def lookup (wide : Bool) (X : Finset Tile) : Option (Body×Bool×Bool×Fin 9):=do
  let v←(index wide)[code X]?
  let body←(catalogue wide)[v/36]?
  return (body,decide (v%18≥9),decide (v%36≥18),Fin.ofNat 9 v)
def found (wide : Bool) (X : Finset Tile):=(lookup wide X).any fun (b,r,s,t)=>decide (image b r s t=X)
theorem extract (wide : Bool) {X : Finset Tile} (h : found wide X=true):∃ b∈(catalogue wide).toList,∃ r s t,image b r s t=X:=by
  cases h1:(index wide)[code X]? with
  | none=>simp [found,lookup,h1] at h
  | some v=>
    cases h2:(catalogue wide)[v/36]? with
    | none=>simp [found,lookup,h1,h2] at h
    | some b=>exact ⟨b,by simpa using (Array.mem_of_getElem? h2),_,_,_,by simpa [found,lookup,h1,h2] using h⟩

def complete (X : Finset Tile) := ∀ i j l : Node,Classification.OneDeepPatch.adjacent X i j → Classification.OneDeepPatch.adjacent X j l →
  Classification.OneDeepPatch.adjacent X l i → ({i,j,l}:Tile)∈X
instance (X : Finset Tile) : Decidable (complete X) :=by unfold complete; infer_instance
def finish (s : Space Tile Tile) (X : Finset Tile) :=
  !s.closed X || !decide (complete X) ||
    ((!rank false X || found false X) && (!rank true X || found true X))
def run (a b : Node) :=
  let s:=region a b
  let p:=Classification.OneDeepPatch.Fast.build s
  Classification.OneDeepPatch.Fast.run s p (finish s) 11 ∅ ⟨p.waiting,p.free⟩

set_option maxHeartbeats 0 in
private theorem exhaustive (a b : Node) : run a b=true:=by
  revert a b; native_decide

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev} {S : Reading 9 A.rim.size rev} (L : DiskCovering.N28.Lower.B17.Several.NineChart.FrameSites S)

theorem actual (wide : Bool) (hk : A.rim.size=9) (h17 : C.count=17) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (degrees : ∀ i : Node,9 ≤ i.val → degreeLo wide≤Classification.OneDeepPatch.internal L.T.patch i ∧
      Classification.OneDeepPatch.internal L.T.patch i≤degreeHi wide) :
    ∃ b∈(catalogue wide).toList,∃ r s t,image b r s t=L.T.patch := by
  let X:=L.T.patch
  let base:=DiskCovering.N28.Lower.B17.Several.NineChart.space 9
  have R:=DiskCovering.N28.Lower.B17.Several.NineChart.represents S L hk hu hn
  have atSide {u v : Node} (ne : u≠v) (real : ({u,v}:Tile)∈base.edges) (rim : base.rim {u,v}=true) :
      ∃ a : Node,∀ f∈X,¬(u∈f ∧ v∈f) ∨ f=({u,v,a}:Tile) :=by
    have count : (base.atEdge X {u,v}).card=1:=by
      have cc:=R.exact_count _ real (Or.inl rim)
      change _=if base.rim {u,v} then 1 else 2 at cc
      simpa only [rim,ite_true] using cc
    obtain ⟨f,one⟩:=Finset.card_eq_one.mp count
    have mem : f∈base.atEdge X {u,v}:=one.symm ▸ Finset.mem_singleton_self _
    obtain ⟨inside,hit⟩:=Finset.mem_filter.mp mem
    have both : ({u,v}:Tile)⊆f:=of_decide_eq_true hit
    have three:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp inside).1).2
    obtain ⟨a,fa,apart⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={u,v}) (t:=f) (by simp [ne,three])
    have eq : ({u,v,a}:Tile)=f:=by
      apply Finset.eq_of_subset_of_card_le
      · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨both (by simp),both (by simp),fa⟩
      · have sep : a≠u ∧ a≠v:=by simpa using apart
        simp [ne,Ne.symm sep.1,Ne.symm sep.2,three]
    refine ⟨a,?_⟩
    intro g hg
    by_cases edge : u∈g ∧ v∈g
    · right
      have em : g∈base.atEdge X {u,v}:=Finset.mem_filter.mpr ⟨hg,decide_eq_true (Finset.insert_subset_iff.mpr ⟨edge.1, Finset.singleton_subset_iff.mpr edge.2⟩)⟩
      exact (Finset.mem_singleton.mp (one ▸ em)).trans eq.symm
    · exact Or.inl edge
  have available : ({0,1}:Tile)∈base.edges ∧ base.rim {0,1}=true ∧ ({1,2}:Tile)∈base.edges ∧ base.rim {1,2}=true:=by
    native_decide
  obtain ⟨a,first⟩:=atSide (by decide : (0:Node)≠1) available.1 available.2.1
  obtain ⟨b,second⟩:=atSide (by decide : (1:Node)≠2) available.2.2.1 available.2.2.2
  let s:=region a b
  have restricted : s.Represents X :=
    represents_filter base R _ (fun f hf => decide_eq_true ⟨first f hf, second f hf⟩)
  have count : X.card = 11 := DiskCovering.N28.Lower.B17.Several.NineChart.count S L h17 hk Q
  have ran : Classification.OneDeepPatch.Fast.run s (Classification.OneDeepPatch.Fast.build s) (finish s) X.card ∅ ⟨(Classification.OneDeepPatch.Fast.build s).waiting, (Classification.OneDeepPatch.Fast.build s).free⟩ = true := by
    rw [count]
    exact exhaustive a b
  have answer : finish s X = true := Classification.OneDeepPatch.Fast.sound s restricted (finish s) ran
  have valid:rank wide X=true:=by
    apply List.all_eq_true.mpr
    intro i hi
    have low : 9 ≤ i.val := by
      change i ∈ ([9, 10] : List Node) at hi
      rcases List.mem_cons.mp hi with e | tail
      · rw [e]
        decide
      · rw [List.mem_singleton.mp tail]
        decide
    exact decide_eq_true (degrees i low)
  have filled:complete X:=L.T.clique hp
  have both : (!rank false X || found false X)=true ∧ (!rank true X || found true X)=true := by
    have closed : s.closed X = true := s.closed_of_represents restricted
    unfold finish at answer
    rw [closed, decide_eq_true filled, Bool.not_true, Bool.false_or, Bool.false_or] at answer
    exact Bool.and_eq_true_iff.mp answer
  apply extract wide
  cases wide
  · simpa only [valid,Bool.not_true,Bool.false_or] using both.1
  · simpa only [valid,Bool.not_true,Bool.false_or] using both.2
end
end DiskCovering.N28.Lower.B17.Several.Nine
