module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B17.Several.NinePrune
public import DiskCovering.N28.Lower.B17.Several.NineShape
public import DiskCovering.N28.Lower.B17.K9.Core
public import DiskCovering.N28.Lower.B17.K9.CorePorts
meta import DiskCovering.N28.Lower.B17.Several.NinePrune
meta import DiskCovering.N28.Lower.B17.Several.NineShape
meta import DiskCovering.N28.Lower.B17.K9.Core
meta import DiskCovering.N28.Lower.B17.K9.CorePorts

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius)
open DiskCovering.N28.Lower.Energy.Area.Network
open K10.TenBodies (Body)
open K10.TenOrientation (Triple)
open Exact.Certificate.CompactData
open DiskCovering.N28.Lower.B17.Several.NineChart (Node)
open K10.TenGrid (Contains)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization

structure Item where
  key : Nat
  spec : Spec
deriving Inhabited

def readChild : Reader (Fin 4) := fun c => do
  let (n,c)←readNat c
  if h : n<4 then return (⟨n,h⟩,c) else none

def readItem (archive : Array Body) : Reader Item:=fun c=>do
  let (key,c)←readNat c
  let (n,c)←readNat c
  let b←archive[n]?
  let (f,c)←readNat c
  let (j,c)←K10.TenBodies.readNode c
  let (p,c)←readList readChild c
  return (⟨key,⟨b,b.faces[f]?,j,p⟩⟩,c)
def items:=(Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.Several.NineData.cells (readList (readItem bodies))).getD []
def rowsMatch (r : Row):=items.all fun item=>item.key != r.key || inspect (47/100) item.spec r
private theorem rows_match : K9.NineCore.blocks.Forall (fun b=>b.2.rows.all rowsMatch=true):=by
  simp only [K9.NineCore.blocks,List.forall_cons]
  repeat' apply And.intro
  all_goals first | exact True.intro | native_decide
private theorem inputs : items.all (fun i=>decide (i.key∈K9.NineCore.keyGroups.flatten))=true:=by native_decide

theorem genuine (i : Item) (h:i∈items) : ∃ r:Row,check r=true ∧ inspect (47/100) i.spec r=true ∧ r.key=i.key:=by
  have listed:=of_decide_eq_true (List.all_eq_true.mp inputs i h)
  obtain ⟨b,hb,r,hr,eq,_⟩:=K9.NineCore.at_key i.key listed
  have test:=List.all_eq_true.mp (List.forall_iff_forall_mem.mp rows_match b hb) r hr
  have ok:=List.all_eq_true.mp test i h
  exact ⟨r,b.2.checked_rows r hr,by simpa [eq] using ok,eq⟩

def portItems:=(Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.Several.NinePortData.cells (readList (readItem portBodies))).getD []
def portTable:=(Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.Several.NinePortData.debt (readArray readNat)).getD #[]
def portPrice (b : Body) : ℚ := ((portTable[b.key]?.getD 0 : Nat):ℚ)/10000
attribute [irreducible] items portItems portTable

private def portRow (r : Row):=portItems.all fun item=>item.key != r.key || inspect (portPrice item.spec.body) item.spec r
private theorem portMatches : K9.NineCorePorts.blocks.Forall (fun b=>b.2.rows.all portRow=true):=by
  simp only [K9.NineCorePorts.blocks,List.forall_cons]
  repeat' apply And.intro
  all_goals first | exact True.intro | native_decide
private theorem portInputs : portItems.all (fun i=>decide (i.key∈K9.NineCorePorts.keyGroups.flatten))=true:=by native_decide

theorem priced_port (i : Item) (h:i∈portItems) : ∃ r:Row,check r=true ∧ inspect (portPrice i.spec.body) i.spec r=true :=by
  have listed:=of_decide_eq_true (List.all_eq_true.mp portInputs i h)
  obtain ⟨b,hb,r,hr,eq,_⟩:=K9.NineCorePorts.at_key i.key listed
  have test:=List.all_eq_true.mp (List.forall_iff_forall_mem.mp portMatches b hb) r hr
  have ok:=List.all_eq_true.mp test i h
  exact ⟨r,b.2.checked_rows r hr,by simpa [eq] using ok⟩

/-- The search rank omits the full triangle list in a body. An index hit
still compares the entire original specification using decidable equality. -/
def specRank (s : Spec) : Nat :=
  let face:=match s.face with
    | none => 0
    | some (a,b,c) => 1 + (a.val*11+b.val)*11+c.val
  let child:=s.path.foldl (fun n i => 5*n+i.val+1) 1
  ((s.body.key*11+s.near.val)*2048+face)*78125+child

structure Catalogue where
  entries : List Item
  index : Array {s // s∈(entries.map Item.spec).toFinset}

def coreIndex := Classification.AnnularCensus.lookupIndex specRank (items.map Item.spec)
def portIndex := Classification.AnnularCensus.lookupIndex specRank (portItems.map Item.spec)
attribute [irreducible] coreIndex portIndex
def coreCatalogue : Catalogue := ⟨items,coreIndex⟩
def portCatalogue : Catalogue := ⟨portItems,portIndex⟩

def search (archive : Catalogue) (b : Body) (near : Node) (f : Option Triple) (path : List (Fin 4)):Bool:=
  Exact.Certificate.FinsetMembershipIndex.contains specRank archive.index ⟨b,f,near,path⟩
def tree (archive : Catalogue) (b : Body) (near : Node) (t : Triple) (p : List (Fin 4)) : Nat→Bool
 | 0=>prune t p || search archive b near (some t) p
 | n+1=>prune t p || search archive b near (some t) p || (List.finRange 4).all (fun q=>tree archive b near t (p++[q]) n)
def covers (archive : Catalogue) (b : Body) (z : Node) :=search archive b z none [] || b.faces.all (fun t=>decide (z∉K10.TenOrientation.corners t) || tree archive b z t [] 6)
theorem all_core : bodies.all (fun b=>covers coreCatalogue b 9 && covers coreCatalogue b 10)=true:=by native_decide
theorem all_ports : portBodies.all (fun b=>covers portCatalogue b 9 && covers portCatalogue b 10)=true:=by native_decide

noncomputable section
open scoped Classical
variable (archive : Catalogue)
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A) (F : Origin M)
def Chosen := ∃ i∈archive.entries,i.spec.body=M.body ∧ i.spec.near=F.near ∧
    ∀ t,i.spec.face=some t → t=F.triangle ∧ Contains (mesh i.spec.path) (F.weights 1) (F.weights 2)
private theorem choose {f : Option Triple} {p : List (Fin 4)} (ok : search archive M.body F.near f p=true)
    (physical : ∀ t,f=some t → t=F.triangle ∧ Contains (mesh p) (F.weights 1) (F.weights 2)):Chosen archive M F:=by
  let q : Spec := ⟨M.body,f,F.near,p⟩
  have member : q∈(archive.entries.map Item.spec).toFinset :=
    Exact.Certificate.FinsetMembershipIndex.contains_mem specRank archive.index q ok
  obtain ⟨i,hi,hit⟩:=List.mem_map.mp (List.mem_toFinset.mp member)
  refine ⟨i,hi,congrArg Spec.body hit,congrArg Spec.near hit,?_⟩
  intro t same
  rw [show i.spec.path=p from congrArg Spec.path hit]
  exact physical t ((show i.spec.face=f from congrArg Spec.face hit).symm.trans same)
private theorem descend_tree (hn : NormalizedCover d upperRadius) (n : Nat) (p : List (Fin 4))
    (hit : Contains (mesh p) (F.weights 1) (F.weights 2)) (ok : tree archive M.body F.near F.triangle p n=true):
    Chosen archive M F:=by
  induction n generalizing p with
  | zero=>
    have live:=keep M F hn p hit
    apply choose archive M F (by simpa only [tree,live,Bool.false_or] using ok)
    intro t ht;exact ⟨(Option.some.inj ht).symm,hit⟩
  | succ n ih=>
    have live:=keep M F hn p hit
    have pair : search archive M.body F.near (some F.triangle) p=true ∨ (List.finRange 4).all (fun q=>tree archive M.body F.near F.triangle (p++[q]) n)=true :=
      Bool.or_eq_true_iff.mp (by simpa only [tree,live,Bool.false_or] using ok)
    rcases pair with priced|part
    · apply choose archive M F priced
      intro t ht;exact ⟨(Option.some.inj ht).symm,hit⟩
    · obtain ⟨q,yes⟩:=descend p hit
      exact ih _ yes (List.all_eq_true.mp part q (List.mem_finRange _))

theorem chosen (hn : NormalizedCover d upperRadius)
    (tested : covers archive M.body 9=true ∧ covers archive M.body 10=true):Chosen archive M F:=by
  have near : F.near=9 ∨ F.near=10:=by
    by_cases e:F.near.val=9
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext (by have:=F.near.isLt;have:=F.deep;change F.near.val=10;omega))
  have coverage : covers archive M.body F.near = true := by
    rcases near with e | e
    · exact (congrArg (covers archive M.body) e).trans tested.1
    · exact (congrArg (covers archive M.body) e).trans tested.2
  rcases Bool.or_eq_true_iff.mp coverage with paid|onFace
  · exact choose archive M F paid (fun _ h=>by cases h)
  · have test:=List.all_eq_true.mp onFace F.triangle F.member
    have yes:tree archive M.body F.near F.triangle [] 6=true:=by simpa [F.atFace] using test
    exact descend_tree archive M F hn 6 [] (start M F) yes
end
end DiskCovering.N28.Lower.B17.Several.Nine
