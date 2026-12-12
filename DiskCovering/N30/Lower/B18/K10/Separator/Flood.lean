module

public import DiskCovering.N30.Lower.B18.K10.Separator.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

abbrev Adj := Array (List Site)

def edgeIndex (a b : Site) := 30*(Planar.Mesh.B18Actual.RawMesh.vertex a-18)+(Planar.Mesh.B18Actual.RawMesh.vertex b-18)
def addAt (v : Adj) (a b c : Site) :=
  let j:=edgeIndex a b
  v.setIfInBounds j (c::v[j]?.getD [])
def neighbors (v : Adj) (a b : Site) := v[edgeIndex a b]?.getD []
def put (v : Adj) (f : List Nat) :=
  match f.map (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.decode Planar.Mesh.B18Actual.RawMesh.zero) with
  | [a,b,c]=>addAt (addAt (addAt (addAt (addAt (addAt v a b c) b a c) b c a) c b a) c a b) a c b
  | _=>v
def joins (s : Finset (Finset Site)) := (Planar.Mesh.B18Actual.RawMesh.rows s).foldl put (Array.replicate 900 [])
def around (a b c : Site) : Tri :=
  if Planar.Mesh.B18Actual.RawMesh.vertex a≤Planar.Mesh.B18Actual.RawMesh.vertex b && Planar.Mesh.B18Actual.RawMesh.vertex a≤Planar.Mesh.B18Actual.RawMesh.vertex c then (a,b,c)
  else if Planar.Mesh.B18Actual.RawMesh.vertex b≤Planar.Mesh.B18Actual.RawMesh.vertex c then (b,c,a) else (c,a,b)
def turns (t : Tri) : List (Edge×Site) :=
  [((t.1,t.2.1),t.2.2),((t.2.1,t.2.2),t.1),((t.2.2,t.1),t.2.1)]
def further (v : Adj) (barrier : Finset Edge) (t : Tri) : List Tri:=
  (turns t).flatMap fun (edge,opposite)=>
    if edge∈barrier ∨ edge.swap∈barrier then [] else
      ((neighbors v edge.2 edge.1).filter (·!=opposite)).map (around edge.2 edge.1)

def grow (v : Adj) (barrier : Finset Edge) : Nat→List Tri→Finset Tri→Finset Tri
  | 0,_,seen=>seen
  | _+1,[],seen=>seen
  | k+1,t::work,seen=>
    if t∈seen then grow v barrier k work seen
    else grow v barrier k (further v barrier t++work) (insert t seen)

def candidates {n : Nat} (v : Adj) (rs : Fin n→Edge) (first : Edge) (arc : Finset Edge) : List (Side n) :=
  let locked:=Finset.univ.image rs
  (neighbors v first.1 first.2).map fun z=>
    let t:=around first.1 first.2 z
    let fs:=grow v locked 160 [t] ∅
    let pay:=fun j=>
      let e:=rs j
      let options:=(neighbors v e.1 e.2).map (around e.1 e.2)
      (options.find? (fun f=>decide (f∈fs))).getD t
    ⟨fs,rs,pay,arc⟩

inductive Route where
  | three (p b : Site)
  | four (p s b : Site)
  deriving DecidableEq
def Route.rev : Route→Route
  | .three a b=>.three b a
  | .four a b c=>.four c b a
def Route.n : Route→Nat | .three ..=>3 | .four ..=>4

def tries3 (v : Adj) (a p s b : Site) (arc : Finset Edge) : List (Side 3):=
  candidates v ![(a,p),(p,s),(s,b)] (a,p) arc
def tries4 (v : Adj) (a p s t b : Site) (arc : Finset Edge) : List (Side 4):=
  candidates v ![(a,p),(p,s),(s,t),(t,b)] (a,p) arc

/-- A side threshold is applied to the reconstructed original boundary and
the actual number of its certified remaining faces. -/
def bought (v : Adj) (S : Finset (Finset Site)) (start : Nat) (j : Fin 17) (path : Route) : Bool :=
  let k:=j.val+1
  let arc:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.arc (start+k) (18-k)
  let a:=own start
  let b:=own (start+k)
  match path with
  | .three p s=>(tries3 v a p s b arc).any (fun v=>DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal.within 3 j v.faces.card && checks S v)
  | .four p s t=>(tries4 v a p s t b arc).any (fun v=>DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal.within 4 j v.faces.card && checks S v)

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M T.P
variable (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "S" => Stars.B18Actual.TenStarBudget.region C W

include hb hm actual in
theorem paid (v : Adj) (start : Nat) (j : Fin 17) (path : Route) (hit : bought v S start j path=true) :
    Real.pi<Classification.ShortCaps.arcTurn D (J start) 0 (j.val+1):=by
  cases path with
  | three p s=>
    obtain ⟨w,used,truth⟩:=List.any_eq_true.mp hit
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp used
    obtain ⟨fee,check⟩:=Bool.and_eq_true_iff.mp truth
    exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal.three M T hb hm C actual _ check start j p s rfl rfl fee
  | four p s t=>
    obtain ⟨w,used,truth⟩:=List.any_eq_true.mp hit
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp used
    obtain ⟨fee,check⟩:=Bool.and_eq_true_iff.mp truth
    exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal.four M T hb hm C actual _ check start j p s t rfl rfl fee

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood
