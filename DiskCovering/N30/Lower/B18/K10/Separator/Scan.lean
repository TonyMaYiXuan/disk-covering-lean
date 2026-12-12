module

public import DiskCovering.N30.Lower.B18.K10.Separator.Flood

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorScan
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood Stars.B18Actual.TenStarBudget
open scoped BigOperators

def alpha (i : Nat) := own (i%10)
def reference (C : Finset (Finset Site)) := C ∪ (Finset.univ : Finset (Fin 10)).biUnion (fun i=>
  let j:=i.val
  {({shell i,alpha j,alpha (j+1)}:Finset Site),{shell i,shell (i+1),alpha (j+1)}})
def refArc (b k : Nat) : Finset Edge := (Finset.range k).image (fun j=>(alpha (b+j),alpha (b+j+1)))
structure Rule where
  a : Nat
  b : Nat
  inside : Nat
  path : Route

def room {n : Nat} (arc : Finset Edge) (opts : List (Side n)) :=
  (opts.find? fun o=>decide (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges o.faces boundary=
    arc∪Finset.univ.image o.rods)).map (fun r=>r.faces.card)

def charged (v : Adj) (i j : Fin 10) (r : Route) : Option Rule:=Id.run do
  let a:=i.val
  let b:=j.val
  let m:=b-a
  let circle:=refArc b (10-m)
  let f:=match r with
    | .three x y=>room circle (tries3 v (alpha a) x y (alpha b) circle)
    | .four x y z=>room circle (tries4 v (alpha a) x y z (alpha b) circle)
  return f.map (fun rest=>⟨a,b,(34-m-r.n-rest)/2,r⟩)

def interiors : List Site := (List.finRange 10).map shell ++ [.inr (.inr false),.inr (.inr true)]
/-- The one-step exterior ring supplies possible separators. Its interior
counts only guide a search. Each rejection is checked on the actual annulus. -/
def rules (C : Finset (Finset Site)) : List Rule :=
  let index:=joins C
  let virtual:=joins (reference C)
  (List.finRange 10).flatMap fun a=>(List.finRange 10).flatMap fun b=>
    if a.val<b.val then
      let x:=shell a
      let y:=shell b
      let single:=if (neighbors index x y).isEmpty then [] else [Route.three x y]
      let double:=(interiors.filter (fun p=> !(neighbors index x p).isEmpty && !(neighbors index p y).isEmpty)).map
        (fun p=>Route.four x p y)
      (single++double).filterMap (charged virtual a b)
    else []

def opposite (j : Fin 17) : Fin 17 := ⟨16-j.val,by omega⟩
def reject (v : Adj) (S : Finset (Finset Site)) (r : Rule) (first last : Nat) : Bool :=
  let m:=last-first
  if 0<m && m<18 then
    let j:=Fin.ofNat 17 (m-1)
    let n:=r.path.n
    let inside:=r.inside
    let other:=13-n-inside
    DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal.within n j (42-m-n-2*inside) &&
      DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal.within n (opposite j) (42-(18-m)-n-2*other) &&
      bought v S first j r.path && bought v S (first+(j.val+1)) (opposite j) r.path.rev
  else false

def hits (C : Finset (Finset Site)) (w : Word) (list : List Rule) :=
  let S:=region C w
  let v:=joins S
  list.any fun r=>reject v S r («prefix» w (r.a+1)) («prefix» w r.b) ||
    reject v S r («prefix» w r.a) («prefix» w (r.b+1))

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M T.P
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
variable (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "S" => region C W

include hb hm actual in
theorem exclude (v : Adj) (r : Rule) (a b : Nat) : reject v S r a b=false:=by
  apply Bool.eq_false_iff.mpr
  intro blocked
  dsimp only [reject] at blocked
  split at blocked
  · let j:=Fin.ofNat 17 (b-a-1)
    let m:=j.val+1
    let k:=(opposite j).val+1
    obtain ⟨first,last⟩:=Bool.and_eq_true_iff.mp blocked
    have p:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood.paid M T hb hm C actual v a j r.path (Bool.and_eq_true_iff.mp first).2
    have q:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood.paid M T hb hm C actual v (a+m) (opposite j) r.path.rev last
    have bud:m+k=18:=by dsimp [m,k,opposite];omega
    have add:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.total M T hb a m k bud
    have back:Classification.ShortCaps.arcTurn D (J (a+m)) 0 k=Classification.ShortCaps.arcTurn D (J a) m k:=by
      simp only [Classification.ShortCaps.arcTurn,zero_add,DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.shift M T,Nat.add_assoc]
    change Real.pi<Classification.ShortCaps.arcTurn D (J (a+m)) 0 k at q
    rw [back] at q
    linarith only [p,q,add]
  · contradiction

include hb hm actual in
theorem physical (list : List Rule) : hits C W list=false:=by
  apply Bool.eq_false_iff.mpr
  intro blocked
  obtain ⟨r,_,h⟩:=List.any_eq_true.mp blocked
  rcases Bool.or_eq_true_iff.mp h with one|two
  · exact Bool.noConfusion ((exclude M T hb hm C actual _ r _ _).symm.trans one)
  · exact Bool.noConfusion ((exclude M T hb hm C actual _ r _ _).symm.trans two)

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorScan
