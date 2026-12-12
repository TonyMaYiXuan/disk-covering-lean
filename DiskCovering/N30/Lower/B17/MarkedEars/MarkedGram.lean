module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedRoles

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedGram
open Root (upperRadiusQ)
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout

abbrev NatMatrix := Array (Array Nat)
abbrev ZRow := Array Int
abbrev ZMatrix := Array ZRow
def grid : Nat := 2^48
def small : Nat := 2^21
def unit : Int := 2^22

def addCell (A : NatMatrix) (i j add : Nat) : NatMatrix :=
  A.modify i (fun row=>row.modify j (·+add))

/-- A trial response proposes only the seventeen signed prices. Acceptance is
always decided separately on the original 88 points and all 157 actual rods. -/
def response (edges : List Wire) (w : Array Nat) : ZMatrix := Id.run do
  let mut A : NatMatrix:=Array.replicate 88 (Array.replicate 88 0)
  for (e,k) in edges.zipIdx do
    A:=addCell A (max e.1 e.2) (min e.1 e.2) (w.getD k 0 * (grid/1024))
  for index in [0:71] do
    let p:=87-index
    let row:=A.getD p #[]
    let ns:=(List.range p).filter fun i=>row.getD i 0>0
    let total:=(ns.map fun i=>row.getD i 0).sum
    for i in ns do
      for j in ns.takeWhile (· < i) do
        A:=addCell A i j (row.getD i 0 * row.getD j 0 / total)
  return (List.range 17).toArray.map fun i=>
    let entry:=fun j=>(A.getD (max i j) #[]).getD (min i j) 0
    let total:=((List.range 17).map entry).sum
    (List.range 17).toArray.map fun j=>
      if i=j then (grid/4:Int)-(total:Int)
      else (entry j:Int)-(if (i+1)%17=j ∨ (j+1)%17=i then (grid/8:Int) else 0)

def dot (v w : ZRow) : Int := (v.zip w).foldl (fun acc p=>acc+p.1*p.2) 0

def normalize (v : ZRow) : ZRow :=
  let len:=(dot v v).toNat.sqrt
  if len=0 then (Array.replicate v.size (0:Int)).set! 0 unit
  else v.map fun a=>a*unit/(len:Int)

def pointUpdate (P V : ZMatrix) (dim i : Nat) (ring : Int) : ZRow :=
  let row:=P.getD i #[]
  let left:=V.getD ((i+16)%17) #[]
  let right:=V.getD ((i+1)%17) #[]
  (List.range dim).toArray.map fun k=>
    let s:=(row.zip V).foldl (fun a p=>a+p.1 * p.2.getD k 0) 0
    s+ring*(if k%2=0 then right.getD (k+1) 0-left.getD (k+1) 0
            else left.getD (k-1) 0-right.getD (k-1) 0)

def initial (seed : ZMatrix) (dim : Nat) : ZMatrix :=
  if dim=2 then seed.map (fun v=>normalize (v.extract 0 2)) else seed

def short (P : ZMatrix) : ZMatrix :=
  (P.toList.zipIdx.map fun (row,i)=>
    (row.toList.zipIdx.map fun (v,j)=>if i=j then 0 else v*(small:Int)/(grid:Int)).toArray).toArray

def sweep (P V : ZMatrix) (dim : Nat) : ZMatrix := Id.run do
  let mut v:=V
  for i in [0:17] do
    let step:=normalize (pointUpdate P v dim i (small/4:Int))
    let old:=v.getD i #[]
    v:=v.set! i (normalize ((step.zip old).map fun (a,b)=>33*a-13*b))
  return v

def phases (P V : ZMatrix) (dim : Nat) : ZRow :=
  (List.range 17).toArray.map fun i=>
    let v:=V.getD i #[]
    dot (pointUpdate P V dim i (grid/4:Int)) v / dot v v

def cap (weights : Array Nat) : Int :=
  let bill:=upperRadiusQ^2 * (weights.toList.sum:ℚ)/1024
  let t:=(Ears.EarPartition.target-1/100000-1/10^10-bill)*(grid:ℚ)
  t.num/(t.den:Int)

def center (weights : Array Nat) (v : ZRow) : ZRow :=
  let offset:=(cap weights-v.toList.sum)/17
  v.map (·+offset)

def accepts (z : Rings.RingMesh.Code 11) (fs : List Triangle) (weights : Array Nat) (d : ZRow) :=
  DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod.check (state z fs 1024 weights grid d) Ears.EarPartition.target

def findPhase (predicate : ZRow→Bool) (P Q : ZMatrix) (weights : Array Nat)
    (dim : Nat) : Nat→Nat→ZMatrix→Option ZRow
  | 0,_,_=>none
  | n+1,d,V=>
    let next:=sweep Q V dim
    if d∈([2,4,8,16,32,64]:List Nat) then
      let answer:=center weights (phases P next dim)
      if predicate answer then some answer else findPhase predicate P Q weights dim n (d+1) next
    else findPhase predicate P Q weights dim n (d+1) next

theorem findPhase_valid (f : ZRow→Bool) (P Q : ZMatrix) (weights : Array Nat)
    (dim : Nat) (d : ZRow) (n pos : Nat) (V : ZMatrix)
    (found : findPhase f P Q weights dim n pos V=some d) : f d=true := by
  induction n generalizing pos V with
  | zero => simp [findPhase] at found
  | succ n ih =>
    simp only [findPhase] at found
    split at found
    · split at found
      next h => exact Option.some.inj found ▸ h
      next _ => exact ih _ _ found
    · exact ih _ _ found

/-- All proposed anchor diagonals for one tariff use the same 71 eliminated stars.
The retained rods and their original cost are computed once per tariff. -/
structure ResponseFee where
  retained : Energy.Schur.Exact.HermitianSchur.Terms 17
  originalCost : ℚ

def responseFee (w:Rings.RingMesh.Code 11) (fs:List Triangle) (weights:Array Nat) : ResponseFee :=
  let wires:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.edges (state w fs 1024 weights grid #[])
  ⟨DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.retained (Classification.UnifiedKernels.SparseStars.run DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.pivots wires),
   (DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.wireCost wires:ℚ)*upperRadiusQ^2⟩

def pinCheck (C:ResponseFee) (size:Nat) (d:ZRow):Bool:=
  decide (0<(1024:Nat) ∧ (1024:Nat)≤1024 ∧ grid>0 ∧ size=157 ∧ d.size=17 ∧
    C.originalCost+(DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.diagonalSum d (List.finRange 17):ℚ)<grid*Ears.EarPartition.target) &&
  Energy.Schur.Exact.HermitianSchur.check (Classification.UnifiedKernels.HermitianBudget.scale (2^17:ℚ) (DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.reverseTerms
    ((C.retained++DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.diagonal d (List.finRange 17))++
      Classification.UnifiedKernels.HermitianBudget.scale (-(grid:ℚ)) DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.objective)))

private theorem pin_irrel (p1 p2 : Rings.RingArea.Packet)
    (h1 : p1.rodGrid = p2.rodGrid) (h2 : p1.rod = p2.rod)
    (h3 : p1.pinGrid = p2.pinGrid) (h4 : p1.cells = p2.cells) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.edges p1 = DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.edges p2 := by
  cases p1; cases p2; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

theorem pinCheck_sound (w:Rings.RingMesh.Code 11) (fs:List Triangle) (weights:Array Nat) (d:ZRow)
    (yes:pinCheck (responseFee w fs weights) weights.size d=true):accepts w fs weights d=true:=by
  apply Bool.or_eq_true_iff.mpr
  refine Or.inl ?_
  have hedges : DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.edges (state w fs 1024 weights grid d) =
      DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.edges (state w fs 1024 weights grid #[]) :=
    pin_irrel _ _ rfl rfl rfl rfl
  unfold DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.check DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.normalized DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.target
  rw [hedges]
  unfold pinCheck responseFee at yes
  generalize DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.edges (state w fs 1024 weights grid #[]) = wires at yes ⊢
  dsimp only [state] at yes ⊢
  exact yes

def propose (w:Rings.RingMesh.Code 11) (fs:List Triangle) (seed:ZMatrix)
    (weights:Array Nat) (hints:List ZRow) (valid:ZRow→Bool):Option ZRow:=
  let cheap:=(hints.map (center weights)).find? valid
  cheap.orElse fun _=>
    let P:=response (rods w fs) weights
    let Q:=short P
    (findPhase valid P Q weights 2 64 1 (initial seed 2)).orElse fun _=>
      findPhase valid P Q weights 8 64 1 (initial seed 8)

private theorem propose_sound (w:Rings.RingMesh.Code 11) (fs:List Triangle) (seed:ZMatrix)
    (weights:Array Nat) (hints:List ZRow) (valid:ZRow→Bool) (d:ZRow)
    (ok:propose w fs seed weights hints valid=some d):valid d=true:=by
  unfold propose at ok
  cases h:(hints.map (center weights)).find? valid with
  | some v=>
    simp only [h,Option.orElse,Option.some.injEq] at ok
    subst v
    exact List.find?_some h
  | none=>
    simp only [h,Option.orElse] at ok
    let P:=response (rods w fs) weights
    let Q:=short P
    cases g:findPhase valid P Q weights 2 64 1 (initial seed 2) with
    | some y=>
      change (findPhase _ P Q weights 2 _ _ _).orElse _=some d at ok
      rw [g] at ok
      obtain rfl:=Option.some.inj ok
      exact findPhase_valid _ _ _ _ _ _ _ _ _ g
    | none=>
      change (findPhase _ P Q weights 2 _ _ _).orElse _=some d at ok
      rw [g] at ok
      exact findPhase_valid _ _ _ _ _ _ _ _ _ ok

def fit (w:Rings.RingMesh.Code 11) (fs:List Triangle) (seed:ZMatrix)
    (weights:Array Nat) (hints:List ZRow):Option ZRow:=
  let fee:=responseFee w fs weights
  propose w fs seed weights hints (pinCheck fee weights.size)

theorem fit_sound {w:Rings.RingMesh.Code 11} {fs:List Triangle} {seed:ZMatrix}
    {weights:Array Nat} {hints:List ZRow} {d:ZRow} (ok:fit w fs seed weights hints=some d):
    accepts w fs weights d=true:=
  pinCheck_sound w fs weights d (propose_sound w fs seed weights hints _ d ok)

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedGram
