module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Leaves.K9.LeafNineTariff Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur

structure Box where
  model : Nat
  lo : List Nat
  hi : List Nat
  weights : List Nat
  pins : List Int
  deriving Inhabited

abbrev Segment := Nat×Nat×Nat
def anchors := (List.range 17).flatMap fun j=>[(j,17+j,1),(j,17+(j+1)%17,1)]

def rimLegs (k : Nat) (b : Box) (i : Nat) : List Segment:=
  let w:=47+i
  let l:=b.lo.getD (i+1) 0
  let d:=b.hi.getD (i+1) 17-l
  [(w,34+i,1),(w,34+(i+1)%k,1)]++
    if d≤4 then [(w,(if d%2=1 then 0 else 17)+(l+d/2)%17,d+1)] else []

def coreLegs (k : Nat) (fs : List Triangle) : List Segment:=
  fs.zipIdx.flatMap fun (f,j)=>
    [(64+k+j,34+f.1,1),(64+k+j,34+f.2.1,1),(64+k+j,34+f.2.2,1)]

def fanLegs (k : Nat) (b : Box) (j : Nat) : List Segment:=
  let cs:=(List.range k).filter fun i=>decide (b.lo.getD i 0≤j ∧ j<b.hi.getD (i+1) 17)
  let l:=cs.headD k
  let n:=cs.length
  if 1≤n ∧ n≤4 ∧ cs.getLastD k+1=l+n then
    let endNode:=(if n%2=1 then 34 else 47)+(l+(n-1)/2)%k
    let u:=47+k+j
    [(u,endNode,n),(u,17+j,1),(u,17+(j+1)%17,1)]
  else []

def wires (k : Nat) (fs : List Triangle) (b : Box) : List Segment:=
  anchors++(List.range k).flatMap (rimLegs k b)++coreLegs k fs++(List.range 17).flatMap (fanLegs k b)

def rows (k : Nat) (fs : List Triangle) (b : Box) :=
  ((wires k fs b).zip b.weights).map (fun (t,p)=>rodRow (node t.1) (node t.2.1) ((p:ℚ)/1024) ((t.2.2:ℚ)^2))++
    b.pins.zipIdx.map (fun (v,i)=>pinRow (node i) ((v:ℚ)/2^44))

def check (k : Nat) (fs : List Triangle) (b : Box) :=
  decide (b.pins.length=17 ∧ b.weights.length=(wires k fs b).length) &&
  Classification.UnifiedKernels.HermitianBudget.check U BareCollar.ChordFloor.lower (rows k fs b) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective

theorem sound (k : Nat) (fs : List Triangle) (b : Box) (ok : check k fs b=true)
    (z : Fin 88→Point) (unit : ∀i : Nat,i<17→sqNorm (z (node i))=1)
    (measured : ∀s∈wires k fs b,sqDist (z (node s.1)) (z (node s.2.1))≤(s.2.2:ℝ)^2*(U:ℝ)^2)
    (low : (BareCollar.ChordFloor.lower:ℝ)≤eval z DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective) : False:=by
  obtain ⟨shape,checked⟩:=Bool.and_eq_true_iff.mp ok
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ checked z _ low
  intro r hr
  rcases List.mem_append.mp hr with leg|pin
  · obtain ⟨⟨t,p⟩,tm,rfl⟩:=List.mem_map.mp leg
    have h:=measured t (List.of_mem_zip tm).1
    simpa [rodRow,Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using h
  · obtain ⟨⟨d,i⟩,mem,rfl⟩:=List.mem_map.mp pin
    have hi: i<17:=by have h:=(List.mem_zipIdx' mem).1;rw [(of_decide_eq_true shape).1] at h;exact h
    exact pin_at_unit _ _ _ _ (unit i hi)

end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows
