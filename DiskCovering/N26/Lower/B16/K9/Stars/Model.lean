module

public import DiskCovering.N26.Lower.B16.K9.Stars.TangentData
public import DiskCovering.N26.Lower.B16.Spatial.Decode
public import DiskCovering.N26.Lower.B15.K10.Core.Projection

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars

open Caps.Residual.B16Caps.Fans Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric DiskCovering.N26.Lower.Candidate Classification.Uniform
open B15.K10.Core.Residual.B15TenCore.PinEnvelope DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped BigOperators

abbrev Band := B15.K10.Core.Residual.B15TenCore.Projection.Band
abbrev EdgeIx := Fin 64
abbrev X := Fin 296
def xCoord (v : Vertex) : X := ⟨2*v.val,by omega⟩
def yCoord (v : Vertex) : X := ⟨2*v.val+1,by omega⟩
def zCoord (v : Anchor) : X := ⟨152+v.val,by omega⟩
def dCoord (e : EdgeIx) : X := ⟨168+2*e.val,by omega⟩
def aCoord (e : EdgeIx) : X := ⟨169+2*e.val,by omega⟩
def terms (v : Vertex) (x y : ℤ) := [(xCoord v,x),(yCoord v,y)]
def liftCoord (i : Fin 152) : X := ⟨i.val,by omega⟩

inductive Form where
  | rod (rod : Paid) (axis : Fin 48)
  | pin (kind : Fin 6) (i : Anchor)
  | pair (i j : Anchor)
  | total (neg : Bool)
  | dir (e : EdgeIx) (axis : Fin 48)
  | tangent (e : EdgeIx) (k : Fin 11)
  | box (e : EdgeIx) (k : Fin 3)
  | star (v : Label)

structure System where
  fan : List (List Nat)
  core : Nat
  faces : Faces
  bands : Array Band
  edges : Array (Center×Center)
  rows : Array (Form×Nat)

def System.mat (s : System) := closed s.faces
def System.band (s : System) (i : Anchor) := s.bands[i.val]?.getD default
def System.edge (s : System) (e : EdgeIx) := s.edges[e.val]?.getD (0,0)
def System.packet (s : System) : Spatial.Residual.B16Spatial.System := ⟨s.faces,#[]⟩
def System.mid (s : System) := ∑ i : Anchor,(s.band i).pin.mid
def System.edgeFor (s : System) (a b : Center) : EdgeIx :=
  ((List.finRange 64).find? fun e => decide (s.edge e=(a,b) ∨ s.edge e=(b,a))).getD 0

def Form.edgesOK (s : System) : Form → Bool
  | .rod r k => (Spatial.Residual.B16Spatial.Constraint.rod r (Spatial.Residual.B16Spatial.axes k)).ok s.packet.packet s.mat
  | .dir e k => decide (e.val<s.edges.size) && (Spatial.Residual.B16Spatial.axes k).ok
  | .tangent e _ => decide (e.val<s.edges.size)
  | .box e _ => decide (e.val<s.edges.size)
  | .star v => decide (s.faces.toFinset.card=34) && ((List.finRange 26).all fun j =>
      let i := centerLabel v
      let e := s.edgeFor i j
      decide (j∈adjacentLabels s.faces i → s.edge e=(i,j) ∨ s.edge e=(j,i)))
  | _ => true

def Form.row (s : System) : Form → Row 296
  | .rod r k =>
    let t := (Spatial.Residual.B16Spatial.Constraint.rod r (Spatial.Residual.B16Spatial.axes k)).row
    ⟨t.terms.map (fun z => (liftCoord z.1,z.2)),t.bound⟩
  | .pin k i =>
    let b := s.band i
    let p := b.pin
    let v := pinIx i
    match k.val with
    | 0 => ⟨terms v (-b.cx) (-b.sy),-b.floor+2⟩
    | 1 => ⟨terms v b.cx b.sy,grid+2⟩
    | 2 => ⟨terms v (-b.sy) b.cx ++ [(zCoord i,-62831853)],⌈(grid:ℚ)*p.tangentError⌉⟩
    | 3 => ⟨terms v b.sy (-b.cx) ++ [(zCoord i,62831853)],⌈(grid:ℚ)*p.tangentError⌉⟩
    | 4 => ⟨[(zCoord i,grid)],⌈(grid:ℚ)*p.width⌉⟩
    | _ => ⟨[(zCoord i,-grid)],⌈(grid:ℚ)*p.width⌉⟩
  | .pair i j => ⟨[(zCoord j,grid),(zCoord i,-grid)],
    ⌈(grid:ℚ)*((matrixGet D0 s.mat i j:ℚ)/D0-(s.band j).pin.mid+(s.band i).pin.mid)⌉⟩
  | .total neg =>
    ⟨(List.finRange 16).map fun i => (zCoord i,if neg then -grid else grid),
     ⌈(grid:ℚ)*(if neg then s.mid-15/2 else 15/2-s.mid)⌉⟩
  | .dir e k =>
    let a := Spatial.Residual.B16Spatial.axes k
    let sites := s.edge e
    ⟨terms (siteIx sites.1) a.x a.y ++ terms (siteIx sites.2) (-a.x) (-a.y) ++
        [(dCoord e,-(a.size:ℤ))],0⟩
  | .tangent e k => ⟨[(dCoord e,grid),(aCoord e,(tariff k).slope)],(tariff k).fee⟩
  | .box e k =>
    match k.val with
    | 0 => ⟨[(aCoord e,-grid)],0⟩
    | 1 => ⟨[(aCoord e,2*grid)],grid⟩
    | _ => ⟨[(dCoord e,-grid)],0⟩
  | .star v =>
    let i := centerLabel v
    ⟨((List.finRange 26).filter (fun j => decide (j∈adjacentLabels s.faces i))).map
       (fun j => (aCoord (s.edgeFor i j),-grid)),-grid⟩

def Form.edgesOKWith (s : System) (mat : Array (Array Int)) : Form → Bool
  | .rod r k => (Spatial.Residual.B16Spatial.Constraint.rod r (Spatial.Residual.B16Spatial.axes k)).ok s.packet.packet mat
  | f => f.edgesOK s

def Form.rowWith (s : System) (mat : Array (Array Int)) (mid : Rat) : Form → Row 296
  | .pair i j => ⟨[(zCoord j,grid),(zCoord i,-grid)],
    ⌈(grid:ℚ)*((matrixGet D0 mat i j:ℚ)/D0-(s.band j).pin.mid+(s.band i).pin.mid)⌉⟩
  | .total neg =>
    ⟨(List.finRange 16).map fun i => (zCoord i,if neg then -grid else grid),
     ⌈(grid:ℚ)*(if neg then mid-15/2 else 15/2-mid)⌉⟩
  | f => f.row s

theorem Form.edgesOKWith_eq (s : System) (f : Form) :
    f.edgesOKWith s s.mat = f.edgesOK s := by cases f <;> rfl

theorem Form.rowWith_eq (s : System) (f : Form) :
    f.rowWith s s.mat s.mid = f.row s := by cases f <;> rfl

def System.weights (s : System) := (List.finRange s.rows.size).map fun j => (j,s.rows[j].2)
def System.valid (s : System) : Bool :=
  (decide (s.faces.toFinset ⊆ (network s.fan s.core).toFinset) &&
   s.faces.all (fun f => decide (f.card=3))) &&
  (((List.finRange 16).all (fun i =>
      let p := (s.band i).pin
      p.check && decide (p.mid-p.width≤lowerAngle s.mat i ∧ upperAngle s.mat i≤p.mid+p.width))) &&
   (s.edges.all (fun e => decide (e.2∈adjacentLabels s.faces e.1)) &&
   (s.rows.toList.all (fun x => x.1.edgesOK s) &&
    DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.check (fun j : Fin s.rows.size => s.rows[j].1.row s) (fun _ => 1) s.weights)))

/-- Reuse the closure matrix across every angular gate and priced row. -/
def System.validCached (s : System) : Bool :=
  let mat := s.mat
  let mid := s.mid
  let prices := Vector.ofFn (fun j : Fin s.rows.size => s.rows[j].1.rowWith s mat mid)
  (decide (s.faces.toFinset ⊆ (network s.fan s.core).toFinset) &&
   s.faces.all (fun f => decide (f.card=3))) &&
  (((List.finRange 16).all (fun i =>
      let p := (s.band i).pin
      p.check && decide (p.mid-p.width≤lowerAngle mat i ∧ upperAngle mat i≤p.mid+p.width))) &&
   (s.edges.all (fun e => decide (e.2∈adjacentLabels s.faces e.1)) &&
   (s.rows.toList.all (fun x => x.1.edgesOKWith s mat) &&
    DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.check prices.get (fun _ => 1) s.weights)))

@[csimp] theorem System.valid_eq_cached : System.valid = System.validCached := by
  funext s
  simp only [System.valid, System.validCached, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,
    Form.rowWith_eq, Form.edgesOKWith_eq]

end DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
