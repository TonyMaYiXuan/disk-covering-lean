module

public import DiskCovering.N26.Lower.B15.K10.Core.Phase
public import DiskCovering.N26.Lower.B15.K10.Core.PinEnvelope
public import DiskCovering.N26.Lower.Minimality.SignedFan
public import DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Projection
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification RimLast.Residual.B15RimLast RimLast.Residual.B15RimLast.ChartPath DiskCovering.N26.Lower.Residual.FanTopology
open DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.PinEnvelope DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent DiskCovering.N26.Lower.Minimality Macro.Residual.B15Macro.Angles
open scoped BigOperators

abbrev I := Fin 15
abbrev V := Fin 80
abbrev X := Fin 175
abbrev MatrixTable := Array (Array Int)
def grid : Int := 10000000

structure Band where
  lo : Int
  hi : Int
  cx : Int
  sy : Int
  floor : Int
  deriving Inhabited

def Band.pin (b : Band) : DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.PinEnvelope.Pin :=
  ⟨((b.lo+b.hi:ℤ):ℚ)/(2*grid),((b.hi-b.lo:ℤ):ℚ)/(2*grid),
   (b.cx:ℚ)/grid,(b.sy:ℚ)/grid,(b.floor:ℚ)/grid⟩

def Band.ok (m : MatrixTable) (i : I) (b : Band) : Bool :=
  b.pin.check && decide (b.pin.mid-b.pin.width≤DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.low m i ∧ DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.high m i≤b.pin.mid+b.pin.width)

inductive Form where
  | rod (a b : V) (x y : ℤ)
  | pin (kind : Fin 6) (i : I)
  | pair (i j : I)
  | total (minus : Bool)

def xIndex (v : V) : X := ⟨2*v.val,by omega⟩
def yIndex (v : V) : X := ⟨2*v.val+1,by omega⟩
def zIndex (i : I) : X := ⟨160+i.val,by omega⟩
def vertex (i : I) : V := ⟨i.val,by omega⟩
def two (v : V) (x y : Int) := [(xIndex v,x),(yIndex v,y)]
def totalMid (band : I → Band) : ℚ := ∑ i,(band i).pin.mid

def Form.terms (band : I → Band) : Form → List (X×Int)
  | .rod a b x y => two a x y ++ two b (-x) (-y)
  | .pin kind i =>
    let b := band i
    match kind.val with
    | 0 => two (vertex i) (-b.cx) (-b.sy)
    | 1 => two (vertex i) b.cx b.sy
    | 2 => two (vertex i) (-b.sy) b.cx ++ [(zIndex i,-62831853)]
    | 3 => two (vertex i) b.sy (-b.cx) ++ [(zIndex i,62831853)]
    | 4 => [(zIndex i,grid)]
    | _ => [(zIndex i,-grid)]
  | .pair i j => [(zIndex j,grid),(zIndex i,-grid)]
  | .total neg => (List.finRange 15).map fun i => (zIndex i,if neg then -grid else grid)

def Form.upper (band : I → Band) (m : MatrixTable) : Form → ℚ
  | .rod _ _ _ _ => (grid+2:ℤ)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u
  | .pin kind i =>
    let p := (band i).pin
    (grid:ℚ)*(match kind.val with
    | 0 => -p.floor+2*eps | 1 => 1+2*eps
    | 2 | 3 => p.tangentError | _ => p.width)
  | .pair i j => (grid:ℚ)*(DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.bound m i j-(band j).pin.mid+(band i).pin.mid)
  | .total neg => (grid:ℚ)*(if neg then totalMid band-7 else 7-totalMid band)

def Form.row (band : I → Band) (m : MatrixTable) (r : Form) : Row 175 :=
  ⟨r.terms band,⌈r.upper band m⌉⟩

def Form.allowed (fs : Faces) : Form → Bool
  | .rod a b x y =>
    (DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.allowed fs (label 11 a.val) (label 11 b.val) ||
     DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.allowed fs (label 11 b.val) (label 11 a.val)) &&
      decide (x^2+y^2≤(grid+2)^2)
  | _ => true

structure System where
  fan : List (List Nat)
  marked : Faces
  paths : List Segment
  bands : Array Band
  rows : Array (Form × Nat)

def System.faces (s : System) := Minimality.FanAddress.outside s.fan ++ s.marked
def System.band (s : System) (i : I) := s.bands[i.val]?.getD default
def System.mat (s : System) := DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.matrix s.faces s.paths
def System.weights (s : System) := (List.finRange s.rows.size).map fun i => (i,s.rows[i].2)
def System.check (s : System) : Bool :=
  let m := s.mat
  (List.finRange 15).any (fun i => decide (DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.bound m i i<0)) ||
   ((List.finRange 15).all (fun i => (s.band i).ok m i) &&
    (s.rows.toList.all (fun r => r.1.allowed s.faces) &&
      DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.check (fun i : Fin s.rows.size => s.rows[i].1.row s.band m) (fun _ => 2) s.weights))

def readBand : Exact.Certificate.CompactStream.Reader Band := fun c => do
  let (l,c) ← Exact.Certificate.CompactStream.readInt c
  let (h,c) ← Exact.Certificate.CompactStream.readInt c
  let (x,c) ← Exact.Certificate.CompactStream.readInt c
  let (y,c) ← Exact.Certificate.CompactStream.readInt c
  let (f,c) ← Exact.Certificate.CompactStream.readInt c
  return (⟨l,h,x,y,f⟩,c)

def readTerm : Exact.Certificate.CompactStream.Reader (Form×Nat) := fun c => do
  let (w,c) ← Exact.Certificate.CompactStream.readNat c
  let (kind,c) ← Exact.Certificate.CompactStream.readNat c
  if kind=0 then
    let (a,c) ← Macro.Residual.B15Macro.index 80 c
    let (b,c) ← Macro.Residual.B15Macro.index 80 c
    let (x,c) ← Exact.Certificate.CompactStream.readInt c
    let (y,c) ← Exact.Certificate.CompactStream.readInt c
    return ((.rod a b x y,w),c)
  else if h : kind≤6 then
    let (i,c) ← Macro.Residual.B15Macro.index 15 c
    return ((.pin ⟨kind-1,by omega⟩ i,w),c)
  else if kind=7 then
    let (i,c) ← Macro.Residual.B15Macro.index 15 c
    let (j,c) ← Macro.Residual.B15Macro.index 15 c
    return ((.pair i j,w),c)
  else if kind=8 ∨ kind=9 then
    return ((.total (kind==9),w),c)
  else none

def readFace : Exact.Certificate.CompactStream.Reader Face := fun c => do
  let (a,c) ← Exact.Certificate.CompactStream.readNat c
  let (b,c) ← Exact.Certificate.CompactStream.readNat c
  let (d,c) ← Exact.Certificate.CompactStream.readNat c
  return (⟨a,b,d⟩,c)

def readSystem : Exact.Certificate.CompactStream.Reader System := fun c => do
  let (f,c) ← Exact.Certificate.CompactStream.readList (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat) c
  let (ms,c) ← Exact.Certificate.CompactStream.readList readFace c
  let (paths,c) ← Exact.Certificate.CompactStream.readList readSegment c
  let (bs,c) ← Exact.Certificate.CompactStream.readArray readBand c
  let (rs,c) ← Exact.Certificate.CompactStream.readArray readTerm c
  return (⟨f,ms,paths,bs,rs⟩,c)

def systems (p : Exact.Certificate.CompactStream.Payload) := (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readSystem)).getD []

def checked (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  match Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readSystem) with
  | none => false
  | some ss => ss.all System.check

theorem checked_system {p : Exact.Certificate.CompactStream.Payload} (h : checked p=true) {s : System} (hl : s∈systems p) :
    s.check=true := by
  cases ep : Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readSystem) with
  | none => simp [checked,ep] at h
  | some ss =>
    simp only [checked,ep] at h
    simp only [systems,ep,Option.getD_some] at hl
    exact List.all_eq_true.mp h s hl

end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Projection
