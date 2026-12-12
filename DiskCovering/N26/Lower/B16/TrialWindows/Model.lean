module

public import DiskCovering.N26.Lower.B15.K10.Core.PinEnvelope
public import DiskCovering.N26.Lower.B16.Caps.Incidence
public import DiskCovering.N26.Lower.B16.Spatial.Sound

@[expose] public section

namespace DiskCovering.N26.Lower.B16.TrialWindows.Residual.B16TrialWindows
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric Uniform.Residual.B16Uniform
open Spatial.Residual.B16Spatial B15.K10.Core.Residual.B15TenCore.PinEnvelope DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent Exact.Certificate.CompactStream
open scoped BigOperators

abbrev I := Anchor
abbrev V := Vertex
abbrev X := Fin 168
def grid : Int := 10000000
def Q : Int := 3200000000000
def rate : ℚ := 628318531/100000000

structure Band where
  mid : Int
  width : Int
  cx : Int
  sy : Int
  floor : Int
  deriving Inhabited

def Band.pin (b : Band) : Pin := ⟨(b.mid:ℚ)/Q,(b.width:ℚ)/Q,(b.cx:ℚ)/grid,(b.sy:ℚ)/grid,(b.floor:ℚ)/grid⟩

inductive Link where
  | pin (i : I) (right : Bool)
  | corner (j : Uniform.Residual.B16Uniform.Slot) (c : Center)
  | fan (c : Center) (i : I)
  | edge (c d : Center)
  | two (c d : Center)

def Link.vertices : Link → V × V
  | .pin i r => (pinIx i,siteIx (rightSite i r))
  | .corner j c => (faceIx j,siteIx c)
  | .fan c i => (siteIx c,pinIx i)
  | .edge c d | .two c d => (siteIx c,siteIx d)

def Link.length : Link → Nat
  | .fan .. => 3 | .edge .. => 2 | .two .. => 4 | _ => 1

def joined (fs : Faces) (c d : Center) := (groups fs).any fun f => decide (c∈f ∧ d∈f)

def Link.ok (p : Packet) (fs : Faces) : Link → Bool
  | .pin .. => true
  | .corner j c => cornerOK p (.corner j c)
  | .fan c i => decide (c∈ball fs i 1)
  | .edge c d => joined fs c d
  | .two c d => (List.finRange 26).any fun z => joined fs c z && joined fs z d

inductive Form where
  | rod (r : Link) (axis : Axis)
  | band (kind : Fin 6) (i : I)
  | pair (i j : I) (max : Int)
  | total (neg : Bool)
  | deep (axis : Axis)

def xIndex (v : V) : X := ⟨2*v.val,by omega⟩
def yIndex (v : V) : X := ⟨2*v.val+1,by omega⟩
def zIndex (i : I) : X := ⟨152+i.val,by omega⟩
def two (v : V) (x y : Int) := [(xIndex v,x),(yIndex v,y)]
def totalMid (bs : I → Band) : ℚ := ∑ i,(bs i).pin.mid

def Form.terms (bs : I → Band) : Form → List (X×Int)
  | .rod r d => let e := r.vertices; two e.1 d.x d.y ++ two e.2 (-d.x) (-d.y)
  | .deep d => two (siteIx (modCenter 25)) d.x d.y
  | .band kind i =>
    let b := bs i
    match kind.val with
    | 0 => two (pinIx i) (-b.cx) (-b.sy)
    | 1 => two (pinIx i) b.cx b.sy
    | 2 => two (pinIx i) (-b.sy) b.cx ++ [(zIndex i,-62831853)]
    | 3 => two (pinIx i) b.sy (-b.cx) ++ [(zIndex i,62831853)]
    | 4 => [(zIndex i,grid)]
    | _ => [(zIndex i,-grid)]
  | .pair i j _ => [(zIndex j,grid),(zIndex i,-grid)]
  | .total neg => (List.finRange 16).map fun i => (zIndex i,if neg then -grid else grid)

def Form.upper (bs : I → Band) : Form → ℚ
  | .rod r d => (d.size:ℚ)*r.length*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u
  | .deep d => d.size*(5*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u-1)
  | .band kind i =>
    let p := (bs i).pin
    (grid:ℚ)*(match kind.val with
    | 0 => -p.floor+2*eps | 1 => 1+2*eps
    | 2 | 3 => (rate*p.width)^3/6+3*eps | _ => p.width)
  | .pair i j t => (grid:ℚ)*((t:ℚ)/D0-(bs j).pin.mid+(bs i).pin.mid)
  | .total neg => (grid:ℚ)*(if neg then totalMid bs-15/2 else 15/2-totalMid bs)

def Form.row (bs : I → Band) (r : Form) : Row 168 := ⟨r.terms bs,⌈r.upper bs⌉⟩

def Form.valid : Form → Bool
  | .rod _ d | .deep d => d.ok
  | _ => true

def Form.fits (p : Packet) (fs : Faces) (M : Array (Array Int)) : Form → Bool
  | .rod r _ => r.ok p fs
  | .pair i j t => decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B:=16) D0 M i j≤t)
  | _ => true

structure System where
  word : List Nat
  packet : Packet
  bs : Array Band
  rows : Array (Form × Nat)

def System.band (s : System) (i : I) := s.bs[i.val]?.getD default
def System.weights (s : System) := (List.finRange s.rows.size).map fun i => (i,s.rows[i].2)
def System.check (s : System) : Bool :=
  (List.finRange 16).all (fun i => (s.band i).pin.check) &&
    (s.rows.toList.all (fun a => a.1.valid) &&
      DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.check (fun i : Fin s.rows.size => s.rows[i].1.row s.band) (fun _ => 1) s.weights)

def System.fits (s : System) (w : List Nat) (fs : Faces) : Bool :=
  let M := closed fs
  (s.word==w && present s.packet fs) &&
    ((List.finRange 16).all (fun i =>
      let p := (s.band i).pin
      decide (p.mid-p.width≤lowerAngle M i ∧ upperAngle M i≤p.mid+p.width)) &&
    s.rows.toList.all (fun r => r.1.fits s.packet fs M))

def readBand : Reader Band := fun c => do
  let (m,c) ← readInt c
  let (w,c) ← readInt c
  let (x,c) ← readInt c
  let (y,c) ← readInt c
  let (a,c) ← readInt c
  return (⟨m,w,x,y,a⟩,c)

def readAxis : Reader Axis := fun c => do
  let (x,c) ← readInt c
  let (y,c) ← readInt c
  let (n,c) ← readNat c
  return (⟨x,y,n⟩,c)

def readLink (tag : Nat) : Reader Link := fun c => do
  match tag with
  | 0 =>
    let (i,c) ← Uniform.Residual.B16Uniform.index 16 c
    let (b,c) ← Uniform.Residual.B16Uniform.index 2 c
    return (.pin i (b.val==1),c)
  | 1 =>
    let (i,c) ← Uniform.Residual.B16Uniform.index 34 c
    let (v,c) ← Uniform.Residual.B16Uniform.index 26 c
    return (.corner i v,c)
  | 2 =>
    let (v,c) ← Uniform.Residual.B16Uniform.index 26 c
    let (i,c) ← Uniform.Residual.B16Uniform.index 16 c
    return (.fan v i,c)
  | 3 =>
    let (v,c) ← Uniform.Residual.B16Uniform.index 26 c
    let (w,c) ← Uniform.Residual.B16Uniform.index 26 c
    return (.edge v w,c)
  | _ => none

def readForm : Reader (Form×Nat) := fun c => do
  let (p,c) ← readNat c
  let (k,c) ← readNat c
  if k<4 then
    let (l,c) ← readLink k c
    let (d,c) ← readAxis c
    return ((.rod l d,p),c)
  else if h : k<10 then
    let (i,c) ← Uniform.Residual.B16Uniform.index 16 c
    return ((.band ⟨k-4,by omega⟩ i,p),c)
  else if k=10 then
    let (i,c) ← Uniform.Residual.B16Uniform.index 16 c
    let (j,c) ← Uniform.Residual.B16Uniform.index 16 c
    let (t,c) ← readInt c
    return ((.pair i j t,p),c)
  else if k=11 ∨ k=12 then
    return ((.total (k==12),p),c)
  else if k=13 then
    let (v,c) ← Uniform.Residual.B16Uniform.index 26 c
    let (w,c) ← Uniform.Residual.B16Uniform.index 26 c
    let (d,c) ← readAxis c
    return ((.rod (.two v w) d,p),c)
  else if k=14 then
    let (d,c) ← readAxis c
    return ((.deep d,p),c)
  else none

def readSystem : Reader System := fun c => do
  let (w,c) ← readList readNat c
  let (fs,c) ← readList three c
  let (bs,c) ← readArray readBand c
  let (rs,c) ← readArray readForm c
  return (⟨w,⟨fs,[]⟩,bs,rs⟩,c)

def systems (p : Payload) := (parse p (readList readSystem)).getD []
def checked (p : Payload) := (parse p (readList readSystem)).any (·.all System.check)
theorem fromChecked {p : Payload} (h : checked p=true) {s : System} (hs : s∈systems p) : s.check=true := by
  cases ep : parse p (readList readSystem) with
  | none => simp [checked,ep] at h
  | some ss =>
    have a : ss.all System.check=true := by simpa [checked,ep] using h
    exact List.all_eq_true.mp a _ (by simpa only [systems,ep,Option.getD_some] using hs)

end DiskCovering.N26.Lower.B16.TrialWindows.Residual.B16TrialWindows
