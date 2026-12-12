module

public import DiskCovering.N29.Lower.B16.K10.GroupedStars
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)
open Geometry.Basic (length)
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle Edge nodes boundary rim cancel)
open Fin.NatCast
abbrev Site13 := Fin 13
abbrev Shape := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Id
abbrev Tri13 := Triangle 13
def shell13 := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite
def table : Array Tri13 := ((List.finRange 13).flatMap (fun a=>(List.finRange 13).flatMap fun b=>
  if a<b then ((List.finRange 13).filter (fun c=>decide (b<c))).map (fun c=>(a,b,c)) else [])).toArray
def triAt (k : Nat) : Tri13 :=
  let t := table.getD (k/2) (0,0,0)
  if k%2=0 then t else (t.1,t.2.2,t.2.1)
def mesh (c : List Nat) := (c.take 14).map triAt
def faceSet (ts : List Tri13) := (ts.map nodes).toFinset
def ringAt (j : Nat) : Site13 := shell13 (j:Fin 10)
def quad (j : Shell) : List Site13 := (List.range 4).map fun i=>shell13 (j+(i:Shell))
def edgesOf {n : Nat} (xs : List (Fin n)) : List (Edge n) := xs.zip (xs.rotateLeft 1)
def balance {n : Nat} (fs : List (Triangle n)) (outline : List (Fin n)) :=
  cancel (fs.flatMap boundary ++ (edgesOf outline).map Prod.swap) [] = []
instance {n : Nat} (fs : List (Triangle n)) (outline : List (Fin n)) : Decidable (balance fs outline) := by unfold balance;infer_instance

structure Cap where
  start : Shell
  deep : List Site13
  split : Bool
  slots : List Nat
structure Sector where
  triangle : Bool
  ears : Nat
  start : Shell
  parts : List Nat
  perm : Fin 6
inductive Description where
  | cap (data : Cap)
  | sector (data : Sector)

def description (code : List Nat) : Option Description := do
  let fields := code.drop 14
  guard ((fields.getD 0 0)+1=fields.length)
  match fields.drop 1 with
  | 0::j::k::mode::d::rest =>
    let deep := rest.take d
    let more := rest.drop d
    let slots := more.drop 1
    guard (j<10 ∧ k=d ∧ d≤2 ∧ mode<2 ∧ deep.length=d ∧ deep.all (fun x=>decide (10≤x ∧ x<13)) ∧
         more.getD 0 0=slots.length ∧ slots.all (fun x=>decide (x<14)))
    return .cap ⟨⟨j%10,by omega⟩,deep.map (fun q=>⟨q%13,by omega⟩),mode==1,slots⟩
  | k::ears::s::n::rest =>
    let part := rest.take n
    let p := rest.getD n 6
    guard ((k=1 ∨ k=2) ∧ n=(if k=1 then 3 else 4) ∧ rest.length=n+1 ∧ p<6 ∧ s<10 ∧ ears<1024)
    return .sector ⟨k==1,ears,⟨s%10,by omega⟩,part,⟨p%6,by omega⟩⟩
  | _ => none

def Cap.faces (c : Cap) (ts : List Tri13) := c.slots.map (fun i=>ts.getD i (0,0,0))
def Cap.rest (c : Cap) (ts : List Tri13) := ((List.range ts.length).filter (fun i => !c.slots.contains i)).map
  (fun i=>ts.getD i (0,0,0))
def Cap.expect (c : Cap) : List Tri13 :=
  let w := quad c.start
  let a:=w.getD 0 0;let b:=w.getD 1 0;let u:=w.getD 2 0;let v:=w.getD 3 0
  match c.deep with
  | [] => if c.split then [(a,b,v),(b,u,v)] else [(a,b,u),(a,u,v)]
  | [z] => (edgesOf w).map fun e=>(e.1,e.2,z)
  | _ => []
def Cap.ok (c : Cap) (ts : List Tri13) : Prop :=
  let part := c.faces ts
  c.slots.Nodup ∧ c.slots.length=2+2*c.deep.length ∧ balance part (quad c.start) ∧
  (faceSet part).card=part.length ∧ (c.deep.length<2 → faceSet part=faceSet c.expect) ∧
  ts.Perm (part++c.rest ts) ∧ (c.rest ts).length+c.slots.length=14 ∧
  (∀ e∈edgesOf (quad c.start), ∃ t∈part,e.1∈nodes t ∧ e.2∈nodes t)
instance (c : Cap) (ts : List Tri13) : Decidable (c.ok ts) := by unfold Cap.ok;infer_instance

def Sector.peaks (m : Sector) : List Shell := (List.finRange 10).filter (fun j=>m.ears.testBit j.val)
def Sector.root (m : Sector) : List Shell := (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.rootOrder m.ears m.start.val).map (fun i=>(i:Shell))
def Sector.deep (m : Sector) (i : Nat) : Site13 := ⟨(DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.move m.perm.val (10+i))%13,by omega⟩
def Sector.faces (m : Sector) : List Tri13 :=
  let root := m.root
  let shell := fun i : Nat=>shell13 (root.getD (i%root.length) 0)
  let cycle := if m.triangle then [0,1,2] else [0,1,2,1]
  let star := (List.range cycle.length).flatMap fun i=>
    let pos := (m.parts.take i).sum
    let old := m.deep (cycle.getD ((i+cycle.length-1)%cycle.length) 0)
    let now := m.deep (cycle.getD i 0)
    (shell pos,now,old)::((List.range (m.parts.getD i 0)).map (fun t=>(shell (pos+t),shell (pos+t+1),now)))
  let tip := m.peaks.map (fun j=>(shell13 (j-1),shell13 j,shell13 (j+1)))
  tip++star++(if m.triangle then [(m.deep 0,m.deep 1,m.deep 2)] else [])
def Sector.ok (m : Sector) (ts : List Tri13) : Prop :=
  ¬m.ears.testBit m.start.val ∧ m.root.length=m.parts.sum ∧
  (∀ j∈m.peaks,j+1∉m.peaks) ∧ (m.faces).length=14 ∧ faceSet m.faces=faceSet ts ∧
  balance m.faces ((List.finRange 10).map shell13) ∧ (m.faces.map nodes).Nodup
instance (m : Sector) (ts : List Tri13) : Decidable (m.ok ts) := by unfold Sector.ok;infer_instance

def shapeOK (i : Shape) (code : List Nat) : Bool :=
  let ts := mesh code
  decide (ts.length=14 ∧ faceSet ts=DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source i ∧ (faceSet ts).card=14 ∧ (ts.map nodes).Nodup ∧
    balance ts ((List.finRange 10).map shell13)) &&
    match description code with
    | none => false
    | some (.cap c) => decide (c.ok ts)
    | some (.sector s) => decide (s.ok ts)

def checkShapes (first count : Nat) (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : Bool :=
  match DiskCovering.Exact.Certificate.CompactStream.parse p (DiskCovering.Exact.Certificate.CompactStream.readList (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat)) with
  | none => false
  | some xs => decide (xs.length=count ∧ first+count≤3213) &&
    xs.zipIdx.all (fun q=>shapeOK ⟨(first+q.2)%3213,by omega⟩ q.1)

theorem atShape_sound {first count : Nat} {packet : DiskCovering.Exact.Certificate.CompactStream.Payload} (h : checkShapes first count packet=true)
    {i : Shape} {slot : Nat} (hslot : slot<count) (pos : first+slot=i.val) :
    ∃ code, ((DiskCovering.Exact.Certificate.CompactStream.parse packet (DiskCovering.Exact.Certificate.CompactStream.readList (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat))).getD [])[slot]?=some code ∧
      shapeOK i code=true := by
  cases parsed : DiskCovering.Exact.Certificate.CompactStream.parse packet (DiskCovering.Exact.Certificate.CompactStream.readList (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat)) with
  | none => simp [checkShapes,parsed] at h
  | some xs =>
    simp only [checkShapes,parsed] at h
    obtain ⟨size,checks⟩ := Bool.and_eq_true_iff.mp h
    have c : xs.length=count ∧ first+count≤3213 := of_decide_eq_true size
    have lt : slot<xs.length := by omega
    let code:=xs[slot]
    have item : (code,slot)∈xs.zipIdx := by
      exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [code,lt])
    have checked := List.all_eq_true.mp checks _ item
    have addr : (⟨(first+slot)%3213,by omega⟩:Shape)=i := by ext;dsimp;omega
    refine ⟨code,by simp [code,lt],?_⟩
    simpa [addr] using checked

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
