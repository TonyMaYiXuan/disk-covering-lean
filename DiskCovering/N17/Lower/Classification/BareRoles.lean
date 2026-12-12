module

public import DiskCovering.N17.Lower.Classification.DirectCertificate
public import DiskCovering.N17.Lower.Residual.AllRoleData

@[expose] public section

/-! Complete finite B11/B13 bare-collar role transport.
The source graph is read from the actual 23+2 accepted residual inputs.
A row specifies every anchor, site and original-face witness injection
into the complete target collar, including a genuine III witness when the
source asks for only a long diagonal's two rods.
-/

namespace DiskCovering.N17.Lower.Classification.BareRoles
open Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.DirectCertificate
open DiskCovering.N17.Lower.Residual

structure Parameter where
  b : Nat
  core : Nat
  fan : List Nat
  deriving DecidableEq, Repr

def boundedWords (alphabet : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => alphabet.flatMap (fun k => (boundedWords alphabet n).map (k :: ·))

def rotateWord (w : List Nat) (s : Nat) : List Nat := w.drop s ++ w.take s

def wordOrbit (w : List Nat) : List (List Nat) :=
  (List.range w.length).flatMap (fun s => [rotateWord w s,rotateWord w.reverse s])

def b11WordCheck (w : List Nat) : Bool :=
  decide (w.length=6 ∧ w.sum=11 ∧ (w.filter (· == 0)).length≤1) &&
  (List.range 6).all (fun i => decide (¬ (w[i]?.getD 0=3 ∧ w[(i+1)%6]?.getD 0=3))) &&
  (let p := w.filter (· != 0)
   (List.range p.length).all (fun i => (List.range p.length).all (fun j =>
     decide (i<j ∧ p[i]?.getD 0=3 ∧ p[j]?.getD 0=3 →
       (j+p.length-i)%p.length=1 ∨ (j+p.length-i)%p.length=p.length-1)))) &&
  !(wordOrbit [0,3,1,2,2,3]).contains w

def b13WordCheck (w : List Nat) : Bool :=
  decide (w.length=4 ∧ w.sum=13) &&
  (List.range 4).all (fun i => decide (¬ (w[i]?.getD 0=4 ∧ w[(i+2)%4]?.getD 0=4)))

def b11Words : List (List Nat) := (boundedWords [0,1,2,3] 6).filter b11WordCheck
def b13Words : List (List Nat) := (boundedWords [2,3,4] 4).filter b13WordCheck

def domain : List Parameter :=
  (List.range 4).flatMap (fun core => b11Words.map (fun w => ⟨11,core,w⟩)) ++
    b13Words.map (fun w => ⟨13,0,w⟩)

def coreFaces (p : Parameter) : List (List Nat) :=
  let fs : List (List Nat) := if p.b=13 then [[0,1,2],[0,2,3]] else
    if p.core=0 then [[0,1,2],[0,2,3],[0,3,4],[0,4,5]] else
    if p.core=1 then [[0,1,2],[0,2,5],[2,3,5],[3,4,5]] else
    if p.core=2 then [[0,1,2],[0,2,4],[2,3,4],[0,4,5]] else
      [[0,4,5],[0,1,4],[1,3,4],[1,2,3]]
  fs.map (List.map (p.b+·))

def stripFaces (p : Parameter) : List (List Nat) :=
  (List.range (17-p.b)).flatMap (fun i =>
    let start := (p.fan.take i).sum
    (List.range (p.fan[i]?.getD 0)).map (fun j =>
      [(start+j)%p.b,(start+j+1)%p.b,p.b+i]) ++
    [[(start+p.fan[i]?.getD 0)%p.b,p.b+i,p.b+(i+1)%(17-p.b)]])

def faces (p : Parameter) : List (List Nat) := stripFaces p ++ coreFaces p

def rods (b : Nat) (fs : List (List Nat)) : List Edge :=
  (List.range b).flatMap (fun i => [sortedEdge i (b+i),sortedEdge i (b+(i+1)%b)]) ++
  Geometry.Rod.IndexedRodTable.faceEdges b 17 fs id (fun a v => sortedEdge v a)

theorem mem_rods {b : ℕ} {faces : List (List ℕ)} {e : Edge} :
    e ∈ rods b faces ↔
      (∃ i : Fin b, e = sortedEdge i (b + i) ∨ e = sortedEdge i (b + (i + 1) % b)) ∨
        e ∈ Geometry.Rod.IndexedRodTable.faceEdges b 17 faces id sortedEdge := by
  rw [rods, List.mem_append]
  apply or_congr
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨i, he⟩ => ⟨i, i.isLt, he⟩⟩
  · simp only [Geometry.Rod.IndexedRodTable.faceEdges, sortedEdge, min_comm, max_comm]

structure Row where
  parameter : Parameter
  role : Fin 62
  outerShift : Nat
  innerShift : Nat
  reflected : Bool
  faceMap : List Nat
  deriving DecidableEq, Repr

def cyclic (n shift : Nat) (refl : Bool) (i : Nat) : Nat :=
  (if refl then shift+n-i else shift+i)%n

def siteMap (r : Row) (v : Nat) : Nat :=
  if v<r.parameter.b then cyclic r.parameter.b r.outerShift r.reflected v else
    r.parameter.b+cyclic (17-r.parameter.b) r.innerShift r.reflected (v-r.parameter.b)

def anchorMap (r : Row) (i : Nat) : Nat :=
  cyclic r.parameter.b r.outerShift r.reflected
    (if r.reflected then (i+1)%r.parameter.b else i)

def nodeMap (r : Row) (v : Nat) : Nat :=
  if v<r.parameter.b then anchorMap r v else
  if v<r.parameter.b+17 then r.parameter.b+siteMap r (v-r.parameter.b) else
    r.parameter.b+17+(r.faceMap[v-(r.parameter.b+17)]?).getD 0

def checkRow (r : Row) : Bool :=
  let d := (Residual.Roles.Actual.bundle r.role).graph
  decide (d.b=r.parameter.b ∧ d.n=d.b+17+d.faces.size ∧
    (if r.parameter.b=11 then r.role.val<23 else 60≤r.role.val) ∧
    r.outerShift<r.parameter.b ∧ r.innerShift<17-r.parameter.b ∧
    r.faceMap.length=d.faces.size ∧ (faces r.parameter).length+r.parameter.b+17=49) &&
  (d.faces.toList.zipIdx).all (fun f =>
    decide ((r.faceMap[f.2]?).getD 0<(faces r.parameter).length) &&
    f.1.toList.all (fun v =>
      (((faces r.parameter)[(r.faceMap[f.2]?).getD 0]?).getD []).contains (siteMap r v))) &&
  decide (((List.range d.n).map (nodeMap r)).Nodup) &&
  (List.range d.n).all (fun v => decide (nodeMap r v<49)) &&
  (rods d.b (d.faces.toList.map Array.toList)).all (fun e =>
    (rods r.parameter.b (faces r.parameter)).contains
      (sortedEdge (nodeMap r e.1) (nodeMap r e.2)))

def check (rows : List Row) : Bool :=
  decide (rows.map Row.parameter=domain) && rows.all checkRow

theorem check_sound (rows : List Row) (h : check rows=true) (p : Parameter) (hp : p∈domain) :
    ∃ r∈rows, r.parameter=p ∧ checkRow r=true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm : p∈rows.map Row.parameter := by simpa only [h.1] using hp
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp hm
  exact ⟨r,hr,heq,(List.all_eq_true.mp h.2) r hr⟩

end DiskCovering.N17.Lower.Classification.BareRoles
